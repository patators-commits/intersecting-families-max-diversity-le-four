module

public import IntersectingMaxDiversity.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open Finset

namespace DiversityProof

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ} {A B C F : Fam n} {U V W : Finset (Fin n)}
variable {a b k t : ℕ}

def R (A : Fam n) (x : Fin n) := A.filter (x ∉ ·)
def L (A : Fam n) (x : Fin n) :=
  (A.filter (x ∈ ·)).image (fun e => e.erase x)

def Shape (A : Fam n) (U : Finset (Fin n)) (k : ℕ) :=
  ∀ e ∈ A, e ⊆ U ∧ e.card = k

def Hits (A B : Fam n) :=
  ∀ e ∈ A, ∀ f ∈ B, ∃ x ∈ e, x ∈ f

def Live : ℕ → Fam n → Prop
  | 0, A => A.Nonempty
  | j + 1, A => ∀ x, Live j (R A x)

lemma rs (A : Fam n) (x : Fin n) : R A x ⊆ A :=
  filter_subset _ _

lemma rm (h : A ⊆ B) (x : Fin n) : R A x ⊆ R B x := by
  intro e he
  exact mem_filter.mpr ⟨h (mem_filter.mp he).1, (mem_filter.mp he).2⟩

lemma lm (h : A ⊆ B) (x : Fin n) : L A x ⊆ L B x := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨f,mem_filter.mpr
    ⟨h (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩,rfl⟩

lemma rr (A : Fam n) (x y : Fin n) : R (R A x) y = R (R A y) x := by
  ext e
  simp only [R, mem_filter, and_assoc, and_left_comm, and_comm]

lemma bridge (A : Fam n) (x y : Fin n) :
    L (R A x) y ⊆ R (L A y) x := by
  intro e he
  refine mem_filter.mpr ⟨lm (rs A x) y he, ?_⟩
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  exact fun h => (mem_filter.mp (mem_filter.mp hf).1).2 (mem_erase.mp h).2

lemma lc (A : Fam n) (x : Fin n) :
    (L A x).card = (A.filter (x ∈ ·)).card := by
  unfold L
  apply card_image_of_injOn
  intro e he f hf h
  change e ∈ A.filter (x ∈ ·) at he
  change f ∈ A.filter (x ∈ ·) at hf
  change e.erase x = f.erase x at h
  simpa only [insert_erase (mem_filter.mp he).2,
    insert_erase (mem_filter.mp hf).2] using
    congrArg (fun s : Finset (Fin n) => insert x s) h

lemma parts (A : Fam n) (x : Fin n) :
    (L A x).card + (R A x).card = A.card := by
  rw [lc]
  exact card_filter_add_card_filter_not (fun e => x ∈ e)

lemma miss (A : Fam n) (x : Fin n) : diversity A ≤ (R A x).card := by
  have h := parts A x
  rw [lc] at h
  have g := le_sup (f := fun z => (A.filter (z ∈ ·)).card) (mem_univ x)
  unfold diversity
  omega

lemma Shape.r (h : Shape A U k) (x : Fin n) :
    Shape (R A x) (U.erase x) k := by
  intro e he
  obtain ⟨he,hx⟩ := mem_filter.mp he
  refine ⟨?_,(h e he).2⟩
  intro z hz
  exact mem_erase.mpr ⟨fun e => hx (e ▸ hz),(h _ he).1 hz⟩

lemma Shape.l (h : Shape A U (k+1)) (x : Fin n) :
    Shape (L A x) (U.erase x) k := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨hf,hx⟩ := mem_filter.mp hf
  refine ⟨?_,?_⟩
  · intro z hz
    exact mem_erase.mpr ⟨(mem_erase.mp hz).1,(h f hf).1 (mem_erase.mp hz).2⟩
  · rw [card_erase_of_mem hx,(h f hf).2]
    omega

lemma Shape.bound (h : Shape A U k) : A.card ≤ U.card.choose k := by
  rw [← card_powersetCard]
  exact card_le_card fun e he => mem_powersetCard.mpr (h e he)

lemma Shape.point (h : Shape A U k) {x : Fin n}
    (g : (L A x).Nonempty) : x ∈ U := by
  obtain ⟨e,he⟩ := g
  obtain ⟨f,hf,_⟩ := mem_image.mp he
  exact (h f (mem_filter.mp hf).1).1 (mem_filter.mp hf).2

lemma Shape.cap (h : Shape A U (k+1)) (x : Fin n) :
    (L A x).card ≤ (U.card-1).choose k := by
  by_cases g : (L A x).Nonempty
  · have q := (h.l x).bound
    rw [card_erase_of_mem (h.point g)] at q
    exact q
  · rw [not_nonempty_iff_eq_empty.mp g,card_empty]
    exact Nat.zero_le _

lemma chooseOneLocal (m : ℕ) : m.choose 1 = m := Nat.choose_one_right m

lemma Shape.star (h : Shape A U 2) (x : Fin n) :
    (L A x).card ≤ U.card-1 := by
  simpa only [chooseOneLocal] using h.cap x

lemma Hits.symm (h : Hits A B) : Hits B A := by
  intro e he f hf
  obtain ⟨x,hx,hy⟩ := h f hf e he
  exact ⟨x,hy,hx⟩

lemma Hits.left (h : Hits A B) (g : C ⊆ A) : Hits C B :=
  fun e he => h e (g he)

lemma Hits.trim (h : Hits A B) (x : Fin n) (g : ∀ e ∈ A, x ∉ e) :
    Hits A (L B x) := by
  intro e he f hf
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hf
  obtain ⟨z,hz,ht⟩ := h e he s (mem_filter.mp hs).1
  exact ⟨z,hz,mem_erase.mpr ⟨fun q => g e he (q ▸ hz),ht⟩⟩

lemma Hits.cut (h : Hits A B) (x : Fin n) : Hits (L A x) (R B x) :=
  ((h.symm.left (rs B x)).trim x (fun _ he => (mem_filter.mp he).2)).symm

lemma branches (s : Finset (Fin n))
    (h : ∀ e ∈ B, ∃ x ∈ s, x ∈ e)
    (g : ∀ x, (L B x).card ≤ b) : B.card ≤ s.card*b := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    have z : B = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨e,he⟩
      obtain ⟨x,hx,_⟩ := h e he
      exact notMem_empty x hx
    simp [z]
  | @insert x s hx ih =>
    have hr : ∀ e ∈ R B x, ∃ y ∈ s, y ∈ e := by
      intro e he
      obtain ⟨he,hn⟩ := mem_filter.mp he
      obtain ⟨y,hy,hy'⟩ := h e he
      rcases mem_insert.mp hy with rfl | hy
      · exact (hn hy').elim
      · exact ⟨y,hy,hy'⟩
    have q := ih hr (fun y => (card_le_card (lm (rs B x) y)).trans (g y))
    have p := parts B x
    have r := g x
    rw [card_insert_of_notMem hx,Nat.succ_mul]
    omega

lemma fan (ha : Shape A U a) (p : Hits A B) (h : A.Nonempty)
    (g : ∀ x, (L B x).card ≤ b) : B.card ≤ a*b := by
  obtain ⟨e,he⟩ := h
  have q := branches e (p e he) g
  rw [(ha e he).2] at q
  exact q

lemma gap (h : ¬Live (k+1) A) : ∃ x, ¬Live k (R A x) :=
  not_forall.mp h

lemma single (h : ¬Live 1 A) : ∃ x, A.card = (L A x).card := by
  obtain ⟨x,hx⟩ := gap h
  have z : R A x = ∅ := not_nonempty_iff_eq_empty.mp hx
  have p := parts A x
  rw [z,card_empty] at p
  exact ⟨x,by omega⟩

lemma double (h : ¬Live 2 A) :
    ∃ x y, A.card ≤ (L A x).card + (L A y).card := by
  obtain ⟨x,hx⟩ := gap h
  obtain ⟨y,hy⟩ := single hx
  have p := parts A x
  have q := card_le_card (lm (rs A x) y)
  exact ⟨x,y,by omega⟩

lemma quad (m : ℕ) (hm : 14 ≤ m) : 7*m-7 ≤ m.choose 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h : (m+1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [chooseOneLocal] at h
    omega

variable [NeZero n]

lemma liveNE (d : Live k A) : A.Nonempty := by
  induction k generalizing A with
  | zero => exact d
  | succ k ih =>
    obtain ⟨e,he⟩ := ih (d 0)
    exact ⟨e,rs A 0 he⟩

lemma tree (ha : Shape A U a) (hb : Shape B V (t+1))
    (p : Hits A B) (d : Live t A) : B.card ≤ a^(t+1) := by
  induction t generalizing A B U V with
  | zero =>
    have q (x : Fin n) : (L B x).card ≤ 1 := by
      simpa using (hb.l x).bound
    simpa using fan ha p (liveNE d) q
  | succ t ih =>
    rw [pow_succ,Nat.mul_comm]
    exact fan ha p (liveNE d)
      (fun x => ih (ha.r x) (hb.l x) (p.symm.cut x).symm (d x))

lemma mixed (s t : ℕ) (ha : Shape A U a) (hb : Shape B V b)
    (hc : Shape C W (t+1+(s+1))) (p : Hits A C) (q : Hits B C)
    (d : Live s A) (g : Live (t+1+s) B) :
    C.card ≤ a^(s+1)*b^(t+1) := by
  induction s generalizing A B C U V W with
  | zero =>
    rw [pow_one]
    exact fan ha p (liveNE d)
      (fun x => tree (hb.r x) (hc.l x) (q.symm.cut x).symm (g x))
  | succ s ih =>
    rw [pow_succ a (s+1),Nat.mul_comm (a^(s+1)) a,Nat.mul_assoc]
    exact fan ha p (liveNE d) (fun x =>
      ih (ha.r x) (hb.r x) (hc.l x)
        (p.symm.cut x).symm (q.symm.cut x).symm (d x) (g x))

lemma pairBound {j : ℕ} (ha : Shape A U (j+1)) (hb : Shape B U (j+1))
    (p : Hits A B) (hj : j ≤ 2) (hm : 4*(j+2) < U.card+2) :
    A.card ≤ (U.card-1).choose j ∨ B.card ≤ (U.card-1).choose j := by
  by_cases da : Live 1 A
  · by_cases db : Live 1 B
    · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · right
        have h (x : Fin n) : (L B x).card ≤ 1 := by simpa using (hb.l x).bound
        simpa using fan ha p (liveNE da) h
      · right
        have q := tree ha hb p da
        change B.card ≤ 4 at q
        rw [chooseOneLocal]
        omega
      · have z := quad (U.card-1) (by omega)
        by_cases d : Live 2 A
        · right
          have q := tree ha hb p d
          change B.card ≤ 27 at q
          omega
        · left
          obtain ⟨x,y,hxy⟩ := double d
          have cap (w : Fin n) : (L A w).card ≤ 3*(U.card-1) := by
            have q := fan (hb.r w) (p.cut w).symm (db w) (ha.l w).star
            have e : (U.erase w).card ≤ U.card := card_le_card (erase_subset _ _)
            omega
          have hx := cap x
          have hy := cap y
          omega
    · right
      obtain ⟨x,hx⟩ := single db
      exact hx ▸ hb.cap x
  · left
    obtain ⟨x,hx⟩ := single da
    exact hx ▸ ha.cap x

lemma pin (ha : Shape A U 2) (hb : Shape B V b) (p : Hits A B)
    (h : b^2 < A.card) : ∃ x, B.card = (L B x).card := by
  apply single
  intro d
  exact (Nat.not_le.mpr h) (tree hb ha p.symm d)

lemma graph (ha : Shape A U 2) (hb : Shape B U 3) (p : Hits A B)
    (hm : 13 ≤ U.card) :
    (A.card ≤ U.card+5 ∨ B.card ≤ U.card-1) ∧
    (A.card ≤ 2*U.card+1 ∨ B.card ≤ 1) := by
  by_cases small : A.card ≤ U.card+5
  · exact ⟨Or.inl small,Or.inl (by omega)⟩
  obtain ⟨x,hx⟩ := pin ha hb p (by change 9 < A.card; omega)
  have ax := ha.star x
  have px := parts A x
  have h₁ := p.symm.cut x
  obtain ⟨y,hy⟩ := pin (ha.r x) (hb.l x) h₁.symm
    (by change 4 < (R A x).card; omega)
  have e : (U.erase x).card ≤ U.card := card_le_card (erase_subset _ _)
  have by' := (hb.l x).star y
  refine ⟨Or.inr (by omega),?_⟩
  by_cases large : A.card ≤ 2*U.card+1
  · exact Or.inl large
  have ay := (ha.r x).star y
  have py := parts (R A x) y
  obtain ⟨z,hz⟩ := pin ((ha.r x).r y) ((hb.l x).l y) (h₁.cut y).symm
    (by change 1 < (R (R A x) y).card; omega)
  have bz : (L (L (L B x) y) z).card ≤ 1 := by
    simpa using (((hb.l x).l y).l z).bound
  exact Or.inr (by omega)

lemma central (ha : Shape A U 3) (hb : Shape B U 3) (p : Hits A B)
    (hm : 14 ≤ U.card) (order : B.card ≤ A.card)
    (cap : ∀ w, (L A w).card ≤ 3*(U.card-1)) :
    B.card ≤ 3*U.card-1 := by
  by_cases small : A.card ≤ 3*U.card-1
  · omega
  by_cases d : Live 2 A
  · have q := tree ha hb p d
    change B.card ≤ 27 at q
    omega
  obtain ⟨x,y,hxy⟩ := double d
  obtain ⟨w,hw⟩ : ∃ w, A.card ≤ 2*(L A w).card := by
    by_cases h : A.card ≤ 2*(L A x).card
    · exact ⟨x,h⟩
    · exact ⟨y,by omega⟩
  have hn : (L A w).Nonempty := card_pos.mp (by omega)
  have he := card_erase_of_mem (ha.point hn)
  have hg : 13 ≤ (U.erase w).card := by omega
  have q := (graph (ha.l w) (hb.r w) (p.cut w) hg).1
  have r := (graph (hb.l w) (ha.r w) (p.symm.cut w) hg).2
  have c := cap w
  have e := parts A w
  have f := parts B w
  omega

lemma full {t : ℕ} (hf : Shape F U (t+3)) (p : Hits F F)
    (d : Live (t+2) F) (ht : t = 0 ∨ t = 1) :
    diversity F ≤ 10+81*t := by
  obtain ⟨⟨x,y⟩,_,hmax⟩ := exists_max_image
    (univ : Finset (Fin n × Fin n))
    (fun z => (L (L F z.1) z.2).card) univ_nonempty
  let G := L (L F x) y
  let Z := R (R F x) y
  have sg : Shape G ((U.erase x).erase y) (t+1) := (hf.l x).l y
  have sz : Shape Z ((U.erase x).erase y) (t+3) := (hf.r x).r y
  have pg : Hits G Z := (p.cut x).cut y
  have deg (w : Fin n) : (L F w).card ≤ (t+3)*G.card :=
    fan (hf.r w) (p.cut w).symm (liveNE (d w))
      (fun v => hmax (w,v) (mem_univ _))
  have low : diversity F ≤ (t+2)*((t+3)*G.card) := by
    obtain ⟨e,he⟩ := liveNE d
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < e.card by rw [(hf e he).2]; omega)
    have ne : (L F w).Nonempty :=
      ⟨e.erase w,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hw⟩,rfl⟩⟩
    exact (miss F w).trans (fan (hf.l w) (p.cut w) ne
      (fun v => (card_le_card (lm (rs F w) v)).trans (deg v)))
  have mid : diversity F + G.card ≤ (t+3)*G.card + Z.card := by
    have e := parts (R F y) x
    rw [rr F y x] at e
    have f := parts (L F x) y
    have g := card_le_card (bridge F y x)
    have j := miss F y
    have l := deg x
    change (L (R F y) x).card + Z.card = (R F y).card at e
    change G.card + (R (L F x) y).card = (L F x).card at f
    change (L (R F y) x).card ≤ (R (L F x) y).card at g
    exact calc
      diversity F + G.card
          ≤ (R F y).card + G.card := Nat.add_le_add_right j _
      _ = (L (R F y) x).card + Z.card + G.card := by rw [e]
      _ ≤ (R (L F x) y).card + Z.card + G.card :=
        Nat.add_le_add_right (Nat.add_le_add_right g _) _
      _ = (L F x).card + Z.card := by omega
      _ ≤ (t+3)*G.card + Z.card := Nat.add_le_add_right l _
  have rg : G.card ≤ (t+3)^(t+1) := tree sz sg pg.symm (d x y)
  have cap (w : Fin n) : (L G w).card ≤ 3*t+1 := by
    rcases ht with rfl | rfl
    · simpa using (sg.l w).bound
    · exact tree (sz.r w) (sg.l w) (pg.cut w).symm (d x y w)
  by_cases easy : diversity F ≤ 10+81*t
  · exact easy
  have big : Live 1 G := by
    by_contra h
    obtain ⟨w,hw⟩ := single h
    have q := cap w
    have bound := hw.le.trans q
    rcases ht with rfl | rfl
    · change G.card ≤ 1 at bound
      change diversity F ≤ 2*(3*G.card) at low
      change ¬diversity F ≤ 10 at easy
      omega
    · change G.card ≤ 4 at bound
      change diversity F ≤ 3*(4*G.card) at low
      change ¬diversity F ≤ 91 at easy
      omega
  have fz : Hits F Z := (p.left ((rs _ y).trans (rs F x))).symm
  have z₂ := mixed 1 t sg hf sz pg fz big d
  rcases ht with rfl | rfl
  · change G.card ≤ 3 at rg
    change Z.card ≤ 3 at z₂
    omega
  · change G.card ≤ 16 at rg
    change Z.card ≤ 64 at z₂
    by_cases b : Live 2 G
    · have z₃ := mixed 2 0 sg hf sz pg fz b d
      change Z.card ≤ 32 at z₃
      omega
    · obtain ⟨v,w,hvw⟩ := double b
      have cv := cap v
      have cw := cap w
      omega

def row (F : Fam n) (x y z : Fin n) := R (R (L F x) y) z

lemma triple (hf : Shape F univ 4) (p : Hits F F) (d : Live 2 F)
    (hn : 16 < n) (h : ¬Live 3 F) :
    diversity F ≤ (n-3).choose 2 := by
  obtain ⟨i,hi⟩ := gap h
  obtain ⟨j,hj⟩ := gap hi
  obtain ⟨k,hk⟩ := gap hj
  let T := (univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun v => ∀ e ∈ F, v.1 ∈ e ∨ v.2.1 ∈ e ∨ v.2.2 ∈ e)
  have nt : T.Nonempty := by
    refine ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro e he
    by_cases a : i ∈ e
    · exact Or.inl a
    by_cases b : j ∈ e
    · exact Or.inr (Or.inl b)
    right
    right
    by_contra c
    exact hk ⟨e,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨he,a⟩,b⟩,c⟩⟩
  obtain ⟨⟨x,y,z⟩,ht,hmx⟩ := exists_max_image T
    (fun v => (row F v.1 v.2.1 v.2.2).card) nt
  have cov : ∀ e ∈ F, x ∈ e ∨ y ∈ e ∨ z ∈ e := (mem_filter.mp ht).2
  have neq (a b c : Fin n) (g : ∀ e ∈ F, a ∈ e ∨ b ∈ e ∨ c ∈ e) :
      a ≠ b := by
    obtain ⟨e,he⟩ := show (R (R F a) c).Nonempty from d a c
    simp only [R,mem_filter] at he
    intro q
    have s := g e he.1.1
    rw [← q] at s
    exact he.2 ((s.resolve_left he.1.2).resolve_left he.1.2)
  have xy := neq x y z cov
  have xz := neq x z y (fun e he => by
    simpa only [or_comm,or_left_comm,or_assoc] using cov e he)
  have yz := neq y z x (fun e he => by
    simpa only [or_comm,or_left_comm,or_assoc] using cov e he)
  let U := (((univ : Finset (Fin n)).erase x).erase y).erase z
  have um : U.card = n-3 := by
    have hy : y ∈ (univ : Finset (Fin n)).erase x := by simp [Ne.symm xy]
    have hz : z ∈ ((univ : Finset (Fin n)).erase x).erase y := by
      simp [Ne.symm xz,Ne.symm yz]
    unfold U
    rw [card_erase_of_mem hz,card_erase_of_mem hy,card_erase_of_mem (mem_univ x)]
    simp [Nat.sub_sub]
  have mu : 14 ≤ U.card := by omega
  let D := R F x
  let A := row F x y z
  let B := R (L D y) z
  let C := L (R D y) z
  let H := L (L D y) z
  have ha : Shape A U 3 := ((hf.l x).r y).r z
  have hb : Shape B U 3 := ((hf.r x).l y).r z
  have hc : Shape C U 3 := ((hf.r x).r y).l z
  have hh : Shape H U 2 := ((hf.r x).l y).l z
  have ab : B.card ≤ A.card := by
    apply (card_le_card (rm (bridge F x y) z)).trans
    apply hmx (y,x,z)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    simpa only [or_comm,or_left_comm,or_assoc] using cov e he
  have ac : C.card ≤ A.card := by
    apply (card_le_card ((bridge D y z).trans (rm (bridge F x z) y))).trans
    apply hmx (z,x,y)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    simpa only [or_comm,or_left_comm,or_assoc] using cov e he
  have zero : R (R D y) z = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨e,he⟩
    simp only [D,R,mem_filter] at he
    exact he.2 (((cov e he.1.1.1).resolve_left he.1.1.2).resolve_left he.1.2)
  have total : diversity F ≤ B.card+C.card+H.card := by
    have q : diversity F ≤ D.card := miss F x
    have r : (L D y).card + (R D y).card = D.card := parts D y
    have s : H.card + B.card = (L D y).card := parts (L D y) z
    have t : C.card + (R (R D y) z).card = (R D y).card := parts (R D y) z
    rw [zero,card_empty] at t
    omega
  have pd : Hits A D := (p.cut x).left ((rs _ z).trans (rs _ y))
  have ay : ∀ e ∈ A, y ∉ e :=
    fun _ he => (mem_filter.mp (mem_filter.mp he).1).2
  have az : ∀ e ∈ A, z ∉ e := fun _ he => (mem_filter.mp he).2
  have py := pd.trim y ay
  have pab : Hits A B := (py.symm.left (rs _ z)).symm
  have pac : Hits A C := ((pd.symm.left (rs D y)).symm.trim z az)
  have pah : Hits A H := py.trim z az
  rw [← um]
  by_cases ne : A.Nonempty
  · have cap (w : Fin n) : (L A w).card ≤ 3*(U.card-1) := by
      obtain ⟨e,he⟩ := show (R D w).Nonempty from d x w
      obtain ⟨hed,hew⟩ := mem_filter.mp he
      have bound (v : Fin n) (hv : ∀ f ∈ A, v ∉ f) (ve : v ∈ e) :
          (L A w).card ≤ 3*(U.card-1) := by
        have ne' : (R (L D v) w).Nonempty :=
          ⟨e.erase v,mem_filter.mpr
            ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨hed,ve⟩,rfl⟩,
             fun h => hew (mem_erase.mp h).2⟩⟩
        have q := fan (((hf.r x).l v).r w)
          ((pd.trim v hv).cut w).symm ne' (ha.l w).star
        have r : (U.erase w).card ≤ U.card := card_le_card (erase_subset _ _)
        omega
      have g := cov e (mem_filter.mp hed).1
      rcases g.resolve_left (mem_filter.mp hed).2 with gy | gz
      · exact bound y ay gy
      · exact bound z az gz
    have goal := quad U.card mu
    by_cases da : Live 1 A
    · have b := central ha hb pab mu ab cap
      have c := central ha hc pac mu ac cap
      have e := tree ha hh pah da
      change H.card ≤ 9 at e
      omega
    · obtain ⟨w,hw⟩ := single da
      have e := fan ha pah ne hh.star
      by_cases small : A.card ≤ 2*(U.card-1)
      · omega
      have z : R H w = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        intro g
        have q := fan (hh.r w) (pah.cut w).symm g (ha.l w).star
        have r : (U.erase w).card ≤ U.card := card_le_card (erase_subset _ _)
        omega
      have q := parts H w
      rw [z,card_empty] at q
      have r := hh.star w
      have s := cap w
      omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    have q := hh.bound
    have r : A.card = 0 := by rw [z,card_empty]
    omega

end DiversityProof

open DiversityProof

theorem diversity_le_choose_k_le_four (n k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hn : 4 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  haveI : NeZero n := ⟨by omega⟩
  have hf : Shape ℱ univ k := fun e he => ⟨subset_univ _,hsize e he⟩
  have p : Hits ℱ ℱ := by
    intro e he f hff
    exact Finset.not_disjoint_iff.mp (hℱ he hff)
  by_cases d : Live 2 ℱ
  · have cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with rfl | rfl | rfl
    · obtain ⟨e,he⟩ := liveNE d
      obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (hsize e he)
      obtain ⟨f,hf'⟩ := show (R (R ℱ x) y).Nonempty from d x y
      simp only [R,mem_filter] at hf'
      obtain ⟨w,hw,hw'⟩ := p _ he f hf'.1.1
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (hf'.1.2 hw').elim
      · exact (hf'.2 hw').elim
    · have q := full (t := 0) hf p d (Or.inl rfl)
      change diversity ℱ ≤ (n-3).choose 1
      rw [chooseOneLocal]
      omega
    · by_cases g : Live 3 ℱ
      · have q := full (t := 1) hf p g (Or.inr rfl)
        have r := quad (n-3) (by omega)
        change diversity ℱ ≤ (n-3).choose 2
        omega
      · exact triple hf p d hn g
  · obtain ⟨x,hx⟩ := gap d
    obtain ⟨y,hy⟩ := gap hx
    have z : R (R ℱ x) y = ∅ := not_nonempty_iff_eq_empty.mp hy
    by_cases eq : x = y
    · subst y
      have r : R ℱ x = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨e,he⟩
        exact hy ⟨e,mem_filter.mpr ⟨he,(mem_filter.mp he).2⟩⟩
      have q := miss ℱ x
      rw [r,card_empty] at q
      omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    let U := ((univ : Finset (Fin n)).erase x).erase y
    have um : U.card = n-2 := by
      have h : y ∈ (univ : Finset (Fin n)).erase x := by simp [Ne.symm eq]
      unfold U
      rw [card_erase_of_mem h,card_erase_of_mem (mem_univ x)]
      simp [Nat.sub_sub]
    have ha : Shape (L (R ℱ x) y) U (j+1) := (hf.r x).l y
    have hb : Shape (L (R ℱ y) x) U (j+1) := by
      have e : ((univ : Finset (Fin n)).erase y).erase x = U := by
        ext w
        simp only [U,mem_erase,and_assoc,and_comm,and_left_comm]
      rw [← e]
      exact (hf.r y).l x
    have c : Hits (L (R ℱ x) y) (L (R ℱ y) x) := by
      have g := (p.cut y).left (lm (rs ℱ x) y)
      apply g.trim x
      intro e he
      exact (mem_filter.mp (bridge ℱ x y he)).2
    have q := pairBound ha hb c (by omega) (by omega)
    have r := parts (R ℱ x) y
    have s := parts (R ℱ y) x
    rw [z,card_empty] at r
    rw [rr ℱ y x,z,card_empty] at s
    have mx := miss ℱ x
    have my := miss ℱ y
    rw [um,show n - 2 - 1 = n - 3 by omega] at q
    rw [Nat.add_sub_cancel]
    omega
