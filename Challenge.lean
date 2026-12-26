module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Sharp Maximum Diversity Bound `C(n - 3, k - 2)` for Intersecting `k`-Uniform Families (`2 ≤ k ≤ 4`, `4k < n`)

Standalone formal verification surface proving `diversity_le_choose_k_le_four`: for every
intersecting `k`-uniform family `ℱ ⊆ C([n], k)` with `2 ≤ k ≤ 4` and `4 * k < n`, the diversity
`diversity ℱ = |ℱ| - max_x |{F ∈ ℱ : x ∈ F}|`, i.e. the distance to the nearest star, satisfies
`diversity ℱ ≤ (n - 3).choose (k - 2)`.
-/

/-- The diversity `|ℱ| - Δ(ℱ)` of a set family `ℱ` on `Fin n`, measuring the minimum number of
sets outside any principal star. -/
def diversity {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ℱ.card - Finset.univ.sup fun x => (ℱ.filter (x ∈ ·)).card

/-- Sharp maximum diversity bound `diversity ℱ ≤ C(n - 3, k - 2)` for every intersecting
`k`-uniform family `ℱ` on `Fin n` with `2 ≤ k ≤ 4` and `4 * k < n`. -/
theorem diversity_le_choose_k_le_four (n k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hn : 4 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  sorry
