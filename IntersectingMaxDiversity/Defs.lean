module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-- The diversity `|ℱ| - Δ(ℱ)` of a set family `ℱ` on `Fin n`, measuring the minimum number of
sets outside any principal star. -/
def diversity {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ℱ.card - Finset.univ.sup fun x => (ℱ.filter (x ∈ ·)).card
