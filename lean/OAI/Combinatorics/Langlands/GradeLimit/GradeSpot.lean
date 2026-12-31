module

public import OAI.Combinatorics.Langlands.GradeLimit
public import OAI.Combinatorics.Langlands.RankUnit

/-!
# Relative presentations for graded limits

An application may need to read only a slot (cut stable under the grading
filtration in a suitable asymptotic sense), or part of an aperture.
This interface packages a tie of the ambient and relative graded
presentations. The tie gives a `GradeLimit` computed on the slot; see
`GradeSpotLocal`.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.GradeLimit

open NumberTheory.Langlands

open Filter

section One

variable {L S : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice S] [Ranked S]
  {n : ℕ}

/-- Slot bins read as subcuts of ambient bins. Rank-multiplying join map. -/
structure Spot (c m : ℝ) (f : RankStair n L) (a : RankStair n S) (r : S → L) : Prop where
  rank (y) : c * rk (r y) = m * rk y
  sup (y z) : r (y ⊔ z) = r y ⊔ r z
  le (j) : r (a j) ≤ f j

/-- Defect from the slot filtration being the restriction of
the ambient filtration, weighted by the number of layers hesitating. -/
def excess (f : RankStair n L) (a : RankStair n S) (r : S → L) : ℝ :=
  ∑ j, (rk (r ⊤ ⊓ f j) - rk (r (a j)))

end One

variable {I : Type*} {U : UFrame I} {n : I → ℕ}
  {L S : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
  [CompleteLattice M] [Ranked M]
  (G : GradeLimit U n L c M)

/-- A relative presentation of `x`. -/
structure Local (x : M) (a : ∀ i, RankStair (n i) (S i)) (r : ∀ i, S i → L i) : Prop where
  top : G.cut (fun i => r i ⊤) = x
  nz : rk x ≠ 0
  spot : ∀ᶠ i in U.f, Spot (c i) (rk x) (G.stair i) (a i) (r i)
  vanishes : Tendsto (fun i => c i * excess (G.stair i) (a i) (r i)) U.f (nhds 0)

/-- Read a slot cut in the normalized target interval. -/
def slot (x : M) (r : ∀ i, S i → L i) (y : ∀ i, S i) : RankUnit x :=
  RankUnit.cut x (G.cut (fun i => r i (y i)))

end OAI.Combinatorics.Langlands.GradeLimit
