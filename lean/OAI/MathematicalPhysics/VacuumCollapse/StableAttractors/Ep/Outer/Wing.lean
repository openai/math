module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic

/-!
# Slice-respecting extensions for the outer passage

Main mixed energy `zNorm`: an equivalent form of the sum over
spacetime derivatives, grouping the spatial derivatives in hNorm's.
We ask for a simultaneous-in-n extension of smooth fields,
uniformly bounded in these energies, slice to slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

open ER Slab Metric
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time derivative. -/
def dTime (j : ℕ) (u : Field E) : Field E :=
  pds (List.replicate j 0) u

/-- Trace of time derivative. -/
def tPart (t : ℝ) (j : ℕ) (u : Field E) : X 3 → E :=
  dTime j u ∘ X.cons t

/-- Mixed derivative norm through order n on a slice. -/
def zNorm (n : ℕ) (t : ℝ) (D : Set (X 3)) (u : Field E) : ℝ :=
  ∑ j ∈ Finset.range (n+1), hNorm (n-j) (tPart t j u) D

/-- Closed periodic cell. -/
def cell : Set (X 3) := closedBall 0 π

variable [Epoch]

/-- Spatial slice of work s at time t. -/
def row [Cur] (s t : ℝ) : Set (X 3) :=
  X.cons t ⁻¹' work s

/-- Extension to torus, with values on each slice determined by
the input on the corresponding work slice. -/
structure WingAt [Cur] (s : ℝ) (L : Field E → St E) : Prop where
  zero : L 0 = 0
  eqOn {u : Field E} (hu : COn ⊤ u (work s)) : Set.EqOn (L u).val u (work s)
  slice {u v : Field E} (hu : COn ⊤ u (work s)) (hv : COn ⊤ v (work s))
    (t : ℝ) (h : ∀ y ∈ row s t, u (X.cons t y) = v (X.cons t y))
    (y : X 3) : L u (X.cons t y) = L v (X.cons t y)

/-- Extension preserving slice energies up to subpower loss. -/
structure Wing (s : ℋ ℝ) (L : ℋ (Field E → St E)) : Prop where
  spec : Ev (WingAt s L)
  cost (n : ℕ) (t : ℋ ℝ) {u : ℋ (Field E)} (hu : Ev (COn ⊤ u (work s))) :
    K.g.Dom (zNorm n t cell (L u).val) (zNorm n t (row s t) u)

class Wings : Prop where
  got (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℋ ℝ) (hs : Width s) : ∃ L : ℋ (Field E → St E), Wing s L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
