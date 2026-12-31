module

public import OAI.Probability.Langlands.GridSpectrum

/-!
# Cutting between two blocks

Compare two experiments on a bit grid. In both, we read blocks 0 (left) and
1 (right) and an extra row against each block. In the first, this row is
shared between blocks; in the second, the extras are separate.

Under the obstruction hypotheses we'll show:
* Reading one frame transition in addition to the two halves cannot
  distinguish the experiments (`TurnCut`).
* Consequently we can even test the halves intersected with one crossing
  edge (`EdgeCut`).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open MeasureTheory Probability.Langlands.GridSpectrum
open scoped Analysis.Langlands.RealOrth

def halves (t : Test) (q : Bool) (z : Square Bool) : Extra × Extra :=
  (t.extra 0 false z, t.extra 1 q z)

@[fun_prop] lemma measurable_halves (t : Test) (q : Bool) : Measurable (halves t q) :=
  (t.measurable_extra ..).prodMk (t.measurable_extra ..)

structure Turn (μ : Measure (Square Bool)) where
  n : ℕ
  O : Cross → Orth n
  measurable_O : Measurable O
  cocycle (t : Test) :
    ∀ᵐ z ∂μ, O (t.cross 0 1 z) * O (t.cross 1 2 z) = O (t.cross 0 2 z)

namespace Turn

variable {μ : Measure (Square Bool)} (d : Turn μ)

def observe (t : Test) (q : Bool) (z : Square Bool) : (Extra × Extra) × Orth d.n :=
  (halves t q z, d.O (t.cross 0 1 z))

lemma measurable_observe (t : Test) (q : Bool) : Measurable (d.observe t q) :=
  (measurable_halves ..).prodMk (d.measurable_O.comp (t.measurable_cross ..))

end Turn

def TurnCut (μ : Measure (Square Bool)) : Prop :=
  ∀ (d : Turn μ) (t : Test), μ.map (d.observe t false) = μ.map (d.observe t true)

def EdgeCut (μ : Measure (Square Bool)) : Prop :=
  ∀ (t : Test) (k b : ℕ) (S : Set (Extra × Extra)), MeasurableSet S →
    let edge := {z : Square Bool | z (t.row (.inl (1, k))) (t.col (0, b)) = true}
    μ.real (halves t false ⁻¹' S ∩ edge) = μ.real (halves t true ⁻¹' S ∩ edge)

def pane (i : Bool) (z : Cross) : Square Bool := fun l b => z (i, l) (i, b)

variable {μ : Measure (Square Bool)} (d : Turn μ)

abbrev Turn.View := Square Bool × Square Bool × Orth d.n

/-- Just the two blocks and a frame transition. -/
def Turn.glance (z : Cross) : d.View :=
  (pane false z, pane true z, d.O z)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
