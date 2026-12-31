module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel

/-!
# Polynomial propagation of paired symbol estimates

Interpret `PolyRel` (the interface for polynomial expressions)
using `Gauge.Twin` (paired symbols).

Helper for e.g. the cleared acceleration numerator: the pair of
inputs has unit size, and their difference a specified size (all
in symbol sense, allowing masks as needed for taking variations).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

/-- The `Twin` estimate pulled back along any pair of families
of evaluation points is a `PolyRel` (second slot ignored). -/
def pairRel (P : Gauge) (x : ℋ E) (c : ℋ (ι → ℝ)) (d : ℋ ℝ)
    {α : Type} (u v : ℋ (E → α)) (m : Mask ι := ⊤) (k : ℕ∞ := ⊤) :
    ER.PolyRel α ℝ ℝ where
  rel _ f _ := P.Twin k (fun y => f (u y)) (fun y => f (v y)) x c d m
  zero _ := Twin.fixed _
  rat _ := Twin.fixed _
  add a b := a.add b
  mul a b := a.mul b

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
