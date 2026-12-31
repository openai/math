module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

/-!
# Geometric inputs of a ribbon

* `Ribbon.Ambient`: host and settings in the master chart of a ribbon.
* `Ribbon.Tube`: the chart and frame used to place that ribbon.

For order of coordinates in the
tube see `Span`. The host's metric `Ambient.G` here is *rescaled*. The physical
convention near the bend uses `exp (-2 * τ) • G` (see `Launch.g`), where `τ`
is centered master time.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

open ER

structure Ambient where
  /-- Slow host, rescaled (cylinder units). -/
  G : TenF
  a : AuxF
  /-- Timelike covector field, standard clock in the interior. -/
  clock : VecF

namespace Ambient

variable (B : Ambient)

/-- Cylinder metric as matrix. -/
def metric (x : X 4) : Mat 4 := unpack (B.G x)

/-- Acceleration normalization. -/
def normFactor (g : TenF) (x : X 4) : ℝ :=
  Mat.bil (unpack (invTen (g x))) (B.clock x) (B.clock x)

/-- Reduced Einstein operator, with the indicated acceleration normalization. -/
def F (g : TenF) (x : X 4) : Ten ℝ :=
  (B.normFactor g x)⁻¹ • Raw.reduced (g x) (invTen (g x)) (grad4 g x) (hes4 g x)
    (B.a x) (grad4 B.a x) 0 0

end Ambient

/-- Data for one ribbon; see `Ribbon.Test.Geometry` for the conditions used
by the inner solve. -/
structure Tube where
  base : Ambient
  /-- Tubular embedding into master spacetime. -/
  emb : X 4 → X 4
  /-- Tubular chart (inverse). -/
  back : X 4 → X 4
  /-- Columns e, A₁, A₂, n in master tangent space. Input in tube coordinates. -/
  frm : X 4 → Mat 4

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
