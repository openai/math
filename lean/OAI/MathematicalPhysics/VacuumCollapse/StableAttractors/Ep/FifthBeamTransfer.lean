module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDelivery

/-!
# Leading propagation in cells

Use for trace interpretation and inverting the harmonic leading
operator. Physical birth labels, virtual
cut as in `Beam.Scene`. On the view with the aperture cutoff active
(inside `clearWidth`), `primitive` needs only source values in the
view.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth ER
open scoped Matrix

variable [Epoch] [Cur]

/-- Complex principal propagator for displacement (clock readings s → t). -/
def sailMap (d : Duct) (s t : ℝ) (y : X 3) : Matrix IdS IdS ℂ :=
  (d.prop .red frozenStar g0 s t y).map Complex.ofReal

def beltWidth : ℝ := H.val ^ (-0.9996 : ℝ)

/-- Cut off based on physical label. -/
def rayBelt (y : X 3) : ℝ :=
  Real.smoothTransition (2 - dotProduct y y / beltWidth ^ 2)

open Classical in
/-- Read trace at cut time, transported to the virtual reference,
with label cutoff. -/
def RayCut.grab (s : RayCut) (z : Entry) (n : ℤ) : Profile :=
  fun Y => if (.harm s.port n : Far.Charge) ∈ carrier.charges then
    let y := fromLocal s.port s.vertex Y
    rayBelt y • (sailMap s.tube s.time s.ref y *ᵥ z (.harm s.port n) (s.point Y))
  else 0

namespace Cell

variable (c : Cell)

open Classical in
/-- Load traces: leading propagation from virtual reference.
So on the cut, reading as above undoes the short propagation
(on the relevant labels). -/
def liftIn (u : Feed) : Entry
  | .harm p n => fun x =>
    if c.Has p ∧ c.slot p ∈ c.inputs then
      let d := c.tube p
      let y := d.labels x
      rayBelt y • (sailMap d c.center (d.time x) y *ᵥ
        u (c.slot p) n (toLocal p c.vertex y))
    else 0
  | _ => 0

open Classical in
/-- Solve “clock derivative − `Duct.gen`” with zero initial data at
cell start; for harmonic entries, with aperture cutoff. -/
def primitive (u : Entry) : Entry
  | .harm p n => fun x =>
    if c.Has p then
      let d := c.tube p
      let t := d.time x
      let y := d.labels x
      rayBelt y • ∫ s in c.lo..t, sailMap d s t y *ᵥ
        u (.harm p n) (d.emb (X.cons s y))
    else 0
  | _ => 0

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
