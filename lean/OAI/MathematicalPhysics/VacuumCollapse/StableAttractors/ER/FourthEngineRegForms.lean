module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# More regular expressions

Like `Inp.divForm` from `Regular`, these act linearly on a value or
first jet, with coefficients depending regularly on input jets.
The proofs of regularity follow those in `Regular`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

public section
noncomputable section

namespace Inp
open scoped PolyRel.Tactic

private def poly : PolyRel (Inp ℝ) ℝ ℝ where
  rel _ f _ := Regular f
  zero _ := .const _
  rat _ := .const _
  add := Regular.add
  mul := Regular.mul

private theorem g_slots (i : IdS) : Regular (fun j => j.g i) := .slot (.g i)

/-- Trace reversal. -/
def revForm (j : Inp ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  (Raw.rev_linear (g := j.g) (u := j.u)).mk'.toContinuousLinearMap

theorem revForm_apply (j : Inp ℝ) (v : Ten ℝ) : revForm j v = Raw.rev j.g j.u v := by rfl

private theorem rev_regular (v : Ten ℝ) (i : IdS) :
    Regular (fun j => Raw.rev j.g j.u v i) :=
  Raw.rev.polyrel poly 0 0 g 0 g_slots u 0 regular_u (fun _ => v) 0
    (fun _ => Regular.const _) i

theorem vreg_revForm : VReg revForm :=
  VReg.of_eval fun v => VReg.pi fun i => (rev_regular v i).vReg

/-- Pass from acceleration to stress. -/
def unaccelForm (j : Inp ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  (unaccel_linear j.g).mk'.toContinuousLinearMap

theorem unaccelForm_apply (j : Inp ℝ) (v : Ten ℝ) : unaccelForm j v = unaccel j.g v := by rfl

theorem vreg_unaccelForm : VReg unaccelForm :=
  VReg.of_eval fun v => VReg.pi fun i =>
    (((Regular.const (-half)).mul (regular_u s(0, 0))).mul (rev_regular v i)).vReg

private theorem b_lin (g u : Ten ℝ) (a : Aux ℝ) :
    IsLinearMap ℝ (fun z : X 4 × Four (X 4) => Raw.B g u a z.1 z.2) := by
  polylinear

/-- Local constraint correction: the first-order operator `B` applied to the value and
first derivatives of a constraint field. -/
def bForm (j : Inp ℝ) : (X 4 × Four (X 4)) →L[ℝ] Ten ℝ :=
  (b_lin j.g j.u j.a).mk'.toContinuousLinearMap

theorem bForm_apply (j : Inp ℝ) (v : X 4 × Four (X 4)) :
    bForm j v = Raw.B j.g j.u j.a v.1 v.2 := by rfl

theorem vreg_bForm : VReg bForm := by
  refine VReg.of_eval fun v => VReg.pi fun i => Regular.vReg ?_
  exact Raw.B.polyrel poly 0 0 g 0 g_slots u 0 regular_u
    Inp.a 0 (fun _ => Regular.slot _) (fun _ => v.1) 0 (fun _ => Regular.const _)
    (fun _ => v.2) 0 (fun _ _ => Regular.const _) i

end Inp

/-- Applying `unaccelForm` to pass from acceleration to stress.
(For a law `l`, use `s = l.freeze g`.) -/
theorem Frozen.unaccelForm_F (s : Frozen) {g : TenF} {x : X 4}
    (ht : Temporal (unpack (g x))) :
    (s.input g x).unaccelForm (s.F g x) = s.stress g x := by
  rw [Inp.unaccelForm_apply, s.F_eq_accel ht]
  exact unaccel_accel ht _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
