module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- internal

/-!
# Vertical transversality to the horizon

Near the marked axis, verticals are common to the two frames (aligned and
unaligned), and transverse by the small angular slope hypothesis `Flat`.
`gap_strict`: horizon gap strictly increases along them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Wedge Cyl Source Set
open Filter -- internal

variable {c : Config} {S : Station c}

abbrev up3 : X 3 := Pi.single 0 1
abbrev up4 : X 4 := X.cons 0 up3

theorem up4_eq : up4 = Pi.single 1 1 := /-impl-/ by ext i; fin_cases i <;> rfl

namespace Winds
open Extensions

variable (h : S.Winds)
include h

-- begin internal

private theorem many' : 1 ≤ (c.M : ℕ∞) := by have := h.many; norm_cast; omega

private theorem homogeneity (x : X 4) (hx : 0 < rad x) :
    |rad x * fderiv ℝ (S.H .inner) x up4| < 0.01 := by
  let H := S.H .inner
  let r := rad x
  let z := ang (X.tail x)
  let t := x 0
  let y := X.cons t z
  let f (v : ℝ) := z + v • up3
  have hr : rad y = 1 := by simpa [y, z, rad] using len_ang (rad_pos.mp hx)
  have Hz (p) (hp : 0 < rad p) : DifferentiableAt ℝ H p :=
    ((h.opt.horizon .inner).reg p trivial hp).diff h.many'
  have d : HasDerivAt f up3 0 := hasDerivAt_affine ..
  have c := hasDerivAt_const (0 : ℝ) t
  have d₁ := (Hz y (hr.symm ▸ one_pos)).along_path (c.xcons d) (by simp [f, y])
  have d₂ := (Hz x hx).along_path (c.xcons (d.const_smul r)) (by simp [f, t, z, r, rad])
  rw [show X.cons 0 (r • up3) = r • up4 by simp [up4, ← X.cons_smul], map_smul] at d₂
  have eq := d₂.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun _ =>
    (h.opt.horizon .inner).radial_smul _ _ hx))
  change |r • (fderiv ℝ H x) up4| < _
  rw [eq]
  change |(fderiv ℝ H y) up4| < _
  rw [up4_eq]
  exact h.opt.flat y hr 0

-- end internal

/-- Unaligned. -/
theorem up_gap {x : X 4} (hx : |(X.tail x - focus) 0| < 0.03) :
    DifferentiableAt ℝ (gap (S.H .inner)) x ∧
    0 < fderiv ℝ (gap (S.H .inner)) x up4 := /-impl-/ by
  have p : 0.01 < X.tail x 0 := by
    change |X.tail x 0 - 0.25| < _ at hx
    exact lt_trans (by norm_num) (lt_sub_iff_add_lt.mp (abs_lt.mp hx).1)
  have hr : 0 < rad x :=
    rad_pos.mpr (by intro e; rw [e] at p; norm_num at p)
  have g := (h.opt.horizon .inner).reg _ trivial hr
  refine ⟨((h.opt.horizon .inner).reg_gap trivial hr).diff h.many', ?_⟩
  rw [show gap (S.H .inner) = fun z => rad z - S.H .inner z from rfl,
    fderiv_fun_sub ((rad_cAt (k := 1) hr).diff1) (g.diff h.many'),
    sub_apply, fderiv_rad hr]
  apply pos_of_mul_pos_right _ hr.le
  have e : rad x * (ang (X.tail x) ⬝ᵥ X.tail up4) = X.tail x 0 := by
    rw [← smul_eq_mul, ← smul_dotProduct, rad, len_smul_ang]; simp [up4, up3]
  rw [mul_sub, e]
  exact sub_pos.mpr (lt_trans (abs_lt.mp (h.homogeneity x hr)).2 p)

/-- Preservation of verticality, hence of the sign test on a defining function. -/
theorem vertical {f : X 4 → ℝ} {x : X 4}
    (hx : |(X.tail (S.orbit.phi x) - focus) 0| < 0.03)
    (df : DifferentiableAt ℝ f (S.orbit.phi x)) (hp : 0 < fderiv ℝ f (S.orbit.phi x) up4) :
    (∃ a > (0 : ℝ), fderiv ℝ S.orbit.phi x up4 = a • up4) ∧
      0 < fderiv ℝ (f ∘ S.orbit.phi) x up4 := /-impl-/ by
  have v : (S.orbit.pose (x 0)).Valid := h.valid _
  obtain ⟨p, z⟩ := v.fwd_vertical _ ((v.fwd_strip _).mp hx)
  let w := pd 0 (S.orbit.pose (x 0)).fwd (X.tail x)
  have e : w = w 0 • up3 := by
    refine (X.cons_tail w).symm.trans ?_
    change X.tail w = 0 at z
    rw [z, show up3 = _ from X.cons_one_zero.symm, ← X.cons_smul]
    simp
  have r : CAt 1 S.orbit.pose (x 0) :=
    CAt.lower (h.frame _ trivial).fst (by norm_cast; have := h.rates.many; omega)
  have i : fderiv ℝ S.orbit.phi x up4 = w 0 • up4 := by
    rw [Aug.Play.phi, ← jac_mv, chart_mv r v, jac_mv]
    simp only [up4, X.cons_zero, X.tail_cons, zero_smul, zero_add, ← X.cons_smul, mul_zero]
    exact congrArg _ e
  refine ⟨⟨_, p, i⟩, ?_⟩
  have dp := (h.charted.reg x trivial).diff (by decide)
  rw [fderiv_comp x df dp, ContinuousLinearMap.comp_apply, i, map_smul]
  exact mul_pos p hp

/-- Aligned. -/
theorem gap_strict (t : ℝ) (θ : X 2) :
    StrictMonoOn (fun v => gap (S.H .inner) (S.orbit.phi (X.cons t (focus + X.cons v θ))))
      (Ioo (-0.03) 0.03) := /-impl-/ by
  let x (v : ℝ) := X.cons t (focus + X.cons v θ)
  let g := gap (S.H .inner) ∘ S.orbit.phi
  have d (v : ℝ) (hv : v ∈ Ioo (-0.03) 0.03) : 0 < _root_.deriv (g ∘ x) v := by
    have hx : |(X.tail (S.orbit.phi (x v)) - focus) 0| < 0.03 :=
      ((h.valid (x v 0)).fwd_strip (X.tail (x v))).mpr (by simpa [x] using abs_lt.mpr hv)
    obtain ⟨a, b⟩ := h.up_gap hx
    have dx : HasDerivAt x up4 v :=
      (hasDerivAt_const v t).xcons ((X.hasDerivAt_time v θ).const_add focus)
    have dg : DifferentiableAt ℝ g (x v) :=
      a.comp _ ((h.charted.reg _ trivial).diff (by decide))
    rw [(dg.hasFDerivAt.comp_hasDerivAt v dx).deriv]
    exact (h.vertical hx a b).2
  exact strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun v hv => (differentiableAt_of_deriv_ne_zero (d v hv).ne').continuousAt.continuousWithinAt)
    (fun v hv => d v (interior_subset hv))

theorem axis_gap (t : ℝ) :
    gap (S.H .inner) (S.orbit.phi (X.cons t focus)) = 0 := /-impl-/ by
  rw [h.axial]
  exact h.opt.mark_gap t

end Winds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
