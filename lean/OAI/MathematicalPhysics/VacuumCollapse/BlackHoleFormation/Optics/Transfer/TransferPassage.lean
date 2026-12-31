module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Outgoing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse

/-!
# Radial isometry between charts
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open _root_.Set _root_.Filter Kerr
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Passage between cylinder presentations of Kerr

Bundle parameters and record rescaling relations. In the outgoing chart
we work at unit mass.
-/

open Kerr.Model

def normalize (p : V 4) : V 4 := tx 0 ((mass p)⁻¹ • spin p)

lemma normalize_zero : normalize 0 = 0 := by
  rw [normalize, spin_zero, smul_zero, tx_zero_zero]

lemma tendsto_normalize : Tendsto normalize (𝓝 0) (𝓝 0) := by
  have h : ContDiffAt ℝ ∞ normalize 0 :=
    contDiffAt_const.tx ((contDiff_mass.contDiffAt.inv (mass_pos zero_small).ne').smul
      contDiff_spin.contDiffAt)
  simpa only [normalize_zero] using h.continuousAt.tendsto

/-- Kerr parameters for the two presentations. -/
structure Passage where
  σ : Gauge
  p : V 4
  hp : ‖p‖ < 1/100
  hp' : ‖normalize p‖ < 1/100

namespace Passage
variable (d : Passage)

abbrev p' := normalize d.p
abbrev m := mass d.p
abbrev a := spin d.p
abbrev h := xPlus d.p
abbrev κ := kappa d.p

lemma mpos : 0 < d.m := mass_pos d.hp
lemma hpos : 0 < d.h := xPlus_pos d.hp
lemma κpos : 0 < d.κ := kappa_pos d.hp

lemma mass' : mass d.p' = 1 := add_zero _
lemma spin' : spin d.p' = d.m⁻¹ • d.a := sp_tx _ _

lemma spinSq' : d.m ^ 2 * spinSq d.p' = spinSq d.p := by
  rw [spinSq, pow_two, mul_assoc, ← smul_eq_mul d.m, ← smul_eq_mul d.m, ← smul_dotProduct,
    ← dotProduct_smul, d.spin', smul_smul, mul_inv_cancel₀ d.mpos.ne', one_smul]
  rfl

lemma A' (r : ℝ) : A d.p' (d.m * r) = A d.p r := by
  rw [A, A, mul_pow]
  rarith [d.spinSq' * (r ^ 2)]

lemma D' (r : ℝ) : D d.p' (d.m * r) = D d.p r := by
  rw [D, D, d.A', d.mass', mul_one, ← mul_assoc]

lemma P' (r : ℝ) : P d.p' (d.m * r) = d.m ^ 2 * P d.p r := by
  rw [P, P, mul_pow, d.D', mul_assoc]

lemma h' : xPlus d.p' = d.m * d.h := by
  have hr : d.m * d.h < 2 := by
    rarith [((mass_mem d.hp).2) * d.hpos, (xPlus_bounds d.hp).2]
  have e : D d.p' (d.m * d.h) = 0 := (d.D' _).trans (D_plus d.hp)
  rw [D_factor d.hp'] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (factor_pos d.hp' hr).ne')

/-- Angular velocity d.rate times d.a in the outgoing chart. -/
def rate := d.m * d.h ^ 2 / A d.p d.h

lemma omega' : omega d.p' = d.rate • d.a := by
  rw [omega_eq d.hp', d.h', d.A', d.spin', smul_smul]
  unfold rate
  congr 1
  rw [div_mul_eq_mul_div]
  congr 1
  rarith [(mul_inv_cancel₀ d.mpos.ne') * (d.m * d.h ^ 2)]

end Passage

/-!
## Primitive with logarithmic singularity
-/

/-- Regular part of a primitive of `f x / (a - x)`. -/
@[no_expose] def regular (a : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f a * Real.log a - ∫ x in (0:ℝ)..r, dslope f a x

def primitive (a : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  regular a f r - f a * Real.log (a - r)

lemma primitive_zero (a : ℝ) (f : ℝ → ℝ) : primitive a f 0 = 0 := by
  rw [primitive, regular, intervalIntegral.integral_same, sub_zero, sub_zero, sub_self]

structure LogData (I : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  op : IsOpen I
  int : I.OrdConnected
  base : 0 ∈ I
  point : a ∈ I
  diff : ∀ r ∈ I, DifferentiableAt ℝ f r

namespace LogData

variable {I : Set ℝ} {a : ℝ} {f : ℝ → ℝ} (h : LogData I a f) {r : ℝ}
include h

private lemma cont : ContinuousOn (dslope f a) I :=
  (continuousOn_dslope (h.op.mem_nhds h.point)).mpr
    ⟨fun x hx => (h.diff x hx).continuousAt.continuousWithinAt, h.diff _ h.point⟩

private lemma deriv_regular (hr : r ∈ I) : HasDerivAt (regular a f) (-dslope f a r) r :=
  (intervalIntegral.integral_hasDerivAt_right
    (h.cont.mono (h.int.uIcc_subset h.base hr)).intervalIntegrable
    (h.cont.stronglyMeasurableAtFilter h.op r hr)
    (h.cont.continuousAt (h.op.mem_nhds hr))).const_sub _

lemma cd_regular (hr : r ∈ I) : ContDiffAt ℝ 1 (regular a f) r := by
  apply ContDiffOn.contDiffAt _ (h.op.mem_nhds hr)
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen h.op, contDiffOn_zero]
  exact ⟨fun _ hx => (h.deriv_regular hx).differentiableAt.differentiableWithinAt, by simp,
    h.cont.neg.congr fun _ hx => (h.deriv_regular hx).deriv⟩

lemma cd_primitive (hr : r ∈ I) (hlt : r < a) : ContDiffAt ℝ 1 (primitive a f) r :=
  (h.cd_regular hr).sub (contDiffAt_const.mul
    ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr hlt).ne'))

lemma deriv_primitive (hr : r ∈ I) (hlt : r < a) :
    HasDerivAt (primitive a f) (f r / (a-r)) r := by
  have hn := (sub_pos.mpr hlt).ne'
  have e : f r / (a-r) = -dslope f a r - f a * (-1 / (a-r)) := by
    have t := sub_smul_dslope f a r
    rw [smul_eq_mul] at t
    rw [div_eq_iff hn]
    rarith [t, (div_mul_cancel₀ (-1) hn) * (f a)]
  rw [e]
  exact (h.deriv_regular hr).sub ((((hasDerivAt_id' r).const_sub a).log hn).const_mul _)

lemma tendsto_primitive (hp : 0 < f a) : Tendsto (primitive a f) (𝓝[<] a) atTop := by
  have hg : Tendsto (fun x => a - x) (𝓝[<] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
    ⟨by rw [← sub_self a]; exact tendsto_const_nhds.sub nhdsWithin_le_nhds,
     eventually_mem_nhdsWithin.mono fun x hx => sub_pos.mpr (show x < a from hx)⟩
  have hl : Tendsto (fun x => f a * Real.log (a - x)) (𝓝[<] a) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hg).const_mul_atBot hp
  obtain ⟨b, hb⟩ := exists_lt (regular a f a)
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((h.cd_regular h.point).continuousAt.eventually (lt_mem_nhds hb)),
    hl.eventually (eventually_le_atBot (b-c))] with x hx hlog
  unfold primitive
  rarith [hx, hlog]

end LogData

/-!
## Radial shifts

Projecting from ingoing to outgoing coordinates takes a time shift and
a rotation. The radial derivatives involve `ℓ`, equal to `(1-s)/P` away
from scri and the horizon. We give an
expression regular up to the horizon after extracting a simple pole,
and use this to control the shifts up to logarithmic terms.
-/

namespace Passage
variable (d : Passage)

/-- Regularized numerator: on the exterior, gap times `ℓ`. -/
def chartNumer (r : ℝ) : ℝ :=
  (d.h - r) * blend r + (1 - blend r) / (r ^ 2 * (rPlus d.p - r * spinSq d.p))

def ℓ (r : ℝ) : ℝ := d.chartNumer r / (d.h - r)

def tNumer (r : ℝ) : ℝ :=
  (A d.p r / d.m) * d.chartNumer r - d.m * (d.h - r)

def rNumer (r : ℝ) : ℝ :=
  r ^ 2 * d.chartNumer r + d.σ.G (d.m * r) * (d.h - r)

/-- Time shift. -/
def T : ℝ → ℝ := primitive d.h d.tNumer

/-- Rotation about d.a. -/
def R : ℝ → ℝ := primitive d.h d.rNumer

lemma T_zero : d.T 0 = 0 := primitive_zero ..
lemma R_zero : d.R 0 = 0 := primitive_zero ..

variable {r : ℝ}

lemma chartNumer_far (hr : r ≤ 1/5) : d.chartNumer r = d.h - r := by
  rw [chartNumer, blend_far hr, sub_self, zero_div, add_zero, mul_one]

private lemma chartDen_ne (hr : r < 2) (hne : r ≠ 0) :
    r ^ 2 * (rPlus d.p - r * spinSq d.p) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hne) (factor_pos d.hp hr).ne'

lemma ℓ_P (hr : r < d.h) : d.ℓ r * P d.p r = 1 - s d.p r := by
  by_cases hn : r = 0
  · rw [hn, s_far _ (by rarith), P, zero_pow two_ne_zero]; rarith
  have ne := d.chartDen_ne (hr.trans (band_lt (xPlus_mem d.hp))) hn
  rw [ℓ, div_mul_eq_mul_div, div_eq_iff (sub_pos.mpr hr).ne', chartNumer,
    s, P, D_factor d.hp]
  rarith [(div_mul_cancel₀ (1 - blend r) ne) * (d.h - r)]

lemma ℓ_s (hr : r < d.h) : d.ℓ r * (1 + s d.p r) = b d.p r := by
  by_cases hn : r = 0
  · have h : r ≤ 1/5 := by rarith [hn]
    rw [ℓ, d.chartNumer_far h, div_self (sub_pos.mpr hr).ne', s_far _ h, b_far _ h]
    rarith
  have h : 0 < P d.p r := mul_pos (sq_pos_of_ne_zero hn) (D_pos_outer d.hp hr)
  apply mul_right_cancel₀ h.ne'
  rarith [(d.ℓ_P hr) * (1 + s d.p r), profile d.hp r]

lemma cd_chartNumer (hr : r < 2) : ContDiffAt ℝ ∞ d.chartNumer r := by
  by_cases hn : r = 0
  · refine ((contDiffAt_const (c := d.h)).sub contDiffAt_id).congr_of_eventuallyEq ?_
    filter_upwards [Iic_mem_nhds (show r < 1/5 by rarith [hn])] with _ he
    exact d.chartNumer_far he
  exact ((contDiffAt_const.sub contDiffAt_id).mul contDiff_blend.contDiffAt).add
    ((contDiffAt_const.sub contDiff_blend.contDiffAt).div
      ((contDiffAt_id.pow 2).mul
        (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const))) (d.chartDen_ne hr hn))

lemma t_logData : LogData (Ioo (-1/20) 2) d.h d.tNumer := by
  refine ⟨isOpen_Ioo, ordConnected_Ioo, ⟨by rarith, zero_lt_two⟩,
    ⟨by rarith [d.hpos], band_lt (xPlus_mem d.hp)⟩, fun x hx => ?_⟩
  have hA : ContDiffAt ℝ ∞ (A d.p) x :=
    contDiff_A_joint.contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have h : ContDiffAt ℝ ∞ d.tNumer x :=
    ((hA.div contDiffAt_const d.mpos.ne').mul (d.cd_chartNumer hx.2)).sub
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
  exact h.differentiableAt (by simp)

lemma r_logData : LogData (Ioo (-1/20) 2) d.h d.rNumer := by
  refine { d.t_logData with diff := fun x hx => ?_ }
  have hg : ContDiffAt ℝ ∞ (fun x => d.σ.G (d.m * x)) x :=
    (d.σ.cd _ (by rarith [d.mpos * hx.1, (mass_mem d.hp).2])).comp x
      (contDiffAt_const.mul contDiffAt_id)
  have h : ContDiffAt ℝ ∞ d.rNumer x :=
    ((contDiffAt_id.pow 2).mul (d.cd_chartNumer hx.2)).add
      (hg.mul (contDiffAt_const.sub contDiffAt_id))
  exact h.differentiableAt (by simp)

private lemma widen (hr : r ∈ Ico 0 d.h) : r ∈ Ioo (-1/20) 2 :=
  ⟨by rarith [hr.1], hr.2.trans d.t_logData.point.2⟩

lemma cd_T (hr : r ∈ Ico 0 d.h) : ContDiffAt ℝ 1 d.T r :=
  d.t_logData.cd_primitive (d.widen hr) hr.2

lemma cd_R (hr : r ∈ Ico 0 d.h) : ContDiffAt ℝ 1 d.R r :=
  d.r_logData.cd_primitive (d.widen hr) hr.2

lemma deriv_T (hr : r ∈ Ico 0 d.h) :
    HasDerivAt d.T (A d.p r / d.m * d.ℓ r - d.m) r := by
  have h := d.t_logData.deriv_primitive (d.widen hr) hr.2
  rw [tNumer, sub_div, mul_div_cancel_right₀ _ (sub_pos.mpr hr.2).ne',
    mul_div_assoc] at h
  exact h

lemma deriv_R (hr : r ∈ Ico 0 d.h) :
    HasDerivAt d.R (r ^ 2 * d.ℓ r + d.σ.G (d.m * r)) r := by
  have h := d.r_logData.deriv_primitive (d.widen hr) hr.2
  rw [rNumer, add_div, mul_div_cancel_right₀ _ (sub_pos.mpr hr.2).ne',
    mul_div_assoc] at h
  exact h

lemma t_residue : d.tNumer d.h = (d.m * d.κ)⁻¹ := by
  have ha := A_pos d.p d.h
  have hk := d.κpos
  have e : d.h ^ 2 * (rPlus d.p - d.h * spinSq d.p) = 2 * d.κ * A d.p d.h := by
    rarith [kappa_mul_A d.hp, (plus_spinSq d.hp) * (d.h ^ 2)]
  rw [tNumer, chartNumer, sub_self, zero_mul, zero_add, mul_zero, sub_zero, e,
    blend_inner (by rarith [(xPlus_bounds d.hp).1])]
  have hm := d.mpos
  field_simp
  rarith

lemma r_residue : d.rNumer d.h = d.rate * d.tNumer d.h := by
  rw [rNumer, rate, tNumer, sub_self, mul_zero, mul_zero, add_zero, sub_zero]
  have ha := A_pos d.p d.h
  have hm := d.mpos
  field_simp

lemma tendsto_T : Tendsto d.T (𝓝[<] d.h) atTop := by
  apply d.t_logData.tendsto_primitive
  rw [t_residue]
  exact inv_pos.mpr (mul_pos d.mpos d.κpos)

/-- Bounded remainder after extracting the logarithm. -/
lemma bound_T : ∃ C, ∀ r ∈ Icc 0 d.h,
    |d.T r + (d.m * d.κ)⁻¹ * Real.log (d.h - r)| ≤ C := by
  have h : ContinuousOn (regular d.h d.tNumer) (Icc 0 d.h) := by
    refine fun r hr => (d.t_logData.cd_regular ?_).continuousAt.continuousWithinAt
    exact ⟨by rarith [hr.1], hr.2.trans_lt d.t_logData.point.2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨C, fun r hr => ?_⟩
  rw [T, primitive, d.t_residue, sub_add_cancel, ← Real.norm_eq_abs]
  exact hC r hr

/-- No singular part in the co-rotating angle. -/
lemma regular_angle : ContinuousAt (fun r => d.R r - d.rate * d.T r) d.h := by
  have h : (fun r => d.R r - d.rate * d.T r) =
      fun r => regular d.h d.rNumer r - d.rate * regular d.h d.tNumer r := by
    funext r
    rw [R, T, primitive, primitive, d.r_residue]
    rarith
  rw [h]
  exact (d.r_logData.cd_regular d.r_logData.point).continuousAt.sub
    (continuousAt_const.mul (d.t_logData.cd_regular d.t_logData.point).continuousAt)

end Passage

/-!
## Transition on the exterior

Transition functions and their regularity. We work with the two Kerr
presentations separately rather than form a quotient.
-/

/-- Exterior of either cylinder (includes scri but not the horizon). -/
def Ext (p z : V 4) : Prop := x z ∈ Ico 0 (xPlus p)

lemma Ext.band {p z : V 4} (hz : Ext p z) (hp : ‖p‖ < 1/100) :
    x z ∈ band :=
  ⟨by rarith [hz.1], hz.2.trans (xPlus_mem hp).2⟩

lemma ext_scri {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z = 0) :
    Ext p z := ⟨hz.ge, hz ▸ xPlus_pos hp⟩

namespace Passage
variable (d : Passage)

/-- Transition to outgoing coordinates. -/
def out (z : V 4) : V 4 :=
  polar (z 0 / d.m + d.T (x z)) (d.m * x z)
    (rot d.a (d.R (x z)) (ang z))

/-- Transition to ingoing coordinates. -/
def back (z : V 4) : V 4 :=
  polar (d.m * (z 0 - d.T (x z / d.m))) (x z / d.m)
    (rot d.a (-d.R (x z / d.m)) (ang z))

lemma out_time (z : V 4) : d.out z 0 = z 0 / d.m + d.T (x z) := rfl
lemma back_time (z : V 4) : d.back z 0 = d.m * (z 0 - d.T (x z / d.m)) := rfl

lemma hlt : d.h < 2 := band_lt (xPlus_mem d.hp)
lemma hlt' : xPlus d.p' < 2 := band_lt (xPlus_mem d.hp')

section Out
variable {z : V 4} (hz : Ext d.p z)
include hz

lemma x_lt : x z < 2 := hz.2.trans d.hlt

lemma mul_x_lt : d.m * x z < xPlus d.p' := by
  rw [d.h']
  exact mul_lt_mul_of_pos_left hz.2 d.mpos

private lemma out_unit : rad (rot d.a (d.R (x z)) (ang z)) = 1 :=
  (rad_rot ..).trans (rad_ang (d.x_lt hz))

lemma out_x : x (d.out z) = d.m * x z :=
  x_polar _ ((d.mul_x_lt hz).trans d.hlt') (d.out_unit hz)

lemma out_ang : ang (d.out z) = rot d.a (d.R (x z)) (ang z) :=
  ang_polar _ ((d.mul_x_lt hz).trans d.hlt') (d.out_unit hz)

lemma out_ext : Ext d.p' (d.out z) := by
  rw [Ext, d.out_x hz]
  exact ⟨mul_nonneg d.mpos.le hz.1, d.mul_x_lt hz⟩

lemma back_out : d.back (d.out z) = z := by
  rw [back, d.out_time, d.out_x hz, d.out_ang hz, mul_div_cancel_left₀ _ d.mpos.ne',
    ← rot_add, neg_add_cancel, rot_zero, add_sub_cancel_right,
    mul_div_cancel₀ _ d.mpos.ne', polar_repr]

lemma cd_out : ContDiffAt ℝ 1 d.out z := by
  have hx := contDiffAt_x (k := 1) (d.x_lt hz)
  exact contDiffAt_polar
    ((((contDiff_apply ℝ ℝ _).contDiffAt).div contDiffAt_const d.mpos.ne').add
      ((d.cd_T hz).comp z hx))
    (contDiffAt_const.mul hx)
    (contDiffAt_rot contDiffAt_const ((d.cd_R hz).comp z hx) (contDiffAt_ang (d.x_lt hz)))

lemma diff_out : DifferentiableAt ℝ d.out z := (d.cd_out hz).differentiableAt one_ne_zero

end Out

lemma out_scri {z : V 4} (hz : x z = 0) : x (d.out z) = 0 := by
  rw [d.out_x (ext_scri d.hp hz), hz, mul_zero]

lemma out_ang_scri {z : V 4} (hz : x z = 0) : ang (d.out z) = ang z := by
  rw [d.out_ang (ext_scri d.hp hz), hz, d.R_zero, rot_zero]

section Back
variable {z : V 4}

section
variable (hz : x z < xPlus d.p')
include hz

lemma div_x_lt : x z / d.m < d.h := by
  rw [div_lt_iff₀ d.mpos, mul_comm, ← d.h']
  exact hz

private lemma back_unit : rad (rot d.a (-d.R (x z / d.m)) (ang z)) = 1 :=
  (rad_rot ..).trans (rad_ang (hz.trans d.hlt'))

lemma back_x : x (d.back z) = x z / d.m :=
  x_polar _ ((d.div_x_lt hz).trans d.hlt) (d.back_unit hz)

lemma back_ang : ang (d.back z) = rot d.a (-d.R (x z / d.m)) (ang z) :=
  ang_polar _ ((d.div_x_lt hz).trans d.hlt) (d.back_unit hz)

lemma out_back : d.out (d.back z) = z := by
  rw [out, d.back_time, d.back_x hz, d.back_ang hz, ← rot_add, add_neg_cancel, rot_zero,
    mul_div_cancel_left₀ _ d.mpos.ne', sub_add_cancel, mul_div_cancel₀ _ d.mpos.ne',
    polar_repr]

end

variable (hz : Ext d.p' z)
include hz

lemma back_range : x z / d.m ∈ Ico 0 d.h := ⟨div_nonneg hz.1 d.mpos.le, d.div_x_lt hz.2⟩
lemma back_ext : Ext d.p (d.back z) := by
  rw [Ext, d.back_x hz.2]
  exact d.back_range hz

lemma cd_back : ContDiffAt ℝ 1 d.back z := by
  have hx := hz.2.trans d.hlt'
  have hw := (contDiffAt_x (k := 1) hx).div contDiffAt_const d.mpos.ne'
  have he := d.back_range hz
  exact contDiffAt_polar
    (contDiffAt_const.mul ((contDiff_apply ℝ ℝ _).contDiffAt.sub ((d.cd_T he).comp z hw)))
    hw (contDiffAt_rot contDiffAt_const (((d.cd_R he).comp z hw).neg) (contDiffAt_ang hx))

lemma d_out_back (v : V 4) :
    fderiv ℝ d.out (d.back z) (fderiv ℝ d.back z v) = v := by
  have h : d.out ∘ d.back =ᶠ[𝓝 z] id :=
    (continuous_x.continuousAt.eventually (gt_mem_nhds hz.2)).mono fun _ => d.out_back
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (d.diff_out (d.back_ext hz))
    ((d.cd_back hz).differentiableAt one_ne_zero), h.fderiv_eq, fderiv_id]
  rfl

end Back
end Passage

/-!
## Isometry on the exterior

The transition preserves the unphysical metric (including at scri,
not just conformally). Compute the lifted differential on the frame
components: the `δ` components are simply rotated, the `θ` component
picks up a multiple of `dx` in addition to the mass rescaling.
-/

namespace Passage
variable (d : Passage) {z : V 4} (hz : Ext d.p z)
include hz

local notation "ℛ" => rot d.a (d.R (x z))

lemma differential (u : V 4) :
    fderiv ℝ d.out z u =
      dpolar (d.out z)
        (u 0 / d.m + (A d.p (x z) / d.m * d.ℓ (x z) - d.m) * fderiv ℝ x z u)
        (d.m * fderiv ℝ x z u)
        (((x z ^ 2 * d.ℓ (x z) + d.σ.G (d.m * x z)) * fderiv ℝ x z u) • ℛ (v d.p z) +
          ℛ (fderiv ℝ ang z u)) := by
  have : ∃ f : ℝ → V 4, f 0 = z ∧ HasDerivAt f u 0 := by
    refine ⟨fun t => z + t • u, by simp only [zero_smul, add_zero], ?_⟩
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  obtain ⟨f, rfl, hf⟩ := this
  refine ((d.diff_out hz).hasFDerivAt.comp_hasDerivAt 0 hf).unique ?_
  have hx := d.x_lt hz
  have hr := (differentiableAt_x hx).hasFDerivAt.comp_hasDerivAt 0 hf
  have hn := (differentiableAt_ang hx).hasFDerivAt.comp_hasDerivAt 0 hf
  have ht := ((hasDerivAt_pi.mp hf 0).div_const d.m).add ((d.deriv_T hz).comp_of_eq 0 hr rfl)
  rw [v, rot_comm]
  exact hasDerivAt_polar ht (hr.const_mul d.m)
    (deriv_rot d.a ((d.deriv_R hz).comp_of_eq 0 hr rfl) hn)
    ((d.mul_x_lt hz).trans d.hlt')
    ((rad_rot ..).trans (rad_ang hx))

lemma differential_time_tangent (u : V 4) (hu : fderiv ℝ x z u = 0) :
    fderiv ℝ d.out z u 0 = u 0 / d.m := by
  rw [d.differential hz, dpolar_time, hu, mul_zero, add_zero]

private lemma lt_out : x (d.out z) < 2 := (d.out_ext hz).2.trans d.hlt'

private lemma out_perp (u : V 4) (k : ℝ) :
    ang (d.out z) ⬝ᵥ (k • ℛ (v d.p z) + ℛ (fderiv ℝ ang z u)) = 0 := by
  rw [d.out_ang hz, dotProduct_add, dotProduct_smul, dot_rot, dot_rot,
    ang_dot_v, ang_dot_fderiv (d.x_lt hz), smul_zero, add_zero]

lemma differential_x (u : V 4) :
    fderiv ℝ x (d.out z) (fderiv ℝ d.out z u) = d.m * fderiv ℝ x z u := by
  rw [d.differential hz, fderiv_x_dpolar (d.lt_out hz) (d.out_perp hz u _)]

private lemma v_out : v d.p' (d.out z) = d.m⁻¹ • ℛ (v d.p z) := by
  rw [v, v, d.spin', d.out_ang hz, map_smul, LinearMap.smul_apply, rot_comm]

private lemma q_out : q d.p' (d.out z) = q d.p z := by
  unfold q c μ
  rw [d.out_ang hz, d.out_x hz, d.spin', smul_dotProduct, smul_eq_mul, axis_dot_rot,
    mul_mul_mul_comm, mul_inv_cancel₀ d.mpos.ne', one_mul]

local notation:max "liftOut " u:max => d.σ.lift d.p' (d.out z) *ᵥ fderiv ℝ d.out z u

private lemma ang_liftOut (u : V 4) :
    fderiv ℝ ang (d.out z) (liftOut u) =
      (x z ^ 2 * d.ℓ (x z) * fderiv ℝ x z u) • ℛ (v d.p z) + ℛ (fderiv ℝ ang z u) := by
  rw [Gauge.ang_lift _ _ (d.lt_out hz), d.differential_x hz, d.differential hz,
    fderiv_ang_dpolar (d.lt_out hz) (d.out_perp hz u _), d.v_out hz, d.out_x hz, smul_smul,
    add_sub_right_comm, ← sub_smul]
  congr 2
  rarith [(mul_inv_cancel₀ d.mpos.ne') * (d.σ.G (d.m * x z) * fderiv ℝ x z u)]

private lemma θ_liftOut (u : V 4) :
    d.m * θ d.p' (d.out z) (liftOut u) =
      θ d.p z u + q d.p z * d.ℓ (x z) * fderiv ℝ x z u := by
  rw [θ, d.ang_liftOut hz, d.v_out hz, smul_dotProduct, smul_eq_mul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dot_rot, dot_rot, Gauge.lift_time, d.differential_x hz,
    d.differential hz, dpolar_time, θ, mul_sub, ← mul_assoc d.m d.m⁻¹,
    mul_inv_cancel₀ d.mpos.ne']
  rarith [div_mul_cancel₀ (u 0) d.mpos.ne',
    (div_mul_cancel₀ (A d.p (x z)) d.mpos.ne') * (d.ℓ (x z) * fderiv ℝ x z u),
    (A_eq (d.x_lt hz) d.p) * (d.ℓ (x z) * fderiv ℝ x z u)]

private lemma δ_liftOut (u : V 4) :
    δ d.p' (d.out z) (liftOut u) = ℛ (δ d.p z u) := by
  rw [δ, d.ang_liftOut hz, d.v_out hz, d.out_x hz, d.q_out hz, smul_smul, δ, map_sub, map_smul,
    add_comm, add_sub_assoc, ← sub_smul]
  have e (M X Q t : ℝ) (hn : M ≠ 0) :
      (M * X) ^ 2 / Q * t * M⁻¹ = X ^ 2 / Q * (M * t) := by
    rw [mul_pow, mul_div_assoc]
    rarith [(mul_inv_cancel₀ hn) * (M * (X ^ 2 / Q) * t)]
  rw [e _ _ _ _ d.mpos.ne', d.θ_liftOut hz, mul_add, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (q_pos ..).ne', add_comm (_ * θ ..), sub_add_cancel_left,
    neg_smul, sub_eq_add_neg]

omit hz in
private lemma shift_identity (P Q M L s b t₁ t₂ T₁ T₂ x₁ x₂ : ℝ) (hQ : Q ≠ 0)
    (ht₁ : M * T₁ = t₁ + Q * L * x₁)
    (ht₂ : M * T₂ = t₂ + Q * L * x₂)
    (hs : L * P = 1 - s)
    (hb : L * (1 + s) = b) :
    -(M^2 * P / Q) * T₁ * T₂ + (T₁ * (M*x₂) + T₂ * (M*x₁)) =
      -(P/Q) * t₁ * t₂ + s * (t₁*x₂ + t₂*x₁) + b * Q * x₁ * x₂ := by
  have h : Q * L * (P/Q) = 1 - s := by
    rarith [hs, (div_mul_cancel₀ P hQ) * L]
  rw [mul_div_assoc]
  calc
    _ = -(P/Q) * (M*T₁) * (M*T₂) + ((M*T₁)*x₂ + (M*T₂)*x₁) := by rarith
    _ = _ := by
      rw [ht₁, ht₂]
      rarith [h * (t₁*x₂ + t₂*x₁ + Q*L*x₁*x₂), hb * (Q*x₁*x₂)]

lemma isometry (u w : V 4) :
    bil (d.σ.metric d.p' (d.out z)) (fderiv ℝ d.out z u) (fderiv ℝ d.out z w) =
      bil (g d.p z) u w := by
  have hx := d.lt_out hz
  rw [Gauge.bil_metric, bil_g, gForm, gForm, d.out_x hz, d.P', d.q_out hz, zero_mul,
    zero_mul, zero_mul, add_zero, one_mul, d.δ_liftOut hz, d.δ_liftOut hz, dot_rot,
    Gauge.x_lift _ _ hx, Gauge.x_lift _ _ hx, d.differential_x hz, d.differential_x hz]
  exact congrArg (· + _) (shift_identity _ _ _ _ _ _ _ _ _ _ _ _ (q_pos ..).ne'
    (d.θ_liftOut hz _) (d.θ_liftOut hz _) (d.ℓ_P hz.2) (d.ℓ_s hz.2))

end Passage

/-!
## Time orientation

The hovering vector at each point of the exterior (including scri)
fixes the time orientation in both charts.
-/

namespace Passage
variable (d : Passage) {z : V 4}

private lemma ne_zero {u : V 4} (h : 0 < u 0) : u ≠ 0 :=
  fun e => h.ne' (congrFun e 0)

section
variable (hz : Ext d.p z)
include hz

private lemma slice : Sliced (g d.p z) := sliced_g d.hp (hz.band d.hp)
private lemma slice' : Sliced (d.σ.metric d.p' (d.out z)) :=
  d.σ.sliced d.hp' ((d.out_ext hz).band d.hp')

lemma time_out (u : V 4) :
    (Cone.ofSlice (d.σ.metric d.p' (d.out z))).time (fderiv ℝ d.out z u) ↔
      (Cone.ofSlice (g d.p z)).time u := by
  have hi := d.slice hz
  have ho := d.slice' hz
  have hx := d.x_lt hz
  have h := bil_hover_in _ hx (P_nonneg_outer d.hp hz.2.le)
  have ht : 0 < hover d.p z 0 := (hover_time ..).symm ▸ zero_lt_one
  have ht' : 0 < fderiv ℝ d.out z (hover d.p z) 0 := by
    rw [d.differential_time_tangent hz _ (hover_x _ hx)]
    exact div_pos ht d.mpos
  have hc := hi.causal_iff.mpr ⟨h, ht.le⟩
  have hc' := ho.causal_iff.mpr ⟨by rwa [d.isometry hz], ht'.le⟩
  rw [hi.good.time_iff_of_causal hc (ne_zero ht),
    ho.good.time_iff_of_causal hc' (ne_zero ht'), Cone.ofSlice_g, d.isometry hz, d.isometry hz]
  rfl

lemma causal_out (u : V 4) :
    (Cone.ofSlice (d.σ.metric d.p' (d.out z))).causal (fderiv ℝ d.out z u) ↔
      (Cone.ofSlice (g d.p z)).causal u := by
  have h := (d.slice hz).good
  obtain ⟨w, hw⟩ := h.exists_time
  rw [h.causal_iff hw, (d.slice' hz).good.causal_iff ((d.time_out hz w).mpr hw),
    Cone.ofSlice_g, d.isometry hz, d.isometry hz]
  rfl

end

lemma time_back (hz : Ext d.p' z) (u : V 4) :
    (Cone.ofSlice (g d.p (d.back z))).time (fderiv ℝ d.back z u) ↔
      (Cone.ofSlice (d.σ.metric d.p' z)).time u := by
  rw [← d.time_out (d.back_ext hz), d.d_out_back hz, d.out_back hz.2]

lemma causal_back (hz : Ext d.p' z) (u : V 4) :
    (Cone.ofSlice (g d.p (d.back z))).causal (fderiv ℝ d.back z u) ↔
      (Cone.ofSlice (d.σ.metric d.p' z)).causal u := by
  rw [← d.causal_out (d.back_ext hz), d.d_out_back hz, d.out_back hz.2]

end Passage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer
