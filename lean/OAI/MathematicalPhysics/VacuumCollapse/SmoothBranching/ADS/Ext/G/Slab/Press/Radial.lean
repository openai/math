module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Isotropic to body radial map

To test the slab energy criteria we use a radial interpolation
between an isotropic Schwarzschild-like parametrization at the inner end
and exact stereographic parametrization in the far region.
The adjustment from isotropic implements domain retreat along the aperture.

This file defines the parametrization and gives the radial identities underlying
verification of the slice criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Bill Ax Ultra _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Even functions -/

theorem analytic_dslope {f : ℝ → ℝ} (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (dslope f 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    obtain ⟨_, hp⟩ := (hf.contDiffAt (x := 0)).analyticAt
    exact (show AnalyticAt ℝ (dslope f 0) 0 from
      ⟨_, hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  refine ((contDiffAt_id.inv h).mul (hf.contDiffAt.sub (contDiffAt_const (c := f 0)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  simp only [dslope_of_ne _ hy, slope, sub_zero, smul_eq_mul]
  rfl

theorem even_factor {f : ℝ → ℝ} (hf : ContDiff ℝ ω f)
    (he : ∀ t, f (-t) = f t) :
    ∃ g, ContDiff ℝ ω g ∧ ∀ t, f t - f 0 = t^2 * g t := by
  refine ⟨_, analytic_dslope (analytic_dslope hf), fun t => ?_⟩
  have h := deriv_comp_neg f 0
  rw [funext he, neg_zero] at h
  have a := sub_smul_dslope f 0 t
  have b := sub_smul_dslope (dslope f 0) 0 t
  rw [dslope_same] at b
  simp only [sub_zero, smul_eq_mul] at a b
  rarith [a, b * t, h * t]

namespace Round

/-- In stereographic radius d, spatial areal radius is d/den. -/
def den (d : ℝ) : ℝ := 1 + (d/2)^2

def angle (d : ℝ) := 2 * Real.arctan (d/2)

/-- Angular Jacobian factor. -/
def angular : ℝ → ℝ := dslope angle 0

variable (d : ℝ)

theorem one_le : 1 ≤ den d := by unfold den; rarith [sq_nonneg (d/2)]

theorem pos : 0 < den d := zero_lt_one.trans_le (one_le d)

theorem den_sin : den d * Real.sin (angle d) = d := by
  rw [den, angle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  rarith

theorem den_cos : den d * Real.cos (angle d) = 1 - (d/2)^2 := by
  rw [den, angle, Real.cos_two_mul, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  rarith

theorem deriv_angle : HasDerivAt angle (den d)⁻¹ d := by
  convert ((Real.hasDerivAt_arctan _).comp d
    ((hasDerivAt_id' d).div_const 2)).const_mul 2 using 1 <;> try rfl
  rw [den, one_div]
  rarith

theorem angle_zero : angle 0 = 0 := by simp [angle]

theorem angular_zero : angular 0 = 1 := by
  rw [angular, dslope_same, (deriv_angle 0).deriv]
  simp [den]

theorem eq_angle : d * angular d = angle d := by
  simpa [angular, angle_zero] using sub_smul_dslope angle 0 d

theorem smooth : ContDiff ℝ ω angular := by
  unfold angular angle
  apply analytic_dslope
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const 2))

theorem even : angular (-d) = angular d := by
  by_cases h : d = 0
  · rw [h, neg_zero]
  apply mul_left_cancel₀ h
  rw [eq_angle, ← neg_neg (d * _), ← neg_mul, eq_angle]
  simp only [angle, neg_div, Real.arctan_neg]
  rarith

theorem angular_lower (hd : 0 < d) : (den d)⁻¹ ≤ angular d := by
  apply le_of_mul_le_mul_left _ hd
  rw [eq_angle, ← div_eq_mul_inv, div_le_iff₀ (pos d)]
  have h : 0 < angle d := mul_pos (by rarith) (Real.arctan_pos.mpr (by positivity))
  rarith [den_sin d, Real.sin_le h.le * pos d]

end Round

/-! ## Profile -/

/-- Angular factor and radial derivative. -/
structure Profile where
  H : ℝ → ℝ
  V : ℝ → ℝ

namespace Profile

def radius (p : Profile) (r : ℝ) := r * p.H r

structure Smooth (p : Profile) (r : ℝ) : Prop where
  cd : ∀ᶠ u in 𝓝 r, ContDiffAt ℝ ∞ p.H u
  slope : HasDerivAt p.radius (p.V r) r

def mix (p q : Profile) (f euler : ℝ → ℝ) : Profile where
  H r := p.H r + f r * (q.H r - p.H r)
  V r := p.V r + f r * (q.V r - p.V r) + euler r * (q.H r - p.H r)

theorem Smooth.mix {p q : Profile} {f e₁ : ℝ → ℝ} {r f' : ℝ}
    (hp : p.Smooth r) (hq : q.Smooth r) (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt f f' r) (he : e₁ r = r * f') :
    (p.mix q f e₁).Smooth r := by
  constructor
  · filter_upwards [hp.cd, hq.cd] with u a b
    exact a.add (hf.contDiffAt.mul (b.sub a))
  · have ex : (p.mix q f e₁).radius = fun u =>
        p.radius u + f u * (q.radius u - p.radius u) := by
      funext u; simp only [radius, Profile.mix]; rarith
    rw [ex]
    convert hp.slope.add (hd.mul (hq.slope.sub hp.slope)) using 1; try rfl
    simp only [Profile.mix, Pi.sub_apply, radius, he]
    rarith

end Profile

/-- Parameters: hole scale, pilot mass, adjusted second coefficient. -/
structure Rim where
  m : ℝ
  μ : ℝ
  c : ℝ

namespace Rim

variable (a : Rim)

def d (r : ℝ) := a.m * r

def straight : Profile where
  H r := 1 + (a.μ * r⁻¹ + a.c * (r⁻¹)^2)
  V r := 1 - a.c * (r⁻¹)^2

def round : Profile where
  H r := Round.angular (a.d r)
  V r := (Round.den (a.d r))⁻¹

def splice (r : ℝ) := (a.d r)^2 * r

def step (t : ℝ) := Real.smoothTransition (t - 1)

def slope (t : ℝ) := deriv step t * (3 * t)

def main : Profile :=
  a.straight.mix a.round (fun r => step (a.splice r)) (fun r => slope (a.splice r))

/-- Body radius. -/
def angle (r : ℝ) := a.m * a.main.radius r

open Classical in
def ratio (r : ℝ) :=
  if Real.cos (a.angle r) = 0 then Round.den (a.d r)
  else (1 - (a.d r / 2)^2) / Real.cos (a.angle r)

theorem cd_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cd_slope : ContDiff ℝ ∞ slope :=
  (contDiff_infty_iff_deriv.mp cd_step).2.mul (contDiff_const.mul contDiff_id)

variable {r : ℝ}

theorem straight_eq (hr : r ≠ 0) :
    a.straight.radius r = r + a.μ + a.c * r⁻¹ := by
  simp only [Profile.radius, straight]
  field_simp
  rarith

theorem round_eq (r : ℝ) :
    a.m * a.round.radius r = Round.angle (a.d r) := by
  rw [Profile.radius, ← mul_assoc]
  exact Round.eq_angle _

theorem d_deriv : HasDerivAt a.d a.m r := by
  have h := (hasDerivAt_id' r).const_mul a.m
  rw [mul_one] at h
  exact h

theorem straight_smooth (hr : r ≠ 0) : a.straight.Smooth r := by
  constructor
  · filter_upwards [eventually_ne_nhds hr] with u hu
    simp only [straight]
    fun_prop (disch := assumption)
  · refine HasDerivAt.congr_of_eventuallyEq
      (f := fun u => u + a.μ + a.c * u⁻¹) ?_
      ((eventually_ne_nhds hr).mono fun _ => a.straight_eq)
    convert ((hasDerivAt_id' r).add_const a.μ).add
      (((hasDerivAt_id' r).inv hr).const_mul a.c) using 1; try rfl
    simp only [straight]
    field_simp
    rarith

theorem round_smooth (hm : a.m ≠ 0) : a.round.Smooth r := by
  constructor
  · exact .of_forall fun u => ((Round.smooth.of_le le_top).comp
      (contDiff_const.mul contDiff_id)).contDiffAt
  · have e : a.round.radius = fun t => a.m⁻¹ * Round.angle (a.d t) := by
      funext t; rw [← a.round_eq, inv_mul_cancel_left₀ hm]
    rw [e]
    convert ((Round.deriv_angle _).comp r a.d_deriv).const_mul a.m⁻¹ using 1 <;> try rfl
    rw [mul_comm _ a.m, inv_mul_cancel_left₀ hm]
    rfl

theorem splice_cd : ContDiff ℝ ∞ a.splice := by unfold splice d; fun_prop

theorem main_smooth (hr : r ≠ 0) (hm : a.m ≠ 0) :
    a.main.Smooth r := by
  apply (a.straight_smooth hr).mix (a.round_smooth hm) (cd_step.comp a.splice_cd)
    (((contDiff_infty_iff_deriv.mp cd_step).1 _).hasDerivAt.comp r
      ((a.d_deriv.pow 2).mul (hasDerivAt_id' r)))
  norm_num [slope, splice, Pi.pow_apply, d]
  rarith

private theorem end_step {t c : ℝ} (h : step =ᶠ[𝓝 t] fun _ => c) :
    step t = c ∧ slope t = 0 := by
  refine ⟨h.self_of_nhds, ?_⟩
  simp [slope, h.deriv_eq]

theorem step_lo {t : ℝ} (h : t < 1) : step t = 0 ∧ slope t = 0 :=
  end_step ((eventually_lt_nhds h).mono fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by rarith [hx]))

theorem step_hi {t : ℝ} (h : 2 < t) : step t = 1 ∧ slope t = 0 :=
  end_step ((eventually_gt_nhds h).mono fun x hx =>
    Real.smoothTransition.one_of_one_le (by rarith [hx]))

theorem main_lo (h : a.splice r < 1) :
    a.main.H r = a.straight.H r ∧ a.main.V r = a.straight.V r := by
  simp [main, Profile.mix, step_lo h]

theorem main_hi (h : 2 < a.splice r) :
    a.main.H r = a.round.H r ∧ a.main.V r = a.round.V r := by
  simp [main, Profile.mix, step_hi h]

theorem angle_hi (h : 2 < a.splice r) :
    a.angle r = Round.angle (a.d r) := by
  rw [angle, ← a.round_eq, Profile.radius, Profile.radius, (a.main_hi h).1]

theorem ratio_hi (h : 2 < a.splice r) :
    a.ratio r = Round.den (a.d r) := by
  unfold ratio
  rw [a.angle_hi h, ← Round.den_cos]
  split
  · rfl
  · exact mul_div_cancel_right₀ _ ‹_›

theorem angle_deriv (hr : r ≠ 0) (hm : a.m ≠ 0) :
    HasDerivAt a.angle (a.m * a.main.V r) r :=
  (a.main_smooth hr hm).slope.const_mul _

end Rim

/-! ## Radial matrices -/

namespace Polar

open scoped Matrix

def tt : M4 := Matrix.vecMulVec dt dt
def rr (y : X4) : M4 := Matrix.vecMulVec (dr y) (dr y)
def aa (y : X4) : M4 := 1 - tt - rr y

def diag (y : X4) (t r a : ℝ) : M4 := t • tt + r • rr y + a • aa y

theorem dt_eq : dt = tx 1 0 := ext4 rfl rfl rfl rfl

theorem dot_dr (y u : X4) :
    dr y ⬝ᵥ u = dir (sp y) ⬝ᵥ sp u := by
  rw [dotProduct, Fin.sum_univ_succ, show dr y 0 = 0 from rfl, zero_mul, zero_add]
  simp only [dr, tx_succ]
  rfl

theorem dt_dot (u : X4) : dt ⬝ᵥ u = u 0 := by
  rw [dt_eq, tx_single_zero, single_dotProduct, one_mul]

variable {y : X4}

theorem projections (hy : srad y ≠ 0) :
    tt * tt = tt ∧ tt * rr y = 0 ∧ rr y * tt = 0 ∧ rr y * rr y = rr y := by
  have h : dr y ⬝ᵥ dr y = 1 := by
    rw [dot_dr, dr, sp_tx]
    exact rad_eq_one.mp (rad_dir fun h => hy (rad_eq_zero.mpr h))
  simp [tt, rr, Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm (dr y) dt,
    h, show dt 0 = 1 from rfl, show dr y 0 = 0 from rfl]

theorem project (hy : srad y ≠ 0) (t r a : ℝ) :
    diag y t r a * tt = t • tt ∧
    diag y t r a * rr y = r • rr y ∧
    diag y t r a * aa y = a • aa y := by
  have u : diag y t r a * tt = t • tt := by
    simp [diag, aa, add_mul, sub_mul, projections hy]
  have v : diag y t r a * rr y = r • rr y := by
    simp [diag, aa, add_mul, sub_mul, projections hy]
  refine ⟨u, v, ?_⟩
  rw [aa, mul_sub, mul_sub, mul_one, u, v, diag, aa]
  abel

theorem mul (hy : srad y ≠ 0) (t r a t' r' a' : ℝ) :
    diag y t r a * diag y t' r' a' = diag y (t*t') (r*r') (a*a') := by
  change _ * (_ + _ + _) = _
  rw [mul_add, mul_add]
  simp only [mul_smul_comm, project hy, smul_smul, mul_comm t' t, mul_comm r' r, mul_comm a' a]
  rfl

variable (y) (t r a t' r' a' : ℝ)

theorem transpose : (diag y t r a)ᵀ = diag y t r a := by
  simp [diag, aa, tt, rr, Matrix.transpose_vecMulVec]

theorem smul (s : ℝ) :
    s • diag y t r a = diag y (s*t) (s*r) (s*a) := by
  simp [diag, smul_add, smul_smul]

theorem sub :
    diag y t r a - diag y t' r' a' = diag y (t-t') (r-r') (a-a') := by
  simp only [diag, sub_smul]
  abel

theorem unit : diag y t t t = t • (1 : M4) := by
  simp only [diag, aa, smul_sub]; abel

theorem alt : diag y t r a = a • (1 : M4) + (t - a) • tt + (r - a) • rr y := by
  simp only [diag, aa, sub_smul, smul_sub]
  abel

theorem row (j : Fin 4) : diag y t r a 0 j = if j = 0 then t else 0 := by
  rw [alt]
  cases j using Fin.cases <;>
    simp [tt, rr, dt_eq, dr, Matrix.vecMulVec, eq_comm (a := (0 : Fin 4))]

theorem spatial (i : Fin 3) (j : Fin 4) :
    diag y t r a i.succ j = a * (if i.succ = j then 1 else 0) +
      (r - a) * (dir (sp y) i * dr y j) := by
  rw [alt]
  simp [tt, rr, dt_eq, dr, dir, srad, Matrix.vecMulVec, Matrix.one_apply]

theorem scalar :
    diag y t a a = Matrix.diagonal (tx t (fun _ => a)) := by
  ext i j
  cases i using Fin.cases
  · simp [row, Matrix.diagonal_apply, eq_comm]
  · rw [spatial, Matrix.diagonal_apply, tx_succ]
    simp

variable {y}

private theorem rank_det (x : X3) (c : ℝ) :
    (Matrix.of fun i j => a * (if i = j then (1 : ℝ) else 0) + c * (x i * x j)).det =
      (a + c * (x ⬝ᵥ x)) * a^2 := by
  rw [Matrix.det_fin_three]
  simp [dotProduct, Fin.sum_univ_three]
  rarith

theorem det (hy : srad y ≠ 0) :
    (diag y t r a).det = t*r*a^2 := by
  have hd : dir (sp y) ⬝ᵥ dir (sp y) = 1 :=
    rad_eq_one.mp (rad_dir fun h => hy (rad_eq_zero.mpr h))
  have M : (diag y t r a).submatrix Fin.succ Fin.succ = Matrix.of fun i j =>
      a * (if i = j then 1 else 0) + (r - a) * (dir (sp y) i * dir (sp y) j) := by
    ext i j
    simp only [Matrix.submatrix_apply, spatial, Matrix.of_apply, dr, tx_succ, Fin.succ_inj]
    rfl
  rw [Matrix.det_succ_row_zero]
  simp [row]
  rw [M, rank_det, hd]
  rarith

theorem congr {x : X4} (h : dr x = dr y) : diag x t r a = diag y t r a := by
  simp only [diag, aa, rr, h]

end Polar

/-! ## Profile action -/

theorem sp_ne {y : X4} (hy : srad y ≠ 0) : sp y ≠ 0 :=
  fun h => hy (rad_eq_zero.mpr h)

theorem continuous_srad : Continuous srad :=
  continuous_rad.comp (spCLM 3).continuous

theorem cd_srad {y : X4} {k : ℕ∞ω} (hy : srad y ≠ 0) :
    ContDiffAt ℝ k srad y :=
  (contDiffAt_rad (sp_ne hy)).comp y (spCLM 3).contDiff.contDiffAt

theorem fderiv_srad {y : X4} (hy : srad y ≠ 0) (u : X4) :
    fderiv ℝ srad y u = dr y ⬝ᵥ u := by
  change fderiv ℝ (SmoothBranching.rad ∘ (spCLM 3)) y u = _
  rw [fderiv_comp (f := ⇑(spCLM 3)) y (differentiableAt_rad (sp_ne hy)) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv, Polar.dot_dr]
  exact fderiv_rad (sp_ne hy) _

namespace Profile

def act (p : Profile) (y : X4) := tx (y 0) (p.H (srad y) • sp y)

def mat (p : Profile) (y : X4) := Polar.diag y 1 (p.V (srad y)) (p.H (srad y))

variable {p : Profile} {y : X4}

theorem srad_act (h : 0 ≤ p.H (srad y)) :
    srad (p.act y) = p.radius (srad y) := by
  change SmoothBranching.rad (sp (p.act y)) = _
  rw [act, sp_tx, rad_smul, abs_of_nonneg h, mul_comm]
  rfl

theorem dr_act (h : 0 < p.H (srad y)) : dr (p.act y) = dr y := by
  change tx 0 (dir (sp (p.act y))) = _
  rw [act, sp_tx, dir_smul h]
  rfl

theorem Smooth.act (h : p.Smooth (srad y)) (hy : srad y ≠ 0) :
    Cal.SmoothNear p.act y := by
  filter_upwards [continuous_srad.continuousAt.eventually h.cd,
    continuous_srad.continuousAt.eventually_ne hy] with x hx hx'
  exact (contDiff_apply ℝ ℝ 0).contDiffAt.tx
    ((hx.comp x (cd_srad hx')).smul (spCLM 3).contDiff.contDiffAt)

theorem Smooth.jac (h : p.Smooth (srad y)) (hy : srad y ≠ 0) :
    Cal.Jac p.act y = p.mat y := by
  have hp := (h.cd.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hv := h.slope.unique ((hasDerivAt_id' _).mul hp)
  have hs := ((cd_srad (k := 1) hy).differentiableAt (by simp)).hasFDerivAt
  ext i j
  rw [mat]
  change fderiv ℝ (fun x => p.act x i) y (Pi.single j 1) = _
  cases i using Fin.cases
  · rw [Polar.row]
    change fderiv ℝ ⇑(ContinuousLinearMap.proj 0 : X4 →L[ℝ] ℝ) y _ = _
    simp [Pi.single_apply, eq_comm]
  · rename_i i
    let P : X4 →L[ℝ] ℝ := ContinuousLinearMap.proj i.succ
    rw [Polar.spatial]
    have e : (fun x => p.act x i.succ) = (p.H ∘ srad) * ⇑P := by
      funext x; rw [Profile.act, tx_succ]; rfl
    rw [e, ((hp.hasFDerivAt.comp y hs).mul P.hasFDerivAt).fderiv]
    simp [P, fderiv_srad hy, Pi.single_apply]
    have hh : srad y * dir (sp y) i = y i.succ :=
      congrFun (rad_smul_dir (sp y)) i
    rw [hv, ← hh]
    rarith

/-- Conjugate a single metric value. -/
def cong (p : Profile) (y : X4) (M : M4) :=
  (p.mat y).transpose * M * p.mat y

variable (p)

theorem cong_diag (hy : srad y ≠ 0) (t r a : ℝ) :
    p.cong y (Polar.diag y t r a) =
      Polar.diag y t ((p.V (srad y))^2*r) ((p.H (srad y))^2*a) := by
  rw [cong, mat, Polar.transpose, Polar.mul hy, Polar.mul hy]
  congr 1 <;> rarith

/-- Lapse at mapped radius. -/
def lapse (μ r : ℝ) := 1 - 2 * μ / p.radius r

/-- Schwarzschild metric transformed by the profile. -/
def schwarz (μ : ℝ) (y : X4) :=
  let f := p.lapse μ (srad y)
  Polar.diag y (-f) ((p.V (srad y))^2 * f⁻¹) ((p.H (srad y))^2)

variable {p}

theorem cong_schwarzR (hy : srad y ≠ 0) (hp : 0 < p.H (srad y)) (μ : ℝ) :
    p.cong y (schwarzR μ (p.act y)) = p.schwarz μ y := by
  have e : schwarzR μ (p.act y) = Polar.diag y
      (-p.lapse μ (srad y)) (p.lapse μ (srad y))⁻¹ 1 := by
    simp only [schwarzR, srad_act hp.le, dr_act hp, Polar.diag, one_smul]
    rfl
  rw [e, cong_diag _ hy, mul_one]
  rfl

end Profile

namespace Rim

def place (a : Rim) (y : X4) := a.m • a.main.act y

/-- Compactification-compatible metric pullback. -/
def metric (a : Rim) (g : X4 → M4) (y : X4) :=
  (a.ratio (srad y))^2 • a.main.cong y (g (a.place y))

variable {a : Rim} {y : X4}

theorem srad_place (hm : 0 < a.m) (hp : 0 < a.main.H (srad y)) :
    srad (a.place y) = a.angle (srad y) := by
  rw [srad, place, sp_smul, rad_smul, abs_of_pos hm, angle, ← Profile.srad_act hp.le]

theorem dr_place (hm : 0 < a.m) (hp : 0 < a.main.H (srad y)) :
    dr (a.place y) = dr y := by
  change tx 0 (dir (sp (a.place y))) = _
  rw [place, sp_smul, dir_smul hm]
  exact Profile.dr_act hp

/-- Far zone: exact form of compact spherical comparison. -/
theorem metric_hi (hy : srad y ≠ 0) (hm : 0 < a.m) (hp : 0 < a.main.H (srad y))
    (h : 2 < a.splice (srad y)) (b : Ticks ℝ) (hb : b.m = a.m) :
    a.metric b.schR y =
      Polar.diag y (-(Round.den (a.d (srad y)))^2 * a.main.lapse 1 (srad y))
        ((a.main.lapse 1 (srad y))⁻¹) 1 := by
  let f := a.main.lapse 1 (srad y)
  let θ := a.angle (srad y)
  let B := Round.den (a.d (srad y))
  let u := Real.sin θ / θ
  have hf : (1 - 2*b.m / a.angle (srad y)) = f := by
    dsimp [f, Profile.lapse]
    rw [hb, angle, mul_comm 2 a.m, mul_div_mul_left _ _ hm.ne', mul_one]
  have e : b.schR (a.place y) = Polar.diag y (-f) f⁻¹ (u^2) := by
    simp only [Ticks.schR, srad_place hm hp, dr_place hm hp, hf]
    rfl
  have ev : B * a.main.V (srad y) = 1 := by
    rw [(a.main_hi h).2]
    exact mul_inv_cancel₀ (Round.pos _).ne'
  have hs : B * Real.sin θ = a.m * srad y := by
    unfold B θ
    rw [a.angle_hi h, Round.den_sin]
    rfl
  have hθ : θ ≠ 0 := mul_ne_zero hm.ne' (mul_ne_zero hy hp.ne')
  have eu : B * u * a.main.H (srad y) = 1 := by
    unfold u
    rw [← mul_div_assoc, hs, div_mul_eq_mul_div, mul_assoc]
    exact div_self hθ
  rw [metric, e, a.main.cong_diag hy, Polar.smul, a.ratio_hi h]
  change Polar.diag y (B^2 * -f) (B^2 * _) (B^2 * _) = Polar.diag y (-B^2 * f) f⁻¹ 1
  congr 1
  · rarith
  · rw [← mul_assoc, ← mul_pow, ev, one_pow, one_mul]
  · rw [mul_comm _ (u^2), ← mul_assoc, ← mul_pow, ← mul_pow, eu, one_pow]

end Rim

/-! ## Schwarzschild in isotropic coordinates -/

def isotropic : Profile := Rim.straight ⟨0, 1, 1/4⟩

theorem isotropic_schwarz {y : X4} (hy : 3/2 ≤ srad y) :
    isotropic.schwarz 1 y = schwarz y := by
  let r := srad y
  let p := ψ (sp y)
  have hr : 3/2 ≤ r := hy
  have hr' : 1 < r := by rarith [hr]
  have rn : r ≠ 0 := by rarith [hr]
  have hp : p = 1 + 1/2 * r⁻¹ := by
    unfold p ψ softRad
    change 1 + 1 / (2 * (1 + Real.smoothTransition (2 * (r-1)) * (r-1))) = _
    rw [Real.smoothTransition.one_of_one_le (by rarith [hr]), one_mul, add_sub_cancel]
    field_simp
  have hpp : 1 < p := by rarith [hp, inv_pos.mpr (show 0 < r by rarith [hr])]
  have pn : p ≠ 0 := by rarith [hpp]
  have np : 2 - p ≠ 0 := by rarith [hp, inv_lt_one_of_one_lt₀ hr']
  have ha : isotropic.H r = p^2 := by
    change 1 + (1 * r⁻¹ + 1/4 * r⁻¹^2) = _
    rw [hp]; rarith
  have hv : isotropic.V r = p * (2-p) := by
    change 1 - 1/4 * r⁻¹^2 = _
    rw [hp]; rarith
  have hl : isotropic.lapse 1 r = ((2-p)/p)^2 := by
    rw [Profile.lapse, Profile.radius, ha]
    field_simp
    rarith [hp * r, mul_inv_cancel₀ rn]
  rw [schwarz, ← Polar.scalar y]
  change Polar.diag y (-(isotropic.lapse 1 r))
    ((isotropic.V r)^2 * (isotropic.lapse 1 r)⁻¹) ((isotropic.H r)^2) =
    Polar.diag y (-((2-p)/p)^2) (p^4) (p^4)
  rw [hl, hv, ha]
  congr 1
  · field_simp
  · rarith

/-! ## Shell facts -/

theorem edge_bounds : edge ∈ Set.Ioo (9/5) 2 := by
  have h : √3 < 2 := Real.sqrt_lt' (by rarith) |>.mpr (by rarith)
  have h' : 8/5 < √3 := Real.lt_sqrt_of_sq_lt (by rarith)
  unfold edge
  exact ⟨by rarith [h'], by rarith [h]⟩

theorem edge_eq : (3 - edge - 1) * edge = 1 / 4 := by
  unfold edge
  rarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by rarith)]

theorem edge_pos : 0 < edge := by rarith [edge_bounds.1]

theorem z_eq (m : ℝ) (x : X3) :
    z m x = 1 - (m * SmoothBranching.rad x / 2)^2 := by
  rw [z, ← rad_sq]
  rarith

theorem shell_iff {m : ℝ} (hm : 0 < m) (x : X3) :
    x ∈ shell m ↔ SmoothBranching.rad x ∈ Set.Icc edge (2 / m) := by
  change (edge ≤ SmoothBranching.rad x ∧ _) ↔ (edge ≤ SmoothBranching.rad x ∧ _)
  rw [z_eq, sub_nonneg, le_div_iff₀ hm]
  apply and_congr_right
  intro _
  rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by have := rad_nonneg x; positivity)]
  constructor <;> intro h <;> rarith [h]

theorem eye_shell {m : ℝ} {x : X3} (hm : 0 < m) (hx : x ∈ eye m) : x ∈ shell m := by
  have : m * SmoothBranching.rad x ≤ 1/2 := hx.2
  exact (shell_iff hm x).mpr ⟨hx.1, (le_div_iff₀ hm).mpr (by rarith [this])⟩

namespace Rim

structure Setup (a : Rim) : Prop where
  pos : 0 < a.m
  small : a.m ≤ 1/100
  mass : a.μ ∈ Set.Icc 0 (11/10)
  second : a.c ∈ Set.Icc 0 (1/2)
  start : 3 ≤ a.straight.radius edge

def zone (a : Rim) : Set ℝ := Set.Icc edge (2 / a.m)

structure Node (a : Rim) (r : ℝ) : Prop where
  angular : 1/4 ≤ a.main.H r
  radial : 1/4 ≤ a.main.V r
  cut : 2 < a.splice r ∨ 1/2 ≤ Real.cos (a.angle r)
  low : 1/2 ≤ a.ratio r

structure Frame (a : Rim) : Prop extends Setup a where
  node : ∀ r ∈ a.zone, a.Node r

variable {a : Rim} {r : ℝ}

theorem Node.hpos (h : a.Node r) : 0 < a.main.H r := by rarith [h.angular]

namespace Setup

variable (h : a.Setup)
include h

theorem mq : edge < 2/a.m :=
  (lt_div_iff₀ h.pos).mpr (by rarith [edge_bounds.2 * h.pos, h.small])

theorem edge_splice : a.splice edge < 1 := by
  have hm : a.m * edge < 1/2 := by rarith [edge_bounds.2 * h.pos, h.small]
  have hm' := mul_pos h.pos edge_pos
  have hs : (a.m*edge)^2 < 1/4 := by rarith [hm * hm', hm]
  unfold splice d
  rarith [hs * edge_pos, edge_bounds.2]

theorem edge_angle : a.angle edge = a.m * a.straight.radius edge := by
  rw [angle, Profile.radius, Profile.radius, (a.main_lo h.edge_splice).1]

theorem wall_angle : a.angle (2/a.m) = Real.pi / 2 := by
  have e : a.d (2/a.m) = 2 := mul_div_cancel₀ _ h.pos.ne'
  rw [a.angle_hi _, e, Round.angle, div_self (by rarith : (2:ℝ) ≠ 0), Real.arctan_one]
  · rarith
  rw [splice, e]
  rarith [h.mq, edge_bounds.1]

theorem sharp (hr : edge ≤ r) :
    a.straight.H r ∈ Set.Icc 1 3 ∧ 1/2 ≤ a.straight.V r := by
  have hp := edge_pos.trans_le hr
  have np := inv_pos.mpr hp
  have hn := inv_lt_one_of_one_lt₀ (show 1 < r by rarith [hr, edge_bounds.1])
  have hs : r⁻¹^2 ≤ 1 := by rarith [hn * np, hn]
  have lo := mul_nonneg h.mass.1 np.le
  have sq := sq_nonneg r⁻¹
  have lo' := mul_nonneg h.second.1 sq
  have hi : a.c * r⁻¹^2 ≤ 1/2 := by rarith [h.second.2 * sq, hs]
  simp only [straight]
  exact ⟨⟨by rarith [lo, lo'], by rarith [h.mass.2 * np, hn, hi]⟩, by rarith [hi]⟩

theorem reach (hr : edge ≤ r) : 3 ≤ a.straight.radius r := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici edge) :=
    (a.straight_smooth (edge_pos.trans_le hx).ne').slope
  refine h.start.trans ((strictMonoOn_of_deriv_pos (convex_Ici edge)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_).monotoneOn
    Set.self_mem_Ici hr hr)
  intro x hx
  rw [(hd _ (interior_subset hx)).deriv]
  rarith [(h.sharp (interior_subset hx)).2]

end Setup

theorem zone_pos (hr : r ∈ a.zone) : 0 < r := edge_pos.trans_le hr.1

namespace Frame

variable (h : a.Frame)
include h

theorem cont : ContinuousOn a.angle a.zone :=
  fun _ hr => (a.angle_deriv (zone_pos hr).ne' h.pos.ne').continuousAt.continuousWithinAt

theorem mono : StrictMonoOn a.angle a.zone := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.cont
  intro r hr
  have hr' : r ∈ a.zone := interior_subset hr
  rw [(a.angle_deriv (zone_pos hr').ne' h.pos.ne').deriv]
  exact mul_pos h.pos (by rarith [(h.node r hr').radial])

theorem angles (hr : r ∈ a.zone) :
    a.angle r ∈ Set.Icc (a.m * a.straight.radius edge) (Real.pi/2) := by
  rw [← h.edge_angle, ← h.wall_angle]
  exact ⟨h.mono.monotoneOn ⟨le_rfl, h.mq.le⟩ hr hr.1,
    h.mono.monotoneOn hr ⟨h.mq.le, le_rfl⟩ hr.2⟩

theorem reach (hr : r ∈ a.zone) : a.main.radius r ∈ Set.Icc 3 (2/a.m) := by
  have ha := h.angles hr
  rw [angle] at ha
  exact ⟨h.start.trans (le_of_mul_le_mul_left ha.1 h.pos),
    (le_div_iff₀ h.pos).mpr (by rarith [ha.2, Real.pi_le_four])⟩

end Frame

end Rim

def aperture (b : Ticks ℝ) (e : ℝ) := 3 + (10 + e) * b.gap

def rim (b : Ticks ℝ) (e : ℝ) : Rim :=
  ⟨b.m, b.mass, (aperture b e - edge - b.mass) * edge⟩

theorem edge_radius (b : Ticks ℝ) (e : ℝ) :
    (rim b e).straight.radius edge = aperture b e := by
  rw [Rim.straight_eq _ edge_pos.ne']
  simp only [rim]
  rw [mul_assoc, mul_inv_cancel₀ edge_pos.ne']
  rarith

theorem c_eq (b : Ticks ℝ) (e : ℝ) :
    (rim b e).c = 1/4 + ((10 + e)*b.gap - (b.mass - 1)) * edge := by
  simp only [rim, aperture]
  rarith [edge_eq]

theorem rim_setup {b : Ticks ℝ} {e : ℝ}
    (hb : b.GoodR) (he : e ∈ Set.Icc 0 1) : (rim b e).Setup := by
  have g : 0 < (10 + e) * b.gap := mul_pos (by rarith [he.1]) hb.gap_pos
  have g₀ : b.gap ≤ 1/1000 := by linarith only [hb.gap_le]
  have g' : (10 + e) * b.gap ≤ 11/1000 := by rarith [he.2 * hb.gap_pos, g₀]
  have ml : 999/1000 ≤ b.mass := by linarith only [hb.mass_mem.1]
  have mu : b.mass ≤ 1001/1000 := by linarith only [hb.mass_mem.2]
  refine ⟨hb.m_pos, hb.m_le.trans (by norm_num), ?_, ?_, ?_⟩
  · simp only [rim]
    exact ⟨by rarith [ml], by rarith [mu]⟩
  · rw [c_eq]
    exact ⟨by rarith [g * edge_pos, mu * edge_pos, edge_bounds.2],
      by rarith [g' * edge_pos, ml * edge_pos, edge_bounds.2]⟩
  · rw [edge_radius, aperture]
    rarith [g]

theorem place_lane {b : Ticks ℝ} {e : ℝ} (hb : b.GoodR) (he : 0 ≤ e)
    (hf : (rim b e).Frame) {y : X4} (hy : srad y ∈ (rim b e).zone) :
    (rim b e).place y ∈ b.LaneR e ∧ (rim b e).place y ∈ b.DomR (-1/4) := by
  have hl : (rim b e).place y ∈ b.LaneR e := by
    have ha := hf.angles hy
    rw [edge_radius, ← Rim.srad_place hf.pos (hf.node _ hy).hpos] at ha
    exact ha
  refine ⟨hl, le_trans ?_ hl.1, hl.2.trans (by rarith [hb.halo_pos])⟩
  exact mul_le_mul_of_nonneg_left (by rarith [he * hb.gap_pos, hb.gap_pos]) hb.m_pos.le

/-! ## Time centering -/

theorem of_sp {E : Type*} {f : X4 → E}
    (h : ∀ x, StationaryAt f x) {y x : X4} (e : sp y = sp x) : f y = f x := by
  have hu := h x (y 0 - x 0)
  rw [shiftT, ← e, show x 0 + (y 0 - x 0) = y 0 by rarith, tx_sp] at hu
  exact hu

theorem dr_eq {x y : X4} (h : sp x = sp y) : dr x = dr y := by
  simp only [dr, srad, h]

theorem schwarzR_eq (μ : ℝ) {x y : X4} (h : sp x = sp y) :
    schwarzR μ x = schwarzR μ y := by simp only [schwarzR, dr, srad, h]

private theorem dm_sp {u : X4 → M4}
    (h : ∀ x y, sp x = sp y → u x = u y) (x y : X4) (e : sp x = sp y) :
    EE.Spot.dm u x = EE.Spot.dm u y := by
  let v := x - y
  have hs : sp v = 0 := by rw [show v = _ from rfl, sp_sub, e, sub_self]
  ext i j k
  let f : X4 → ℝ := fun z => u z j k
  change fderiv ℝ f x (Pi.single i 1) = fderiv ℝ f y _
  have ef : (fun z => f (z+v)) = f := by
    funext z; dsimp [f]; rw [h (z+v) z (by rw [sp_add, hs, add_zero])]
  rw [show x = y + v by dsimp [v]; abel, ← fderiv_comp_add_right, ef]

theorem ricci_sp {u : X4 → M4}
    (h : ∀ x, StationaryAt u x) {x y : X4} (e : sp x = sp y) :
    EE.Spot.ricci u x = EE.Spot.ricci u y := by
  have hd := dm_sp (fun _ _ => of_sp h)
  have hdd : EE.Spot.ddm u x = EE.Spot.ddm u y := by
    funext i j
    exact congrFun (dm_sp (fun _ _ he => congrFun (hd _ _ he) j) _ _ e) i
  rw [EE.Spot.ricci, EE.Spot.ricci, hdd, hd x y e, of_sp h e]

def recenter (s : Seed ℝ) (t : ℝ) : Seed ℝ :=
  { s with cloth := fun x => s.cloth (x + tx t 0) }

private theorem ann_shift {C : ℝ} {f g : X4 → M4} {x v : X4}
    (he : ∀ z, sp (z+v) = sp z)
    (hf : AnnBoundR C 2 f (x+v)) (hg : g = fun z => f (z+v)) :
    AnnBoundR C 2 g x := by
  intro n hn u i j
  have hp : probeR (x+v) = probeR x := by
    funext k
    simp only [probeR, srad, he]
  rw [hg, iteratedFDeriv_comp_add_right, ← hp]
  exact hf n hn u i j

theorem air_recenter {C η : ℝ} {s : Seed ℝ} (hs : s.air C η) (t : ℝ) :
    (recenter s t).air C η := by
  let v : X4 := tx t 0
  have he (x : X4) : sp (x+v) = sp x := by unfold v; rw [sp_add, sp_tx, add_zero]
  have hr (x : X4) : srad (x+v) = srad x := by simp only [srad, he]
  have hd (x : X4) : x ∈ s.DomR (-1/4) → x + v ∈ s.DomR (-1/4) := by
    simp only [Ticks.DomR, Set.mem_ofPred_eq, hr]
    exact id
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, hu.smooth, hu.stationary, hu.symm, hu.mass, hu.close, hu.ricci, ?_, ?_⟩
  · intro x hx
    rw [← hr x]
    refine ann_shift he (hu.gap _ (hd _ hx)) ?_
    funext z
    rw [of_sp hu.stationary (show sp (s.m⁻¹ • (z+v)) = sp (s.m⁻¹ • z) by
      rw [sp_smul, he, sp_smul])]
    rfl
  · intro x hx
    refine ann_shift he (hu.ann _ (hd _ hx)) ?_
    funext z
    simp only [Pi.sub_apply, Ticks.schR, dr, srad, he]
    rfl

/-! ## Regularity of comparison metrics -/

theorem cd_outer {k : ℕ∞ω} :
    ContDiff ℝ k (fun v : X4 => Matrix.vecMulVec v v) := by
  change ContDiff ℝ k (fun v : X4 => fun i j => v i * v j)
  fun_prop

variable {y : X4} {k : ℕ∞ω}

theorem cd_rr (hy : srad y ≠ 0) : ContDiffAt ℝ k Polar.rr y :=
  cd_outer.contDiffAt.comp y (contDiffAt_const.tx
    ((contDiffAt_dir (sp_ne hy)).comp y (spCLM 3).contDiff.contDiffAt))

theorem cd_schwarzR (μ : ℝ) (hy : srad y ≠ 0) (hl : 1 - 2*μ / srad y ≠ 0) :
    ContDiffAt ℝ k (schwarzR μ) y := by
  have hr := cd_rr (k := k) hy
  have hp : ContDiffAt ℝ k (fun x => 1 - 2*μ / srad x) y :=
    contDiffAt_const.sub (contDiffAt_const.div (cd_srad hy) hy)
  exact ((hp.neg.smul contDiffAt_const).add ((hp.inv hl).smul hr)).add
    (contDiffAt_const.sub hr)

theorem cd_schR (b : Ticks ℝ) (hy : srad y ≠ 0) (hl : 1 - 2*b.m / srad y ≠ 0) :
    ContDiffAt ℝ k b.schR y := by
  have hr := cd_rr (k := k) hy
  have hs := cd_srad (k := k) hy
  have hp : ContDiffAt ℝ k (fun x => 1 - 2*b.m / srad x) y :=
    contDiffAt_const.sub (contDiffAt_const.div hs hy)
  exact ((hp.neg.smul contDiffAt_const).add ((hp.inv hl).smul hr)).add
    (((hs.sin.div hs hy).pow 2).smul (contDiffAt_const.sub hr))

/-! ## Calibration target

At the zoom of a day, the mass need not be infinitesimal. We want to have
`Calibrated` at some **positive real** threshold η. Only this low-order
certification involves absolute closeness. It's centered in time: we can
use a Seed obtained by recentering.
-/

structure Nominal (C η : ℝ) (s : Seed ℝ) (e : ℝ) : Prop where
  ticks : s.GoodR
  span : e ∈ Set.Icc 0 1
  scale : s.m ≤ η
  gap : s.gap ≤ η
  air : s.air C η
  smooth : ContDiff ℝ ∞ s.g

def template (s : Seed ℝ) (e : ℝ) :=
  (rim s.toTicks e).metric s.g

structure Close (s : Seed ℝ) (e : ℝ) (d : Data) (p : Params) : Prop where
  mass : d.m = s.m
  time : 0 < d.δ
  regular : Regular d.gBar p (shell d.m)
  tolerance : ∀ x ∈ shell d.m,
    let f := d.atAngle d.gBar p.2 - template s e
    ContDiffAt ℝ ∞ f (d.pt p x) ∧ ann d.m 2 f (d.pt p x) ≤ d.m ^ 4

def Calibrated (o : Ops) (C η penalty K : ℝ) : Prop :=
  ∀ s e, Nominal C η s e →
    (rim s.toTicks e).Frame ∧
    ∀ d p, Close s e d p → o.neat d p ∧ (o.sample d p).stable penalty K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
