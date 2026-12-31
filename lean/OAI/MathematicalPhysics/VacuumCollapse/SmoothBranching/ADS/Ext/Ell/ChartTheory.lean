module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Natural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Algebra.Order.Star.Real

/-!
# Properties of the Kerr reference pair

The exterior properties reduce by a radial coordinate change to BL.
The model at zero spin is especially useful: both local Wick and
exterior imaginary-time metrics are ordinary real positive definite
metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Ax

namespace Chart
open scoped RealArith

open Kerr

variable {a : ℝ} {p : V 4}

/-! ## Horizon centering -/

def blRadius (a r : ℝ) := r + cut r * (rplus a - 2)

lemma blRadius_gt (a : ℝ) {r : ℝ} (hr : 2 < r) :
    rplus a < blRadius a r := by
  have h : cut r ≤ 1 := Real.smoothTransition.le_one _
  unfold blRadius; rarith [hr, h * rplus_le a]

lemma blRadius_pos (a : ℝ) (hp : p ∈ extDom) : 0 < blRadius a (srad p) :=
  (rplus_pos _).trans (blRadius_gt a hp)

lemma cd_blRadius (a : ℝ) : ContDiff ℝ ∞ (blRadius a) :=
  contDiff_id.add (cut_cd.mul contDiff_const)

lemma deriv_blRadius_pos (a r : ℝ) : 0 < deriv (blRadius a) r := by
  have m : Monotone (fun r => cut r * (rplus a - 2)) := fun _ _ h =>
    mul_le_mul_of_nonpos_right
      (Real.smoothTransition.monotone (by linarith))
      (sub_nonpos.mpr (rplus_le a))
  unfold blRadius
  rw [deriv_fun_add (show DifferentiableAt ℝ (fun r => r) r from differentiableAt_id)
      (((cut_cd.differentiable (by simp)) r).mul_const _),
    deriv_id'']
  exact add_pos_of_pos_of_nonneg one_pos m.deriv_nonneg

lemma radius_overlap (a : ℝ) (hp : p ∈ overlap) :
    blRadius a (srad p) = rplus a + (srad p - 2) := by
  rw [blRadius, cut_one hp.2.le]; rarith

lemma radius_overlap_deriv (a : ℝ) (hp : p ∈ overlap) :
    deriv (blRadius a) (srad p) = 1 := by
  have e : blRadius a =ᶠ[𝓝 (srad p)] fun r => r + (rplus a - 2) := by
    filter_upwards [gt_mem_nhds hp.2] with r hr
    rw [blRadius, cut_one hr.le, one_mul]
  rw [e.deriv_eq, deriv_add_const, deriv_id'']

lemma recentre_time (a : ℝ) (p : V 4) : recentre a p 0 = p 0 := by
  simp [recentre, dr]

lemma recentre_space (a : ℝ) (p : V 4) :
    sp (recentre a p) = blRadius a (srad p) • unitDir p := by
  rw [recentre, sp_add, sp_smul, dr, sp_tx, blRadius, add_smul,
    unitDir, srad, rad_smul_dir]
  rfl

lemma srad_recentre (a : ℝ) (hp : p ∈ extDom) :
    srad (recentre a p) = blRadius a (srad p) := by
  rw [srad, recentre_space, rad_smul, rad_unitDir (srad_pos hp), mul_one,
    abs_of_pos (blRadius_pos a hp)]

lemma unitDir_recentre (a : ℝ) (hp : p ∈ extDom) :
    unitDir (recentre a p) = unitDir p := by
  rw [unitDir, recentre_space, dir_smul (blRadius_pos a hp), unitDir, dir_dir]

lemma recentre_gt (a : ℝ) (hp : p ∈ extDom) : rplus a < srad (recentre a p) := by
  rw [srad_recentre a hp]; exact blRadius_gt a hp

lemma recentre_pos (a : ℝ) (hp : p ∈ extDom) : 0 < srad (recentre a p) :=
  (rplus_pos _).trans (recentre_gt a hp)

lemma recentre_zero : recentre 0 = id := by
  funext p
  simp [recentre]

lemma cd_recentre (a : ℝ) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (recentre a) p :=
  contDiffAt_id.add (((cut_cd.contDiffAt.comp p (contDiffAt_srad (srad_pos hp))).mul
    contDiffAt_const).smul (contDiffAt_dr (srad_pos hp)))

lemma cd_recentre_joint (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (Function.uncurry recentre) (a, p) := by
  have r := (contDiffAt_srad (k := ∞) (srad_pos hp)).comp (f := Prod.snd) (a,p) contDiffAt_snd
  have a₁ := (cd_plus ha).comp (f := Prod.fst) (a,p) contDiffAt_fst
  have d := (contDiffAt_dr (k := ∞) (srad_pos hp)).comp (f := Prod.snd) (a,p) contDiffAt_snd
  exact contDiffAt_snd.add (((cut_cd.contDiffAt.comp (a,p) r).mul
    ((a₁.of_le le_top).sub contDiffAt_const)).smul d)

lemma cd_recentre_jac (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => jacmat (recentre x.1) x.2) (a,p) := by
  have h := (cd_recentre_joint ha hp).comp (f := fun x => (x.1.1, x.2)) ((a,p),p)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hf := ContDiffAt.fderiv (x₀ := (a,p)) (m := ∞)
    (f := fun x => recentre x.1) (g := Prod.snd) h contDiffAt_snd le_rfl
  exact contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (hf.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

structure Recentred (a : ℝ) (p v w : V 4) : Prop where
  time : w 0 = v 0
  radial : dr (recentre a p) ⬝ᵥ w = deriv (blRadius a) (srad p) * (dr p ⬝ᵥ v)
  sphere : dn (recentre a p) w = dn p v

private lemma recentred_path (a : ℝ) {p : ℝ → V 4} {v : V 4} (hp : p 0 ∈ extDom)
    (d : HasDerivAt p v 0) :
    Recentred a (p 0) v (fderiv ℝ (recentre a) (p 0) v) := by
  have d' := ((cd_recentre a hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d
  have hr := recentre_pos a hp
  have e := d.continuousAt.eventually (isOpen_extDom.eventually_mem hp)
  constructor
  · exact (hasDerivAt_pi.mp d' 0).unique ((hasDerivAt_pi.mp d 0).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => recentre_time ..))
  · exact (curve_srad d' hr).unique
      ((((cd_blRadius a).differentiable (by simp) _).hasDerivAt.comp 0
        (curve_srad d (srad_pos hp))).congr_of_eventuallyEq
          (e.mono fun _ => srad_recentre a))
  · exact (curve_dn d' hr).unique
      ((curve_dn d (srad_pos hp)).congr_of_eventuallyEq (e.mono fun _ => unitDir_recentre a))

lemma recentred (a : ℝ) (hp : p ∈ extDom) (v : V 4) :
    Recentred a p v (jacmat (recentre a) p *ᵥ v) := by
  rw [jacmat_mulVec]
  let q (t : ℝ) := p + t • v
  have e : q 0 = p := by simp [q]
  rw [← e]
  exact recentred_path a (by rwa [e]) (by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)

lemma recentre_ne (a : ℝ) (hp : p ∈ extDom) : (jacmat (recentre a) p).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, e⟩
  have h := recentred a hp v
  rw [e] at h
  refine hv (tangent_zero (srad_pos hp) h.time.symm ?_ ?_)
  · have r := h.radial.symm
    rw [dotProduct_zero] at r
    exact (mul_eq_zero.mp r).resolve_left (deriv_blRadius_pos a _).ne'
  · rw [← h.sphere, dn, map_zero]

lemma recentre_shiftT (a t : ℝ) (p : V 4) :
    recentre a (shiftT t p) = shiftT t (recentre a p) := by
  nth_rw 1 [← tx_sp (recentre a (shiftT t p))]
  rw [recentre_time, recentre_space, srad_shiftT]
  simp [shiftT, recentre_time, recentre_space, unitDir]

private lemma recentre_eq (a : ℝ) (p : V 4) :
    recentre a p = tx (p 0) ((blRadius a (srad p) * (srad p)⁻¹) • sp p) := by
  rw [← tx_sp (recentre a p), recentre_time, recentre_space, mul_smul]; rfl

lemma recentre_rot (a z : ℝ) (p : V 4) :
    recentre a (rot z p) = rot z (recentre a p) := by
  rw [recentre_eq, recentre_eq, srad_rot]
  generalize (blRadius a (srad p) * (srad p)⁻¹) = c
  funext i
  fin_cases i
  · rfl
  · change c * (Real.cos z * p 1 - Real.sin z * p 2) =
      Real.cos z * (c * p 1) - Real.sin z * (c * p 2)
    rarith
  · change c * (Real.sin z * p 1 + Real.cos z * p 2) =
      Real.sin z * (c * p 1) + Real.cos z * (c * p 2)
    rarith
  · rfl

lemma recentre_rev (a : ℝ) (p : V 4) :
    recentre a (rev p) = rev (recentre a p) := by
  rw [recentre_eq, recentre_eq, srad_rev]
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact mul_neg _ (p 2)
  · exact mul_neg _ (p 3)

/-! ## Exterior model -/

lemma base_zero : base 0 = bl 0 := by rw [base, recentre_zero, Coord.pullback_id]

lemma base_far {p : V 4} (a : ℝ) (hp : 2.25 < srad p) :
    base a =ᶠ[𝓝 p] bl a := by
  have h : recentre a =ᶠ[𝓝 p] id := by
    filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    rw [recentre, cut_zero hq.le, zero_mul, zero_smul, add_zero]; rfl
  rw [base]
  simpa only [Coord.pullback_id] using Coord.pullback_congr h (bl a)

lemma model_out (ha : |a| < 1) :
    out .m a (model a).1 = base a :=
  out_center _ _ ha

lemma model_fst_zero : (model 0).1 = bl 0 := by
  change center .m 0 (base 0) = _
  rw [center_schw, base_zero]

private lemma base_invariant (a : ℝ) {φ : V 4 → V 4} (hφ : ContDiff ℝ 1 φ)
    (hc : ∀ q, recentre a (φ q) = φ (recentre a q))
    (hp : p ∈ extDom) (hp' : φ p ∈ extDom)
    (h : ∀ q, Rank.m.pull (jacmat φ q) (bl a (φ q)) = bl a q) :
    Rank.m.pull (jacmat φ p) (base a (φ p)) = base a p := by
  have e : recentre a ∘ φ = φ ∘ recentre a := funext hc
  have s : Coord.pullback φ (bl a) = bl a := funext h
  have d := hφ.differentiable one_ne_zero
  change Coord.pullback φ (base a) p = _
  rw [base, ← Coord.pullback_comp ((cd_recentre a hp').differentiableAt (by simp)) (d p),
    e, Coord.pullback_comp (d _) ((cd_recentre a hp).differentiableAt (by simp)), s]

section
variable [BLTheory]

lemma cd_base_joint (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (Function.uncurry base) (a, p) :=
  Rank.m.contDiffAt_pull (cd_recentre_jac ha hp)
    (((contDiffAt_bl ha (recentre_gt a hp)).of_le le_top).comp
      (f := fun x => (x.1, recentre x.1 x.2)) (a,p)
      (contDiffAt_fst.prodMk (cd_recentre_joint ha hp)))

lemma cd_model_joint (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => (model x.1).1 x.2) (a, p) :=
  Rank.m.contDiffAt_pull (cd_frame ha hp) (cd_base_joint ha hp)

lemma metric_base (ha : |a| < 1) (hp : p ∈ extDom) :
    Coord.IsMetricAt ∞ (base a) p :=
  ((metric_bl ha (recentre_gt a hp)).of_le le_top).pullback
    (cd_recentre a hp) (recentre_ne a hp)

lemma ricci_base [CurvatureAPI] (ha : |a| < 1) (hp : p ∈ extDom) :
    Coord.ricci (base a) p = 0 := by
  rw [base, ((metric_bl ha (recentre_gt a hp)).of_le le_top).ricci_pullback
    ((cd_recentre a hp).of_le (by decide)) (recentre_ne a hp),
    Coord.pullback, ricci_bl ha (recentre_gt a hp)]
  exact Rank.m.pull_zero _

lemma both_bl (a : ℝ) (p : V 4) : Rank.m.Both (bl a) p :=
  Rank.both_m.mpr ⟨toric_bl a p, rev_bl a p⟩

lemma both_base (a : ℝ) (hp : p ∈ extDom) : Rank.m.Both (base a) p where
  time t := by
    refine Eq.trans ?_ (base_invariant a (contDiff_shiftT t) (recentre_shiftT a t) hp
      (shiftT_mem_extDom hp t) fun q => ?_)
    · rw [jacmat_shiftT, Rank.pull_one]
    · rw [jacmat_shiftT, Rank.pull_one]
      exact (both_bl a q).time t
  axial z := by
    rw [← jacmat_rot z p]
    exact base_invariant a (contDiff_rot_const z) (recentre_rot a z) hp
      (rot_mem_extDom hp z) fun q => by rw [jacmat_rot]; exact (both_bl a q).axial z
  reverse := by
    rw [← jacmat_rev p]
    exact base_invariant a contDiff_rev (recentre_rev a) hp
      (rev_mem_extDom hp) fun q => by rw [jacmat_rev]; exact (both_bl a q).reverse

lemma model_both (ha : |a| < 1) (hp : p ∈ extDom) : Rank.m.Both (model a).1 p :=
  (both_center .m ha).mpr (both_base a hp)

lemma model_metric (ha : |a| < 1) (hp : p ∈ extDom) :
    Coord.IsMetricAt ∞ (model a).1 p :=
  let h := metric_base ha hp
  ⟨cd_center .m (n := ⊤) ha hp h.contDiffAt,
    h.eventually_isSymm.mono fun _ hx => Rank.Symm.pull (k := .m) hx _,
    Usable.pull (k := .m) (m := true) h.det_ne (frame_ne ha p)⟩

end

/-! ## Positive signature and static block -/

def Positive (A : CM₄) : Prop :=
  ∃ T : M₄, T.PosDef ∧ Rank.m.cast T = A

lemma cast_m_inv {T : M₄} (h : T.det ≠ 0) :
    Rank.m.cast T⁻¹ = (Rank.m.cast T)⁻¹ := by
  change Complex.ofRealHom.mapMatrix T⁻¹ = (Complex.ofRealHom.mapMatrix T)⁻¹
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), map_one]

namespace Positive

variable {A : CM₄}

lemma posDef (h : Positive A) : (Rank.m.re A).PosDef := by
  obtain ⟨T,h,rfl⟩ := h
  rw [Rank.re_cast]; exact h

lemma cast_re (h : Positive A) : Rank.m.cast (Rank.m.re A) = A := by
  obtain ⟨T,-,rfl⟩ := h
  rw [Rank.re_cast]

lemma inv (h : Positive A) : Positive A⁻¹ := by
  obtain ⟨T,h,rfl⟩ := h
  exact ⟨_, h.inv, cast_m_inv ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero⟩

end Positive

/-- The real positive definite Euclidean Schwarzschild metric in exterior coordinates. -/
def riem (p : V 4) : M₄ :=
  Matrix.diagonal (fun i => if i = 0 then 1 - 2 / srad p else 1) +
    (2 / (srad p - 2)) • square (dr p)

lemma riem_pos (hp : p ∈ extDom) : (riem p).PosDef := by
  have h : (square (dr p)).PosSemidef := by
    simpa only [square, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (dr p)
  refine (Matrix.PosDef.diagonal fun i => ?_).add_posSemidef
    (h.smul (div_nonneg (by norm_num) (sub_pos.mpr hp).le))
  split
  · rw [sub_pos, div_lt_one (srad_pos hp)]; exact hp
  · exact one_pos

lemma riem_time (p : V 4) (i : Fin 4) :
    riem p 0 i = if 0 = i then 1 - 2 / srad p else 0 := by
  simp [riem, square, Matrix.diagonal_apply, Matrix.vecMulVec_apply, dr]

section
variable [BLTheory]

lemma riem_eq (hp : p ∈ extDom) (i j : Fin 4) :
    riem p i j = if i = 0 ∧ j = 0 then -(bl 0 p i j) else bl 0 p i j := by
  rw [bl_zero hp]
  simp only [riem, eta, square, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, dt_eq]
  by_cases hi : i = 0
  · subst i
    by_cases hj : 0 = j
    · subst j
      simp [dr]; rarith
    · simp [hj, Ne.symm hj]
  · have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [hi, hi', ite_false, false_and, Pi.single_eq_of_ne hi,
      zero_mul, mul_zero, add_zero]

lemma bl_time_off (hp : p ∈ extDom) {i : Fin 4} (hi : i ≠ 0) :
    bl 0 p 0 i = 0 := by
  simpa only [hi, hi.symm, and_false, ite_false, riem_time] using (riem_eq hp 0 i).symm

lemma riem_inv_eq (hp : p ∈ extDom) (i j : Fin 4) :
    (riem p)⁻¹ i j = if i = 0 ∧ j = 0 then -((bl 0 p)⁻¹ i j) else (bl 0 p)⁻¹ i j := by
  let f (i : Fin 4) : ℝ := if i = 0 then -1 else 1
  have e : riem p = Matrix.diagonal f * bl 0 p := by
    refine Matrix.ext fun i j => ?_
    rw [riem_eq hp, Matrix.diagonal_mul]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · simp [f, hj]
      · simp [bl_time_off hp hj]
    · simp [f, hi]
  have d : (Matrix.diagonal f)⁻¹ = Matrix.diagonal f := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => f i * f i) = (fun _ => 1) := funext fun i => by by_cases h : i = 0 <;> simp [f,h]
    rw [this, Matrix.diagonal_one]
  have col (i j) : (riem p)⁻¹ i j = (bl 0 p)⁻¹ i j * f j := by
    rw [e, Matrix.mul_inv_rev, d, Matrix.mul_diagonal]
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · simp [hi, col, f]
    · have s := Matrix.isHermitian_iff_isSymm.mp (riem_pos hp).1
      rw [s.inv.apply, col, (symm_bl 0 p).inv.apply]
      simp [f, hi]
  · simp [col, f, hj]

lemma phase_schwarz (hp : p ∈ extDom) :
    phase .m Complex.I (bl 0) p = Rank.m.cast (riem p) := by
  let t (i : Fin 4) := if i = 0 then Complex.I else (1 : ℂ)
  have e : scaleD Complex.I = Matrix.diagonal t := by
    rw [scaleD]; congr 1; funext i; fin_cases i <;> rfl
  rw [phase, e, Rank.pull_m, Matrix.diagonal_transpose]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change t i * (bl 0 p i j : ℂ) * t j = (riem p i j : ℂ)
  rw [riem_eq hp]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp [t, mul_right_comm _ _ Complex.I]
    · simp [hj, bl_time_off hp hj]
  by_cases hj : j = 0
  · subst j; rw [(symm_bl 0 p).apply, bl_time_off hp hi]; simp
  simp [t, hi, hj]

end

/-! ## Wick model -/

/-- Real Euclidean metric in the tube at spin zero. -/
def boltSchw (y : V 4) : M₄ := Rank.m.re ((model 0).2 y)

end Chart

open Chart

class ChartTheory : Prop where
  model_linked {a : ℝ} : |a| < 1 → Linked (model a)
  wick_symm {a : ℝ} {y : V 4} : |a| < 1 → y ∈ wickDom → ((model a).2 y).IsSymm
  wick_nonzero {a : ℝ} {y : V 4} : |a| < 1 → y ∈ wickDom → ((model a).2 y).det ≠ 0
  wick_analytic {a : ℝ} {y : V 4} : |a| < 1 → y ∈ wickDom →
    ContDiffAt ℝ ω (fun x : ℝ × V 4 => (model x.1).2 x.2) (a,y)
  wick_pos {y : V 4} : y ∈ wickDom → Positive ((model 0).2 y)
  boltSchw_quad {y : V 4} (hy : y ∈ wickDom) (v : V 4) :
    let r := 2 + rho y
    bil (boltSchw y) v v =
      4*r * (v 0 ^ 2 + (dr y ⬝ᵥ v) ^ 2) -
        4 * (r+2) / r * (angularForm y ⬝ᵥ v) ^ 2 +
        r ^ 2 * (dn y v ⬝ᵥ dn y v)

namespace Chart

export ChartTheory (model_linked wick_symm wick_nonzero wick_analytic wick_pos boltSchw_quad)

variable [ChartTheory] {a : ℝ} {y : V 4}

lemma boltSchw_pos (hy : y ∈ wickDom) : (boltSchw y).PosDef :=
  (wick_pos hy).posDef

lemma boltSchw_cast (hy : y ∈ wickDom) : Rank.m.cast (boltSchw y) = (model 0).2 y :=
  (wick_pos hy).cast_re

lemma wick_cd (ha : |a| < 1) (hy : y ∈ wickDom) :
    ContDiffAt ℝ ω (model a).2 y :=
  (wick_analytic ha hy).comp (f := fun t => (a,t)) y (contDiffAt_const.prodMk contDiffAt_id)

lemma boltSchw_cd (hy : y ∈ wickDom) : ContDiffAt ℝ ω boltSchw y :=
  Rank.m.re.contDiff.contDiffAt.comp y (wick_cd (by norm_num) hy)

variable [Kerr.BLTheory]

lemma model_valid (ha : |a| < 1) : Valid (model a) where
  both _ := model_both ha
  symm _ hp := (model_metric ha hp).isSymm
  wick_symm _ := ChartTheory.wick_symm ha
  linked := model_linked ha

lemma model_regular (ha : |a| < 1) : Regular ∞ (model a) where
  cd _ hp := (model_metric ha hp).contDiffAt
  wick_cd _ hy := (wick_cd ha hy).of_le le_top

lemma model_usable (ha : |a| < 1) : PairUsable true (model a) :=
  ⟨fun _ hp => (model_metric ha hp).det_ne, fun _ => wick_nonzero ha⟩

lemma model_input (ha : |a| < 1) : Input true (model a) extDom :=
  (model_valid ha).input ((model_regular ha).of_le (by decide)) (model_usable ha)

end Chart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
