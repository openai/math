module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver.RadialSolver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver.RadialDrivers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The singular radial solver at a horizon

After normalization in Drivers the singular transport speed has
small differential, vanishes at the horizon, and the coupling has
small cost there. For the crossing step we work on whole (slightly
enlarged) slabs, truncating coefficients near the crossing.

On the singular block, use Duhamel on short forward segments of
flow. Backwards evolution decays even through the stationary point;
it contracts in Picard cost since the flow stretch to the n-th power
is kept small. We verify that a fixed point at one flow time solves
the equation by applying the decaying factor to a defect.

This finishes the provider for C6's radial solver interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver

set_option autoImplicit false

noncomputable section

open Filter Set Picard MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ContDiff FastInstances FastInstances.Normed

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : Slab} {H : System U V} {n : ℕ} {δ d : ℝ} {x : Dom}

/-! ## Cut speed -/

def rate (n : ℕ) : ℝ≥0 := ⟨1/(10*(n+1 : ℝ)), by positivity⟩

def cap (S : Slab) (δ : ℝ) (w : ℝ × ℝ) :=
  cut S.p δ w.1 * cut S.h δ w.2

def speed (S : Slab) (H : System U V) (δ : ℝ) (w : ℝ × ℝ) :=
  cap S δ w * H.q w

lemma cap_smooth : ContDiff ℝ n (cap S δ) :=
  (cut_smooth.comp contDiff_fst).mul (cut_smooth.comp contDiff_snd)

lemma cap_bound (w : ℝ × ℝ) : ‖cap S δ w‖ ≤ 1 := by
  rw [cap, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound ..)).trans (cut_bound ..)

lemma cap_der (w : ℝ × ℝ) (hδ : 0 < δ) : ‖fderiv ℝ (cap S δ) w‖ ≤ 16/δ := by
  have aux (x) (p : ℝ × ℝ →L[ℝ] ℝ) (hp : ∀ v, ‖p v‖ ≤ ‖v‖) :
      DifferentiableAt ℝ (fun z => cut x δ (p z)) w ∧
      ‖fderiv ℝ (fun z => cut x δ (p z)) w‖ ≤ 8/δ := by
    have h := (cut_smooth (y := x) (δ := δ) (n := 1)).differentiable (by simp) (p w)
    refine ⟨h.comp w p.differentiableAt, ?_⟩
    rw [fderiv_fun_comp _ h p.differentiableAt, p.fderiv]
    refine (opNorm_comp_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (p.opNorm_le_bound zero_le_one fun v => (hp v).trans (one_mul _).ge)).trans ?_)
    rw [← norm_deriv_eq_norm_fderiv]
    exact cut_der_le _ hδ

  obtain ⟨hf, hf'⟩ := aux S.p (fst ℝ ℝ ℝ) norm_fst_le
  obtain ⟨hg, hg'⟩ := aux S.h (snd ℝ ℝ ℝ) norm_snd_le
  unfold cap
  erw [fderiv_fun_mul hf hg]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul (cut_bound ..) hg' (norm_nonneg _) zero_le_one)
    (mul_le_mul (cut_bound ..) hf' (norm_nonneg _) zero_le_one)).trans (by ring_nf; exact le_rfl)

lemma Normal.middle (h : Normal n S H) : S.h ∈ Ioo S.a S.b :=
  (uIoo_of_lt h.ab) ▸ S.hor

lemma Normal.midseg (h : Normal n S H) : S.h ∈ S.seg := by
  rw [Slab.seg, uIcc_of_le h.ab.le]
  exact Ioo_subset_Icc_self h.middle

structure Safe (n : ℕ) (S : Slab) (H : System U V) (δ : ℝ) : Prop
    extends Normal n S H where
  radius : 0 < δ
  left : δ < S.h - S.a
  right : δ < S.b - S.h
  smooth : ContDiff ℝ n (speed S H δ)
  lip : LipschitzWith (rate n) (speed S H δ)

lemma speed_zero {w} (hδ : 0 < δ) (hw : w ∉ Metric.closedBall (S.p, S.h) δ) :
    speed S H δ w = 0 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_le, lt_max_iff] at hw
  rw [speed, cap]
  rcases hw with h|h
  · rw [cut_zero hδ h.le, zero_mul, zero_mul]
  · rw [cut_zero hδ h.le, mul_zero, zero_mul]

lemma safe (h : Normal n S H) : ∀ᶠ δ in 𝓝[>] 0, Safe n S H δ := by
  have hn := necast h.pos
  have hq := h.q _ h.midseg
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((hq.eventually (by simp)).and
    ((hq.continuousAt_fderiv hn).norm.eventually (ge_mem_nhds h.slow)))
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT (sub_pos.mpr h.middle.1),
    Ioo_mem_nhdsGT (sub_pos.mpr h.middle.2)] with δ hd hl hu
  suffices hs : ∀ w, ContDiffAt ℝ n (speed S H δ) w ∧ ‖fderiv ℝ (speed S H δ) w‖ ≤ rate n from
    ⟨h, hd.1, hl.2, hu.2, contDiff_iff_contDiffAt.mpr fun w => (hs w).1,
      lipschitzWith_of_nnnorm_fderiv_le (fun w => (hs w).1.differentiableAt hn) fun w =>
        (hs w).2⟩
  intro w
  by_cases hw : w ∈ Metric.closedBall (S.p, S.h) δ
  case neg =>
    have he : speed S H δ =ᶠ[𝓝 w] fun _ => 0 :=
      (Metric.isClosed_closedBall.isOpen_compl.eventually_mem hw).mono fun _ => speed_zero hd.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    exact (rate n).coe_nonneg
  have hb' : ∀ z ∈ Metric.closedBall (S.p, S.h) δ,
      ContDiffAt ℝ n H.q z ∧ ‖fderiv ℝ H.q z‖ ≤ slowRate n :=
    fun _ hz => hb (Metric.closedBall_subset_ball hd.2 hz)
  have h0 : 0 ≤ slowRate n := by unfold slowRate; positivity
  have hwq : ‖H.q w‖ ≤ slowRate n * δ := by
    have hq := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hb' z hz).1.differentiableAt hn)
      (fun z hz => (hb' z hz).2) (Metric.mem_closedBall_self hd.1.le) hw
    rw [(h.root _ h.midseg).mpr rfl, sub_zero, ← dist_eq_norm] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hw h0)
  obtain ⟨hs, hb⟩ := hb' w hw
  refine ⟨cap_smooth.contDiffAt.mul hs, ?_⟩
  unfold speed
  rw [fderiv_fun_mul ((cap_smooth.differentiable hn) w) (hs.differentiableAt hn)]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul (cap_bound w) hb (norm_nonneg _) zero_le_one)
    (mul_le_mul hwq (cap_der _ hd.1) (norm_nonneg _) (mul_nonneg h0 hd.1.le))).trans ?_
  change _ ≤ 1/(10*(n+1:ℝ))
  have := hd.1
  unfold slowRate
  field_simp
  norm_num

/-! ## Forward flow -/

namespace Safe

variable (h : Safe n S H δ)

def v (_ : Safe n S H δ) (x : Dom) := speed S H δ (x.1, x.2.1) • dr

def field (y : ℝ × Dom) := h.v y.2

def flow := (ode univ h.field).flow 0

lemma v_reg : ContDiff ℝ n h.v :=
  (h.smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).smul contDiff_const

lemma v_lip : LipschitzWith (rate n) h.v := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [v, v, dist_eq_norm, ← sub_smul, norm_smul, show ‖dr‖ = 1 by simp [dr, Prod.norm_def],
    mul_one, ← dist_eq_norm]
  refine (h.lip.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ?_ (rate n).coe_nonneg)
  rw [Prod.dist_eq, Prod.dist_eq (x := x), Prod.dist_eq]
  exact max_le_max le_rfl (le_max_left ..)

lemma field_reg : ContDiff ℝ n h.field := h.v_reg.comp contDiff_snd

lemma good : (ode univ h.field).Good :=
  ode_good_of_contDiff isOpen_univ (h.field_reg.of_le (by exact_mod_cast h.pos))

lemma lives (x t) : (ode univ h.field).Lives 0 x t := by
  obtain ⟨γ, hγ, h0⟩ := ode_solvable isPreconnected_univ h.field_reg.continuous.continuousOn
    continuousOn_const (fun _ _ => h.v_lip) (mem_univ 0) x
  rw [univ_prod_univ] at hγ
  exact ⟨γ, ode_mono hγ (subset_univ _), h0⟩

lemma zero (x) : h.flow x 0 = x := Evolution.flow_self ..

lemma dot (x t) : HasDerivAt (h.flow x) (h.v (h.flow x t)) t :=
  h.good.hasDerivAt (h.lives x t)

lemma sol (x) : (ode univ h.field).Sol (h.flow x) univ :=
  fun t _ => ⟨trivial, (h.dot x t).hasDerivWithinAt⟩

lemma add (x s t) : h.flow x (s+t) = h.flow (h.flow x s) t :=
  h.good.unique (γ := fun u => h.flow x (s+u)) isPreconnected_univ
    (fun u _ => ⟨trivial, ((h.dot x (s+u)).comp_const_add s u).hasDerivWithinAt⟩)
    (h.sol _) (mem_univ 0) (by rw [h.zero, add_zero]) (mem_univ t)

lemma reg : ContDiff ℝ n (fun y : Dom × ℝ => h.flow y.1 y.2) :=
  contDiff_iff_contDiffAt.mpr fun y => (h.good.contDiffAt_flowMap (h.lives y.1 y.2)
    (by exact_mod_cast h.pos) (by simp) (fun _ _ => h.field_reg.contDiffAt)).comp
      (f := fun y => (0, y)) y (contDiffAt_const.prodMk contDiffAt_id)

end Safe

def stretch (n : ℕ) := Real.exp (rate n * (2:ℝ))

lemma one_stretch : 1 ≤ stretch n := Real.one_le_exp (by positivity)

lemma Safe.flow_der (h : Safe n S H δ) (x) {t} (ht : t ∈ Icc 0 2) :
    ‖fderiv ℝ (fun y => h.flow y t) x‖ ≤ stretch n := by
  refine norm_fderiv_le_of_lipschitz (C := ⟨_, zero_le_one.trans one_stretch⟩) ℝ
    (LipschitzWith.of_dist_le_mul fun y z => ?_)

  refine (dist_le_of_ode (s := 0) (h.sol y) (h.sol z) (subset_univ _)
    (fun _ _ => h.v_lip.dist_le_mul ..)).trans ?_
  rw [h.zero, h.zero, sub_zero, abs_of_nonneg ht.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (rate n).coe_nonneg)) dist_nonneg

lemma stretch_pow : stretch n ^ n ≤ 3/2 := by
  rw [stretch, ← Real.exp_nat_mul]
  have h : (n:ℝ) * (rate n * (2:ℝ)) ≤ 1/5 := by
    change _ * ((1/(10*(n+1:ℝ))) * _) ≤ _
    field_simp
    linarith
  refine (Real.exp_le_exp.mpr h).trans ?_
  have h' := Real.add_one_le_exp (-(1/5))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h'
  linarith

/-! ### Preservation of estimate zones -/

lemma const_eq {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

namespace Safe

variable (h : Safe n S H δ)

lemma par (x t) : (h.flow x t).1 = x.1 := by
  refine (const_eq (f := fun t => (h.flow x t).1) (fun s => ?_) t).trans (by rw [h.zero])
  simpa only [v, Prod.smul_fst, dr, smul_zero] using fst_der (h.dot x s)

lemma label (x t) : (h.flow x t).2.2 = x.2.2 := by
  refine (const_eq (f := fun t => (h.flow x t).2.2) (fun s => ?_) t).trans (by rw [h.zero])
  simpa only [v, Prod.smul_snd, dr, smul_zero] using snd_der (snd_der (h.dot x s))

def posn (x : Dom) (t : ℝ) : ℝ := (h.flow x t).2.1

lemma posn_der (x t) : HasDerivAt (h.posn x) (speed S H δ (x.1, h.posn x t)) t := by
  have hd := fst_der (snd_der (h.dot x t))
  rw [v, Prod.smul_snd, Prod.smul_fst, h.par, dr, smul_eq_mul, mul_one] at hd
  exact hd

lemma stationary {s} (hs : speed S H δ (x.1, h.posn x s) = 0) (t) :
    h.posn x t = h.posn x s := by
  unfold posn
  have hv : h.v (h.flow x s) = 0 := by
    unfold posn at hs
    rw [v, h.par, hs, zero_smul]
  have hf : h.flow x t = h.flow x s :=
    h.good.unique (δ := fun _ => h.flow x s) isPreconnected_univ (h.sol x)
      (fun u _ => ⟨trivial, by rw [field, hv]; exact (hasDerivAt_const ..).hasDerivWithinAt⟩)
      (mem_univ s) rfl (mem_univ t)
  rw [hf]

lemma barrier {l u t} (hl : speed S H δ (x.1, l) = 0)
    (hu : speed S H δ (x.1, u) ≤ 0) (hx : x.2.1 ∈ Icc l u) (ht : 0 ≤ t) :
    h.posn x t ∈ Icc l u := by
  have hc : Continuous (h.posn x) :=
    continuous_iff_continuousAt.mpr fun s => (h.posn_der x s).continuousAt
  have h0 : 0 ∈ h.posn x ⁻¹' Icc l u := by rwa [mem_preimage, posn, h.zero]
  refine ((isClosed_Icc.preimage hc).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    h0 ?_ (right_mem_Icc.mpr ht)
  rintro s ⟨(hs : h.posn x s ∈ Icc l u), -⟩
  by_cases he : speed S H δ (x.1, h.posn x s) = 0
  · exact Eventually.of_forall fun z => by rwa [h.stationary he z]
  have hl' : l < h.posn x s := hs.1.lt_of_ne (fun e => he (e ▸ hl))
  rcases hs.2.lt_or_eq with hu'|hu'
  · exact hc.continuousWithinAt (Icc_mem_nhds hl' hu')
  · subst u
    filter_upwards [hc.continuousWithinAt.eventually (le_mem_nhds hl'),
      ((h.posn_der x s).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
        (ge_mem_nhds (hu.lt_of_ne he)), self_mem_nhdsWithin]
      with z hz (hz' : slope _ _ _ ≤ 0) hz0
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hz0), zero_mul, sub_nonpos] at hz'
    exact ⟨hz, hz'⟩

lemma zone {K} (hK : S.Zone H.guard d K) (hx : x ∈ K) {t} (ht : 0 ≤ t) :
    h.flow x t ∈ K := by
  obtain ⟨P, e, he, u, -, rfl, -, hu⟩ := hK
  have off (z) (hz : δ ≤ |z-S.h|) : speed S H δ (x.1, z) = 0 := by
    rw [speed, cap, cut_zero h.radius hz, mul_zero, zero_mul]
  refine ⟨by rw [h.par]; exact hx.1, h.barrier (off _ ?_) ?_ hx.2.1 ht,
    by rw [h.label]; exact hx.2.2⟩
  · exact le_trans (by linarith only [he.1, h.left]) (neg_le_abs _)
  · rcases hu with hu|⟨-, hu⟩
    · exact (off u (le_trans (by linarith only [hu, h.right]) (le_abs_self _))).le
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (cut_nonneg ..) (cut_nonneg ..)) (hu _ hx.1)

lemma pull : Pull (S.box H.guard d) n 0 2 (stretch n) (fun p => h.flow p.1 p.2) :=
  ⟨fun _ _ _ _ => h.reg.contDiffAt, fun _ hK _ hx _ ht => h.zone hK hx ht.1,
    fun x _ _ ht => h.flow_der x ht⟩

end Safe

/-! ## Backward factor -/

def back (H : System U V) (t : ℝ) : V →L[ℝ] V :=
  Real.exp (-t) • (Real.cos (H.freq*t) • ContinuousLinearMap.id ℝ V -
    Real.sin (H.freq*t) • H.J)

lemma back_apply (t) (v) :
    back H t v = Real.exp (-t) •
      (Real.cos (H.freq*t) • v - Real.sin (H.freq*t) • H.J v) := rfl

lemma back_reg : ContDiff ℝ n (back H) :=
  contDiff_id.neg.exp.smul
    (((contDiff_const.mul contDiff_id).cos.smul contDiff_const).sub
     ((contDiff_const.mul contDiff_id).sin.smul contDiff_const))

lemma back_zero (v) : back H 0 v = v := by simp [back_apply]

lemma back_add (h : Normal n S H) (s t v) :
    back H (s+t) v = back H s (back H t v) := by
  rw [back_apply, back_apply, back_apply, mul_add, Real.cos_add, Real.sin_add,
    neg_add, Real.exp_add, map_smul, map_sub, map_smul, map_smul, h.J_sq]
  module

lemma back_bound (h : Normal n S H) (t v) :
    ‖back H t v‖ ≤ (Real.exp (-t) * 2) * ‖v‖ := by
  rw [back_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, two_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (Real.exp_pos _).le
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    ((mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (h.J_bound v))

lemma exp_bound : Real.exp (-2) * 2 ≤ 2/5 := by
  have h : (1/2+1)^4 ≤ Real.exp ((4:ℕ)*(1/2:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
  norm_num at h
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma back_two (h : Normal n S H) (v) :
    ‖back H 2 v‖ ≤ 2/5 * ‖v‖ :=
  (back_bound h ..).trans (mul_le_mul_of_nonneg_right exp_bound (norm_nonneg _))

lemma back_dot (H : System U V) : HasDerivAt (back H) (-H.drag) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul H.freq
  refine ((hasDerivAt_id' (0:ℝ)).neg.exp.smul
    ((hd.cos.smul_const (ContinuousLinearMap.id ℝ V)).sub (hd.sin.smul_const H.J))).congr_deriv ?_
  simp [System.drag]

/-! ## Duhamel identity and verification -/

lemma trailing_der [CompleteSpace V] {g : ℝ → V}
    (hg : ∀ s ∈ Icc 0 2, ∀ᶠ t in 𝓝 s, ContinuousAt g t) :
    HasDerivAt (fun t => ∫ u in t..t+2, g u) (g 2 - g 0) 0 := by
  have hm : ∀ s ∈ Icc 0 2, StronglyMeasurableAtFilter g (𝓝 s) volume := fun _ hs =>
    ContinuousAt.stronglyMeasurableAtFilter isOpen_interior
      (fun t ht => interior_subset (s := {t | ContinuousAt g t}) ht) _
      (mem_interior_iff_mem_nhds.mpr (hg _ hs))
  have hc := fun s hs => (hg s hs).self_of_nhds
  have h0 : (0:ℝ) ∈ Icc 0 2 := by norm_num
  have h2 : (2:ℝ) ∈ Icc 0 2 := by norm_num
  have hi := intervalIntegral.integral_hasFDerivAt
    (ContinuousOn.intervalIntegrable_of_Icc h0.2 fun s hs => (hc s hs).continuousWithinAt)
    (hm _ h0) (hm _ h2) (hc _ h0) (hc _ h2)
  have hp := (hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).add_const 2)
  rw [show ((0, 2) : ℝ × ℝ) = (fun t : ℝ => (t, t+2)) 0 by simp] at hi
  refine (hi.comp_hasDerivAt 0 hp).congr_deriv ?_
  simp

namespace Safe
variable (h : Safe n S H δ)
variable {z g : Dom → U × V}

def orb (z : Dom → U × V) (x : Dom) (t : ℝ) : V := back H t (z (h.flow x t)).2

lemma orb_zero : h.orb z x 0 = (z x).2 := by rw [orb, back_zero, h.zero]

lemma orb_add (s t) :
    back H s (h.orb z (h.flow x s) t) = h.orb z x (s+t) := by
  rw [orb, orb, back_add h.toNormal, h.add]

lemma orb_cont (hg : Picard.Reg (S.box H.guard d) n g)
    (hx : x ∈ S.win d) : ∀ s ∈ Icc 0 2, ∀ᶠ t in 𝓝 s, ContinuousAt (h.orb g x) t := by
  intro s hs
  filter_upwards [(h.dot x s).continuousAt (Slab.win_nhds (h.pull.mem hx hs))] with t ht
  exact (back_reg (n := n)).continuous.continuousAt.clm_apply
    (((hg _ ht).continuousAt.comp (h.dot x t).continuousAt).snd)

def jet (z : Dom → U × V) (x : Dom) := -H.drag (z x).2 + (fderiv ℝ z x (h.v x)).2

lemma orb_der (hz : DifferentiableAt ℝ z x) : HasDerivAt (h.orb z x) (h.jet z x) 0 := by
  have hz' : DifferentiableAt ℝ z (h.flow x 0) := by rwa [h.zero]
  refine ((back_dot H).clm_apply
    (snd_der (hz'.hasFDerivAt.comp_hasDerivAt _ (h.dot x 0)))).congr_deriv ?_
  simp only [Function.comp_apply, h.zero, back_zero]
  rfl

variable [CompleteSpace V]
variable (hz : Picard.Reg (S.box H.guard d) n z) (hg : Picard.Reg (S.box H.guard d) n g)
  (he : ∀ y ∈ S.win d, (z y).2 = h.orb z y 2 - ∫ s in 0..2, h.orb g y s)

include hg he in
lemma shift (t) (ht : h.flow x t ∈ S.win d) :
    h.orb z x t = back H 2 (h.orb z (h.flow x 2) t) - ∫ s in t..t+2, h.orb g x s := by
  have hi : IntervalIntegrable (h.orb g (h.flow x t)) volume 0 2 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun s hs =>
      (h.orb_cont hg ht s hs).self_of_nhds.continuousWithinAt
  have hi' := intervalIntegral.integral_comp_add_left (a := 0) (b := 2) (h.orb g x) t
  rw [add_zero] at hi'
  rw [orb, he _ ht, map_sub, h.orb_add, h.orb_add, add_comm 2,
    ← (back H t).intervalIntegral_comp_comm hi, ← hi']
  simp only [h.orb_add]

include hz hg he

lemma defect_shift (hx : x ∈ S.win d) :
    h.jet z x - (g x).2 =
      back H 2 (h.jet z (h.flow x 2) - (g (h.flow x 2)).2) := by
  have hd (y) (hy : y ∈ S.win d) := h.orb_der ((hz y hy).differentiableAt (necast h.pos))
  have hh := (((back H 2).hasFDerivAt.comp_hasDerivAt _
    (hd _ (h.pull.mem (t := 2) hx (by norm_num)))).sub (trailing_der (h.orb_cont hg hx)))
  have eq := (hd x hx).unique (hh.congr_of_eventuallyEq (by
    have hx' : h.flow x 0 ∈ S.win d := by rwa [h.zero]
    filter_upwards [(h.dot x 0).continuousAt (Slab.win_nhds hx')] with t ht
    using h.shift hg he t ht))
  rw [eq, h.orb_zero, orb, map_sub]
  abel

lemma verify (hx : x ∈ S.win d) :
    (fderiv ℝ z x (h.v x)).2 = H.drag (z x).2 + (g x).2 := by
  let D := S.box H.guard d
  obtain ⟨K, hK, hc, hxK⟩ := D.cover hx
  let e := fun y => ‖h.jet z y - (g y).2‖
  have hcont : ContinuousOn e K := by
    intro y hy
    have hz := hz y (D.sub hK hy)
    exact (((H.drag.continuous.continuousAt.comp hz.continuousAt.snd).neg.add
      (((hz.continuousAt_fderiv (necast h.pos)).clm_apply
        h.v_reg.continuous.continuousAt).snd)).sub
          (hg y (D.sub hK hy)).continuousAt.snd).norm.continuousWithinAt

  have hx' := mem_of_mem_nhds hxK
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨x, hx'⟩ hcont
  have hs : e y ≤ 2/5 * e (h.flow y 2) := by
    unfold e
    rw [h.defect_shift hz hg he (D.sub hK hy)]
    exact back_two h.toNormal _
  have hs' : e (h.flow y 2) ≤ e y := hm (h.zone hK hy (by norm_num))
  have h0 : e x ≤ 0 := (hm hx').trans (by linarith only [hs, hs'])
  have hh := sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  rw [jet] at hh
  rw [← hh]
  abel

end Safe

/-! ## Singular drivers -/

def factor (H : System U V) (t : ℝ) : U × V →L[ℝ] U × V :=
  inr ℝ U V ∘L (back H t ∘L snd ℝ U V)

lemma factor_reg : ContDiff ℝ n (factor H) :=
  contDiff_const.clm_comp (back_reg.clm_comp contDiff_const)

lemma factor_bound (h : Normal n S H) (t) : ‖factor H t‖ ≤ Real.exp (-t) * 2 := by
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  rw [show factor H t z = (0, back H t z.2) from rfl, Prod.norm_def, norm_zero]
  exact max_le (by positivity) ((back_bound h ..).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity)))

namespace Safe

variable (h : Safe n S H δ)

def jump (z : Dom → U × V) (x) := factor H 2 (z (h.flow x 2))

def tail : Op Dom (U × V) :=
  driver 0 2 (fun y => -factor H y.2) (fun y => h.flow y.1 y.2)

def lift : Op Dom (U × V) := fun z x => regular S S.h δ z x + h.tail z x

variable [CompleteSpace U] [CompleteSpace V]

lemma jump_cost : Cost (S.box H.guard d) n (3/5) h.jump := by
  have ht : (2:ℝ) ∈ Icc 0 2 := by norm_num
  refine (cost_point one_stretch (B := 2/5) (by norm_num)
    (φ := fun y => h.flow y 2)
    (fun _ _ => (h.reg.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
    (fun _ hK _ hx => h.zone hK hx ht.1)
    (fun x _ => h.flow_der x ht)
    (fun _ _ => contDiffAt_const)
    (fun _ _ => (factor_bound h.toNormal _).trans exp_bound)).mono ?_
  linarith only [stretch_pow (n := n)]

omit [CompleteSpace U] [CompleteSpace V] in
lemma tail_cost : Cost (S.box H.guard d) n 6 h.tail := by
  refine (h.pull.cost (B := 4) (by norm_num) one_stretch (by norm_num)
    (fun _ _ _ _ => ((factor_reg (H := H)).comp contDiff_snd).neg.contDiffAt)
    (fun _ _ => ?_)).mono (by linarith only [stretch_pow (n := n)])
  have ha : (0:ℝ) ≤ 2 := by norm_num
  have hb : ∀ s ∈ Set.uIoc 0 2, ‖‖-factor H s‖‖ ≤ 2 := by
    rw [uIoc_of_le ha]
    intro s hs
    rw [norm_norm, norm_neg]
    exact (factor_bound h.toNormal _).trans (mul_le_of_le_one_left ha
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)))
  exact le_trans (le_abs_self _) ((intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by norm_num))

omit [CompleteSpace U] [CompleteSpace V] in
lemma lift_cost (hs : δ ≤ 1/4) : Cost (S.box H.guard d) n 7 h.lift :=
  ((cost_regular h.ab h.radius).add h.tail_cost).mono (by linarith only [hs])

variable {z g : Dom → U × V}

lemma tail_eq : h.tail g x = (0, -∫ s in 0..2, h.orb g x s) := by
  rw [← intervalIntegral.integral_neg]
  exact integral_v fun s => Prod.ext (neg_zero) rfl

lemma both (hd : 0 < d) (hz : Picard.Reg (S.box H.guard d) n z)
    (hg : Picard.Reg (S.box H.guard d) n g)
    (he : ∀ y ∈ S.win d, z y = h.jump z y + h.lift g y)
    (hx : x ∈ S.win d) (hc : cut S.h δ x.2.1 = 1) (hp : cut S.p δ x.1 = 1) :
    H.principal x (fderiv ℝ z x) = (0, H.drag (z x).2) + g x := by
  have hv : h.v x = H.q (x.1, x.2.1) • dr := by
    rw [v, speed, cap, hp, hc, one_mul, one_mul]
  rw [System.principal, pair_apply, ← hv]
  refine Prod.ext ?_ (h.verify hz hg ?_ hx)
  · rw [Prod.fst_add, zero_add]
    refine regular_verify h.ab hd hg hx hc ((hz x hx).differentiableAt (necast h.pos)) ?_
    intro y hy
    rw [he y hy, lift, h.tail_eq, Prod.fst_add, Prod.fst_add, add_zero]
    exact zero_add _
  · intro y hy
    rw [he y hy, lift, h.tail_eq, Prod.snd_add, Prod.snd_add, regular_snd, zero_add, sub_eq_add_neg]
    rfl

end Safe

/-! ## Localize the moment operator and assemble the step -/

def trim (S : Slab) (H : System U V) (δ : ℝ) : Moment (U × V) where
  A x := cut S.h δ x.2.1 • H.moment.A x
  B x := cut S.h δ x.2.1 • H.moment.B x
  K y := cut S.h δ y.1.2.1 • H.moment.K y

lemma trim_run (z) (hc : cut S.h δ x.2.1 = 1) :
    (trim S H δ).run S z x = H.moment.run S z x := by
  simp only [trim, Moment.run, hc, one_smul]

lemma trim_smooth (h : H.moment.Smooth S n x) : (trim S H δ).Smooth S n x := by
  have hc : ContDiff ℝ n (fun x : Dom => cut S.h δ x.2.1) :=
    cut_smooth.comp contDiff_snd.fst
  exact ⟨hc.contDiffAt.smul h.A, hc.contDiffAt.smul h.B,
    fun t ht => (hc.comp contDiff_fst).contDiffAt.smul (h.K t ht)⟩

lemma trim_bound (hd : 0 < δ)
    (hs : |x.2.1-S.h| < δ → H.moment.Small S (1/64) x) :
    (trim S H δ).Small S (1/64) x := by
  have aux (L : U × V →L[ℝ] U × V) {c : ℝ} (hc : 0 < c)
      (hL : |x.2.1-S.h| < δ → ‖L‖ < c) :
      ‖cut S.h δ x.2.1 • L‖ < c := by
    rcases lt_or_ge |x.2.1-S.h| δ with h|h
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound ..)).trans_lt (hL h)
    · rwa [cut_zero hd h, zero_smul, norm_zero]
  have hp : (0:ℝ) < 1/64 := by norm_num
  exact ⟨aux _ hp fun h => (hs h).1, aux _ hp fun h => (hs h).2.1, fun t ht =>
    aux _ (div_pos hp (sub_pos.mpr S.lr)) fun h => (hs h).2.2 t ht⟩

variable [CompleteSpace U] [CompleteSpace V]

lemma trim_cost (h : Normal n S H) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ d in 𝓝[>] 0,
      Cost (S.box H.guard d) n (3*(1/64)) ((trim S H δ).run S) := by
  have hu := Slab.around (S := S) (le_refl S.h)
    (Q := H.moment.Small S (1/64)) (by
      rintro ⟨p, t, e⟩ ⟨(rfl : p = _), ht, he⟩
      obtain rfl : t = S.h := le_antisymm ht.2 ht.1
      exact (h.small _ he).around (h.moment _ ⟨rfl, h.midseg, he⟩))
  filter_upwards [hu, self_mem_nhdsWithin] with δ hu (hδ : 0 < δ)
  filter_upwards [Slab.around_core h.ab (fun x hx => (h.moment x hx).around), Ioo_mem_nhdsGT hδ]
    with d hs hd
  refine Moment.cost (fun x hx => trim_smooth (hs x hx)) (by norm_num)
    (fun x hx => trim_bound hδ fun h => hu _ ⟨?_, ?_, ?_⟩)
  · exact Ioo_subset_Ioo (by linarith only [hd.2]) (by linarith only [hd.2]) hx.1
  · constructor <;> linarith only [abs_lt.mp h]
  · exact Ioo_subset_Ioo (by linarith only [hd.2]) (by linarith only [hd.2]) hx.2.2

theorem crossing (h : Normal n S H) : Crossing n S H := by
  obtain ⟨δ, hs, hc, hδ⟩ := ((safe h).and ((trim_cost h).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)))).exists
  obtain ⟨lo, hi, hlo, hl, hu, hnear⟩ :=
    ends h.ab (Ioo_subset_Icc_self h.middle) hs.radius
  have hg : H.q (S.p, lo) < 0 := h.pre _ ⟨hlo.1, hl.elim (fun e => e.trans_lt h.middle.1) And.right⟩
  have hq := h.q lo (by rw [Slab.seg, uIcc_of_le h.ab.le]; exact Ico_subset_Icc_self hlo)
  refine ⟨_, _, hl, hu, build_step (b := 3/5) (c := 7) (l := 3*(1/64)) hlo ?_
    (by norm_num) (by norm_num) ?_⟩
  · filter_upwards [disk (hq.continuousAt.eventually (ge_mem_nhds hg)), self_mem_nhdsWithin]
      with d hd (hd0 : 0 < d) p hp
    exact hd (p, lo+d) (par_close hp).le (by simp [abs_of_pos hd0])
  filter_upwards [hc, Ioo_mem_nhdsGT (half_pos hs.radius)] with d hcost hd
  refine ⟨_, _, _, hs.jump_cost, hs.lift_cost hδ.2.le, hcost, fun f z hf hz he x hx hxl => ?_⟩
  have hp := cut_one hs.radius ((par_close hx.1).le.trans hd.2.le)
  have hr := cut_one hs.radius (hnear _ ⟨(le_add_of_nonneg_right hd.1.le).trans hxl.1, hxl.2⟩)
  rw [H.full_eq, add_assoc, ← trim_run z hr]
  exact hs.both hd.1 hz ((hcost.tame.reg hz).add hf) he hx hr hp

public theorem makeTheory : Theory where
  solve h := solve_of_crossing (fun _ _ => crossing) h
  turn := Turn.turn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.RadialSolver.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver
