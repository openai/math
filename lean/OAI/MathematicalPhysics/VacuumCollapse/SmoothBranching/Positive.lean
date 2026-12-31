module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchPositive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Weight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Positive mass persists under Wide perturbation

Cf. Ia1 and In1; Iq2 and the ADM argument of CLK W1a.
Provides `PositiveAPI` (see `Positive`).

* Compute ADM on a radial end, also allowing remainder jets decaying
  faster (`flux_radial`, applied for Fine and for Strong at rest).
* Compare dyadic flux increments of two nearby Wide data. On the
  rescaled unit annulus the difference current has small divergence
  controlled quadratically by squared jets relative to Euclidean and
  between the data, using the vacuum constraints (`increment`).
* The annular bounds including scaling factor are summable, at exactly
  the Wide weights (`control`, `step`, `stability`).
  Thus a small Wide perturbation about the datum with radial end has
  nearby ADM four-momentum: flux difference small at one fixed sphere,
  and small total increments from there on.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Positive

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter MeasureTheory
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "π" => Real.pi

/-! ## The flux

We use internal variables adapted to `flatL`: both energy and momentum
enter with minus signs, and we leave constant factors to the final conversion.
-/

abbrev Pair := ℝ × V 3
abbrev Jet := (Fin 3 → Mat 3 3) × Mat 3 3

def jet (d : Data) (x : V 3) : Jet :=
  (fun i => pd i d.h x, d.k x)

def flipTrace : Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.trace • 1 - A
    map_add' := fun A B => by rw [Matrix.trace_add, add_smul, add_sub_add_comm]
    map_smul' := fun c A => by rw [Matrix.trace_smul, smul_eq_mul, mul_smul, ← smul_sub]; rfl
  }

/-- The current as a linear function of first derivatives of h and values of k. -/
def current : Jet →L[ℝ] (Fin 3 → Pair) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a i => (∑ j, flipTrace (a.1 j) i j, fun l => (-flipTrace a.2) l i)
    map_add' := by intros; ext <;> simp [Finset.sum_add_distrib, add_comm]
    map_smul' := by intros; ext <;> simp [Finset.mul_sum]
  }

def normal (n : V 3) (a : Jet) : Pair :=
  ∑ i, n i • current a i

def flux (d : Data) (r : ℝ) : Pair :=
  r ^ 2 • ∫ n, normal n (jet d (r • n)) ∂roundArea 3

def read (z : Pair) : V 4 :=
  tx (-z.1 / (16 * π)) ((-1 / (8 * π)) • z.2)

variable {d e : Data}

lemma cont_read : Continuous read := by
  change Continuous (fun z : Pair => txCLE 3 (-z.1 / (16 * π), (-1 / (8 * π)) • z.2))
  fun_prop

lemma jet_cd (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (jet d) :=
  (contDiff_pi.mpr fun i => hd.fst.pd i le_rfl).prodMk hd.snd

lemma current_apply (a : Jet) (i : Fin 3) :
    current a i = (∑ j, flipTrace (a.1 j) i j, fun l => (-flipTrace a.2) l i) := rfl

lemma flipTrace_apply (A : Mat 3 3) : flipTrace A = A.trace • 1 - A := rfl

lemma current_energy (d : Data) (x : V 3) (i : Fin 3) :
    (current (jet d x) i).1 = -d.admEnergy x i := by
  simp [jet, current_apply, flipTrace_apply, Matrix.trace, Matrix.one_apply,
    Data.admEnergy, Finset.sum_sub_distrib]

lemma normal_energy (d : Data) (x n : V 3) :
    (normal n (jet d x)).1 = -(d.admEnergy x ⬝ᵥ n) := by
  rw [dotProduct_comm]
  simp [normal, Prod.fst_sum, dotProduct, current_energy]

lemma normal_mom (d : Data) (x n : V 3) :
    (normal n (jet d x)).2 = -(d.admMom x *ᵥ n) := by
  funext i
  change _ = -(flipTrace (d.k x) i ⬝ᵥ n)
  rw [dotProduct_comm]
  simp [normal, current_apply, jet, Prod.snd_sum, Finset.sum_apply, dotProduct]

lemma normal_int (hd : ContDiff ℝ ∞ d) (r : ℝ) :
    Integrable (fun n => normal n (jet d (r • n))) (roundArea 3) := by
  have h := (jet_cd hd).continuous
  refine Round.integrable (Continuous.continuousOn ?_)
  unfold normal
  fun_prop

lemma read_flux (hd : ContDiff ℝ ∞ d) (r : ℝ) :
    read (flux d r) = d.admFlux r := by
  rw [read, flux, Prod.smul_fst, Prod.smul_snd, fst_integral (normal_int hd r),
    snd_integral (normal_int hd r)]
  simp_rw [normal_energy, normal_mom, integral_neg, smul_neg]
  unfold Data.admFlux
  congr 1
  · rw [smul_eq_mul]; ring
  · rw [← neg_smul, smul_smul]
    congr 1
    ring

lemma normal_sub (n : V 3) (a b : Jet) : normal n (a - b) = normal n a - normal n b := by
  simp [normal, smul_sub, Finset.sum_sub_distrib]

lemma normal_smul (n : V 3) (c : ℝ) (a : Jet) : normal n (c • a) = c • normal n a := by
  simp [normal, smul_comm _ c, Finset.smul_sum]

lemma jet_sub (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) (x : V 3) :
    jet (d - e) x = jet d x - jet e x :=
  Prod.ext (funext fun i => pd_sub (hd.fst.differentiable (by simp) x)
    (he.fst.differentiable (by simp) x)) rfl

lemma flux_sub (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) (r : ℝ) :
    flux (d - e) r = flux d r - flux e r := by
  simp_rw [flux, jet_sub hd he, normal_sub]
  rw [integral_sub (normal_int hd r) (normal_int he r), smul_sub]

lemma normal_bound (a : Jet) {n : V 3} (hn : rad n = 1) :
    ‖normal n a‖ ≤ 3 * (‖current‖ * ‖a‖) := calc
  _ ≤ ∑ _ : Fin 3, ‖current‖ * ‖a‖ := by
    apply norm_sum_le_of_le
    intro i _
    have h : ‖n i‖ ≤ 1 := (norm_le_pi_norm n i).trans ((norm_le_rad _).trans hn.le)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
      ((norm_le_pi_norm (current a) i).trans (current.le_opNorm _))
  _ = _ := by simp

/-! ## Radial reference for the charge -/

def rest (m : ℝ) : Pair := (-16 * π * m, 0)

lemma cont_rest : Continuous rest := (continuous_const.mul continuous_id').prodMk continuous_const

lemma read_rest (m : ℝ) : read (rest m) = tx m 0 := by
  simp [read, rest]

/-- Leading jet multiplied by radius squared. -/
def radial (m : ℝ) (n : V 3) : Jet := (fun i => (-2 * m * n i) • 1, 0)

lemma current_radial (m : ℝ) (n : V 3) (i : Fin 3) :
    current (radial m n) i = (-4 * m * n i, 0) := by
  have h : flipTrace 1 = (2 : ℝ) • 1 := by
    rw [flipTrace_apply]
    simp
    module
  ext
  · simp [current_apply, radial, h, Matrix.one_apply]
    ring
  · simp [current_apply, radial]

lemma normal_radial (m : ℝ) {n : V 3} (hn : rad n = 1) :
    normal n (radial m n) = (-4 * m, 0) := by
  ext
  · simp_rw [normal, current_radial, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    calc
      _ = -4 * m * (n ⬝ᵥ n) := by
        rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by rw [rad_eq_one.mp hn, mul_one]
  · simp [normal, current_radial, Prod.snd_sum]

def K : ℝ := 4 * π * 3 * ‖current‖

lemma flux_bound (hd : ContDiff ℝ ∞ d) (r m ε : ℝ)
    (h : ∀ n, rad n = 1 → ‖r ^ 2 • jet d (r • n) - radial m n‖ ≤ ε) :
    dist (flux d r) (rest m) ≤ K * ε := by
  have hrest : rest m = ∫ _n, (-4 * m, 0) ∂roundArea 3 := by
    rw [integral_const, Round.area_three_real, rest, Prod.smul_mk, smul_zero, smul_eq_mul]
    congr 1
    ring
  rw [dist_eq_norm, flux, ← integral_smul, hrest, ← integral_sub
    ((normal_int hd r).fun_smul _) (integrable_const _)]
  calc
    _ ≤ 3 * (‖current‖ * ε) * (roundArea 3).real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [Round.ae_unit] with n hn
      rw [← normal_radial m hn, ← normal_smul, ← normal_sub]
      exact (normal_bound _ hn).trans (by gcongr; exact h n hn)
    _ = _ := by rw [Round.area_three_real, K]; ring

lemma radial_deriv {r m : ℝ} {φ : ℝ → ℝ}
    (hp : HasDerivAt φ (-2 * m / r ^ 2) r) (hr : 0 < r)
    {n : V 3} (hn : rad n = 1) (i : Fin 3) :
    DifferentiableAt ℝ (fun x => φ (rad x) • (1 : Mat 3 3)) (r • n) ∧
    r ^ 2 • pd i (fun x => φ (rad x) • (1 : Mat 3 3)) (r • n) =
      (radial m n).1 i := by
  have hx : rad (r • n) = r := by rw [rad_smul, abs_of_pos hr, hn, mul_one]
  have hne : r • n ≠ 0 := rad_pos_iff.mp (hr.trans_eq hx.symm)
  have hd := HasDerivAt.comp_hasFDerivAt (r • n) (show HasDerivAt φ (-2 * m / r ^ 2)
    (rad (r • n)) by rwa [hx]) (differentiableAt_rad hne).hasFDerivAt
  change HasFDerivAt (fun x => φ (rad x)) _ _ at hd
  refine ⟨hd.differentiableAt.smul_const _, ?_⟩
  rw [pd_smul_const hd.differentiableAt, pd, hd.fderiv]
  rw [smul_apply, smul_eq_mul]
  rw [fderiv_rad hne, dir_smul hr, dir_eq hn, dotProduct_single, mul_one, smul_smul]
  simp only [radial]
  congr 1
  field_simp

/-- Rest four-momentum by comparison to a radial metric on the end. -/
lemma flux_radial (hd : ContDiff ℝ ∞ d) {m : ℝ} (φ a : ℝ → ℝ) {b C R : ℝ}
    (hp : ∀ r, 0 < r → HasDerivAt φ (-2 * a r / r ^ 2) r)
    (ha : Tendsto a atTop (𝓝 m)) (hb : 0 < b)
    (herr : ∀ x, R < rad x →
      rad x ^ (2 + b) * ‖fderiv ℝ (fun y => d.h y - φ (rad y) • 1) x‖ ≤ C ∧
      rad x ^ (2 + b) * ‖d.k x‖ ≤ C) :
    Tendsto (flux d) atTop (𝓝 (rest m)) := by
  have herr' : ∀ᶠ r in atTop, ‖flux d r - rest (a r)‖ ≤ K * (C / r ^ b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop R] with r hr hr'
    rw [← dist_eq_norm]
    refine flux_bound hd _ _ _ fun n hn => ?_
    have hx : rad (r • n) = r := by rw [rad_smul, abs_of_pos hr, hn, mul_one]
    obtain ⟨h, k⟩ := herr (r • n) (hr'.trans_eq hx.symm)
    have lower {N : ℝ} (h : rad (r • n) ^ (2 + b) * N ≤ C) :
        r ^ 2 * N ≤ C / r ^ b := by
      rwa [le_div_iff₀ (by positivity), mul_right_comm, ← Real.rpow_two,
        ← Real.rpow_add hr, ← hx]
    have hnn : 0 ≤ C / r ^ b := le_trans (by positivity) (lower k)
    apply max_le
    · refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i => ?_
      change ‖r ^ 2 • pd i d.h (r • n) - (radial (a r) n).1 i‖ ≤ _
      obtain ⟨hp, eq⟩ := radial_deriv (hp r hr) hr hn i
      have hg : DifferentiableAt ℝ d.h (r • n) := hd.fst.differentiable (by simp) _
      rw [← eq, ← smul_sub, ← pd_fun_sub hg hp,
        norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
      exact le_trans (mul_le_mul_of_nonneg_left (norm_pd_le ..) (sq_nonneg r)) (lower h)
    · change ‖r ^ 2 • d.k (r • n) - 0‖ ≤ _
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
      exact lower k
  have h : Tendsto (fun r => K * (C / r ^ b)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_atTop hb).const_div_atTop C).const_mul K
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    (squeeze_zero_norm' herr' h).add ((cont_rest.tendsto m).comp ha)

lemma hasADM (hd : ContDiff ℝ ∞ d) {y : Pair} (h : Tendsto (flux d) atTop (𝓝 y)) :
    d.HasADM (read y) :=
  ((cont_read.tendsto y).comp h).congr' (.of_forall (read_flux hd))

lemma fine (hd : d.SmoothVac) {m : ℝ} (hf : d.Fine m) :
    d.HasADM (tx m 0) := by
  obtain ⟨Ch, Rh, hh⟩ := hf 1
  obtain ⟨Ck, Rk, hk⟩ := hf 0
  rw [← read_rest]
  refine hasADM hd.cd (flux_radial hd.cd (fun r => 1 + 2 * m / r) (fun _ => m)
    (C := max Ch Ck) (R := max Rh Rk) ?_ tendsto_const_nhds
    (show 0 < 0.6 by norm_num) ?_)
  · intro r hr
    exact ((hasDerivAt_const r 1).add
      ((hasDerivAt_const r (2 * m)).div (hasDerivAt_id' r) hr.ne')).congr_deriv (by ring)
  intro x hx
  refine ⟨le_trans ?_ (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
  · have h := (hh x ((le_max_left ..).trans hx.le)).1
    rw [norm_iteratedFDeriv_one] at h
    rwa [show (2 : ℝ) + 0.6 = 1.6 + (↑(1 : ℕ) : ℝ) by norm_num]
  · have k := (hk x ((le_max_right ..).trans hx.le)).2
    rw [norm_iteratedFDeriv_zero] at k
    rwa [show (2 : ℝ) + 0.6 = 2.6 + (↑(0 : ℕ) : ℝ) by norm_num]

open WideNorm

/-- Pointwise estimate applied at order 1 on h and at order 0 on k. -/
lemma decay_bound {i j w : ℕ} (hi : i + 3 ≤ j) (hw : w + i * 2 = 5)
    {f : V 3 → Mat 3 3} (hf : ContDiff ℝ j f) (h : wtSq j w f < ⊤) :
    ∃ C, ∀ x, rad x ^ (2 + (0.5 : ℝ)) * ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  let b := embedConst * wtSq j w f
  have hb : b < ⊤ := ENNReal.mul_lt_top embed_finite h
  refine ⟨√(2 ^ 5 * b.toReal), fun x => Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow, ← Real.rpow_mul_natCast (rad_nonneg x),
    show (2 + (0.5 : ℝ)) * (↑(2 : ℕ) : ℝ) = ↑(5 : ℕ) by norm_num,
    Real.rpow_natCast]
  rw [← div_le_iff₀' (by positivity), mul_div_right_comm, ← div_pow,
    ← ENNReal.ofReal_le_iff_le_toReal hb.ne]
  have hp : 0 ≤ rad x / 2 := by have := rad_nonneg x; positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hval := weighted_eval hf hi w x
  rw [hw] at hval
  refine le_trans ?_ hval
  gcongr
  exact le_max_right _ _

lemma strong [Launch.StrongLift] [Static.API] {j : ℕ} (hj : 100 ≤ j)
    {m : ℝ} (hd : Strong j m 0 d) :
    Tendsto (flux d) atTop (𝓝 (rest m)) := by
  let f := d - Strong.model m 0
  have hf : ContDiff ℝ ∞ f := hd.cd.sub (Launch.StrongLift.contDiff_model hd.pos _)
  obtain ⟨hh, hk⟩ : wtSq j 3 f.h < ⊤ ∧ wtSq (j - 1) 5 f.k < ⊤ :=
    ENNReal.add_lt_top.mp hd.finite
  obtain ⟨Ch, hh⟩ := decay_bound (i := 1) (by omega) rfl (contDiff_infty.mp hf.fst j) hh
  obtain ⟨Ck, hk⟩ := decay_bound (i := 0) (by omega) rfl (contDiff_infty.mp hf.snd _) hk
  refine flux_radial hd.cd (fun r => (1 + m / (2 * r)) ^ 4) (fun r => m * (1 + m / (2 * r)) ^ 3)
    (b := 0.5) (C := max Ch Ck) (R := 3 * m) ?_ ?_ (by norm_num) ?_
  · intro r hr
    have h := ((hasDerivAt_const r 1).add ((hasDerivAt_const r m).div
      ((hasDerivAt_id' r).const_mul (2 : ℝ)) (by dsimp; positivity))).pow 4
    exact h.congr_deriv (by dsimp; field_simp; ring)
  · have h : Tendsto (fun r => m / (2 * r)) atTop (𝓝 0) :=
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).const_div_atTop _
    simpa using ((h.const_add 1).pow 3).const_mul m
  intro x hx
  have heq : f.h =ᶠ[𝓝 x] (fun y => d.h y - (1 + m / (2 * rad y)) ^ 4 • 1) := by
    filter_upwards [(continuous_rad.tendsto x).eventually (le_mem_nhds hx)] with y hy
    change (d y - Strong.model m 0 y).1 = _
    rw [Strong.rest hd.pos hy]
    rfl
  have k : d.k x = f.k x := by
    change _ = (d x - Strong.model m 0 x).2
    rw [Strong.rest hd.pos hx.le]
    exact (sub_zero _).symm
  rw [← heq.fderiv_eq, k, ← norm_iteratedFDeriv_one,
    ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f.k)]
  exact ⟨(hh x).trans (le_max_left ..), (hk x).trans (le_max_right ..)⟩

/-! ## Divergence of the current -/

open ADS

lemma div_current (hd : ContDiff ℝ ∞ d) (x : V 3) :
    ∑ i, pd i (fun y => current (jet d y)) x i = Patch.flatL d x := by
  let a := fun y => flipTrace (d.h y)
  let b := fun y => d.k y - (d.k y).trace • 1
  have hh : Differentiable ℝ d.h := hd.fst.differentiable (by simp)
  have hh' j : Differentiable ℝ (pd j d.h) :=
    (hd.fst.pd j (show ∞ + 1 ≤ ∞ from le_rfl)).differentiable (by simp)
  have hk : Differentiable ℝ d.k := hd.snd.differentiable (by simp)
  have hj := (jet_cd hd).differentiable (by simp) x
  have da (i j) : flipTrace ((pd i (jet d) x).1 j) = pd i (pd j a) x := by
    have h : pd j a = fun y => flipTrace (pd j d.h y) :=
      funext (fun y => pd_clm_comp flipTrace (hh y))
    rw [h, pd_clm_comp _ (hh' j x), ← pd_fst hj, ← pd_apply hj.fst j]
    rfl
  have db (i) : -flipTrace (pd i (jet d) x).2 = pd i b x := by
    rw [show b = (fun y => -flipTrace (d.k y)) from
      funext fun y => (neg_sub _ _).symm, pd_fun_neg, pd_clm_comp _ (hk x), ← pd_snd hj]
    rfl
  simp_rw [pd_clm_comp _ hj, current_apply, da, db]
  change _ = (∑ i, ∑ j, pd i (pd j a) x i j, fun l => ∑ i, pd i b x l i)
  ext
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum, Finset.sum_apply]

lemma integral_div (hd : ContDiff ℝ ∞ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in rad ⁻¹' Icc a b, Patch.flatL d x = flux d b - flux d a := by
  have h := sph.annulus_div (n := 2) (f := fun y => current (jet d y)) ha hab
    (fun _ _ => ((current.contDiff.comp (jet_cd hd)).of_le (by simp)).contDiffAt)
  simp_rw [← div_current hd, pd]
  rw [h]
  have hflux r : flux d r =
      r ^ 2 • ∫ q, normal (sph.incl q) (jet d (r • sph.incl q)) ∂sph.area 2 := by
    rw [flux, sph.mp_incl.integral_comp sph.me_incl (fun n => normal n (jet d (r • n)))]
  rw [hflux, hflux]
  rfl

lemma flux_zoom (d : Data) (c r : ℝ) :
    flux d (c * r) = c • flux (d.zoom c) r := by
  have jet_eq x : jet (d.zoom c) x = c • jet d (c • x) := by
    rw [jet, Data.h_zoom, jet]
    simp_rw [pd, fderiv_comp_smul]
    rfl
  simp_rw [flux, jet_eq, normal_smul, integral_smul, ← mul_smul, mul_pow]
  ring_nf

lemma zoom_sub (d e : Data) (c : ℝ) :
    d.zoom c - e.zoom c = (d - e).zoom c := (Reseed.Weight.zoom_sub ..).symm

/-- Increment comparison on a unit annulus. The smallness conditions are
on base field d vs Euclidean and on field e vs d, for later tail control. -/
lemma increment [Patch.API] :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {d e : Data} {a r : ℝ},
      d.SmoothVac → e.SmoothVac → 0 ≤ a → a ≤ δ →
      (∀ x, rad x ∈ Icc (3 / 4) (3 / 2) →
        jnorm 2 (d - Data.euclidean) x ≤ a ∧ jnorm 2 (e - d) x ≤ a) →
      r ∈ Icc (3 / 4) (3 / 2) →
      dist (flux (e - d) r) (flux (e - d) (3 / 4)) ≤ C * a ^ 2 := by
  obtain ⟨δ, hδ, C, hC, h⟩ := Patch.API.flat_estimate
  let D : Set (V 3) := rad ⁻¹' Icc (3 / 4) (3 / 2)
  have hD : volume D < ⊤ := sph.isCompact_annulus.measure_lt_top
  refine ⟨δ / 2, by positivity, 2 * C * volume.real D, by positivity, ?_⟩
  intro d e a r hd he ha ha' hsmall hr
  let S : Set (V 3) := rad ⁻¹' Icc (3 / 4) r
  have sub : S ⊆ D := preimage_mono (Icc_subset_Icc_right hr.2)
  rw [dist_eq_norm, ← integral_div (d := e - d) (he.cd.sub hd.cd) (by norm_num) hr.1]
  calc
    _ ≤ (C * (2 * a) * a) * volume.real S := by
      refine norm_setIntegral_le_of_norm_le_const
        ((measure_mono sub).trans_lt hD) fun x hx => ?_
      obtain ⟨hd', he'⟩ := hsmall x (sub hx)
      have he'' : jnorm 2 (e - Data.euclidean) x ≤ 2 * a := by
        have h0 : ContDiff ℝ (↑(2 : ℕ)) Data.euclidean := contDiff_const
        rw [← sub_add_sub_cancel e d Data.euclidean, two_mul]
        exact (jnorm_add ((he.contDiff _).sub (hd.contDiff _)).contDiffAt
          ((hd.contDiff _).sub h0).contDiffAt).trans (add_le_add he' hd')
      have vd := Reseed.vac_univ.mpr hd
      have ve := Reseed.vac_univ.mpr he
      have h := h (Λ := 0) isOpen_univ (mem_univ _) ve.good vd.good
        (by linarith only [ha']) (by rw [abs_zero]; positivity) he'' (by linarith only [hd', ha])
      rw [ve.res (mem_univ x), vd.res (mem_univ x), sub_self, zero_sub, norm_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left he' (by positivity))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (measureReal_mono sub hD.ne)
        (show 0 ≤ C * (2 * a) * a by positivity)
      exact h.trans_eq (by ring)

/-! ## Square-summable annular control -/

/-- At dyadic scale R, a summable bound for R times squared unit-scale jets. -/
structure Control (d : Data) (w : ℕ → ℝ) : Prop where
  nonneg (n : ℕ) : 0 ≤ w n
  summable : Summable w
  bound (n : ℕ) (x : V 3) (hx : rad x ∈ Icc (3 / 4) (3 / 2)) :
    2 ^ n * jnorm 2 (d.zoom (2 ^ n)) x ^ 2 ≤ w n

variable {j : ℕ}

open ENNReal (ofReal)

def fee : ENNReal := ofReal (Reseed.factor (1 / 16))

lemma control (hj : 100 ≤ j) (hd : ContDiff ℝ ∞ d) (hs : wideSq j d < ⊤) :
    ∃ w, Control d w ∧ ∑' n, w n ≤ (fee * wideSq j d).toReal := by
  let pay (n : ℕ) := fee * Reseed.Weight.pay j 1 d n
  have tot : ∑' n, pay n = fee * wideSq j d := by
    unfold pay
    rw [ENNReal.tsum_mul_left, Reseed.Weight.wide hd]
  have fin : ∑' n, pay n < ⊤ := tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  have fp n : pay n ≠ ⊤ := ((ENNReal.le_tsum n).trans_lt fin).ne
  have sum := ENNReal.summable_toReal fin.ne
  have s := (summable_nat_add_iff (f := fun n => (pay n).toReal) 1).mpr sum
  rw [← tot, ENNReal.tsum_toReal_eq fp, sum.tsum_eq_zero_add]
  refine ⟨_, ⟨fun _ => ENNReal.toReal_nonneg, s, fun n x hx => ?_⟩,
    le_add_of_nonneg_left ENNReal.toReal_nonneg⟩
  let r := scale (n + 1)
  have hr : 0 ≤ r := (scale_pos _).le
  have cd : ContDiff ℝ j (d.zoom r) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      Data.contDiffAt_zoom (contDiff_infty.mp hd j).contDiffAt
  have ho : IsOpen (zone (n + 1)) := isOpen_Ioo.preimage continuous_rad
  have hrm : Metric.closedBall x (1 / 16) ⊆ zone (n + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hrad : rad (y - x) ≤ 2 * (1 / 16) :=
      (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hy
        (norm_nonneg _) (by norm_num))
    obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_rad_sub_rad_le y x).trans hrad)
    exact ⟨by linarith only [hx.1, h₁], by linarith only [hx.2, h₂]⟩
  change r * _ ≤ _
  rw [← ENNReal.ofReal_le_iff_le_toReal (fp _), ENNReal.ofReal_mul hr,
    ENNReal.ofReal_pow (jnorm_nonneg ..)]
  unfold pay Reseed.Weight.pay
  rw [pow_one, mul_left_comm fee]
  exact mul_le_mul_right (Reseed.box_pair ho cd.contDiffOn (by norm_num) hrm (by omega)) _

lemma zoom_euclidean (r : ℝ) : Data.euclidean.zoom r = Data.euclidean := by
  funext
  exact Prod.ext rfl (smul_zero r)

def radius (n : ℕ) : ℝ := 2 ^ n * (3 / 4)

/-- Invest annular bounds into the unit-scale increment estimate.
One scale factor passes in undoing the zoom; the unit-scale quadratic
payment already carries the inverse factor. -/
lemma step [Patch.API] :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {p q} {d e : Data},
      d.SmoothVac → e.SmoothVac → Control (d - Data.euclidean) p → Control (e - d) q →
      ∀ (n : ℕ), p n + q n ≤ δ → ∀ r ∈ Icc (radius n) (radius (n + 1)),
        dist (flux (e - d) r) (flux (e - d) (radius n)) ≤ C * (p n + q n) := by
  obtain ⟨δ, hδ, C, hC, inc⟩ := increment
  refine ⟨δ ^ 2, by positivity, C, hC, ?_⟩
  intro p q d e hd he hp hq n small r hr
  let R : ℝ := 2 ^ n
  let a := (p n + q n) / R
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR' := zero_lt_one.trans_le hR
  have hsum := add_nonneg (hp.nonneg n) (hq.nonneg n)
  have ha : 0 ≤ a := div_nonneg hsum hR'.le
  have ha' : √a ≤ δ := Real.sqrt_le_sqrt
    ((div_le_self hsum hR).trans small) |>.trans (Real.sqrt_sq hδ.le).le
  have ht : r / R ∈ Icc (3 / 4) (3 / 2) := by
    refine ⟨(le_div_iff₀' hR').mpr hr.1, (div_le_iff₀' hR').mpr (hr.2.trans ?_)⟩
    unfold radius R
    rw [pow_succ, mul_assoc]
    norm_num
  rw [← mul_div_cancel₀ r hR'.ne', radius, flux_zoom, flux_zoom, dist_smul₀,
    Real.norm_of_nonneg hR'.le, ← zoom_sub]
  calc
    _ ≤ R * (C * √a ^ 2) := by
      refine mul_le_mul_of_nonneg_left
        (inc (hd.zoom _) (he.zoom _) (Real.sqrt_nonneg _) ha' (fun x hx => ?_) ht)
        hR'.le
      rw [zoom_sub, ← zoom_euclidean R, zoom_sub]
      constructor
      · exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hR').mpr
          ((hp.bound n x hx).trans (le_add_of_nonneg_right (hq.nonneg n))))
      · exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hR').mpr
          ((hq.bound n x hx).trans (le_add_of_nonneg_left (hp.nonneg n))))
    _ = _ := by rw [Real.sq_sqrt ha, mul_left_comm, show R * a = _ from mul_div_cancel₀ _ hR'.ne']

lemma tiny (c ε : ℝ) (hε : 0 < ε) : ∃ a > 0, c * a < ε := by
  have h : Tendsto (fun a => c * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul c
  exact ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hε))).exists

/-- Flux at one sphere is continuous. -/
lemma fixed [WideAPI] (hj : 100 ≤ j) (r ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ ∞ d → wideSq j d < δ → ‖flux d r‖ < ε := by
  obtain ⟨a, ha, ha'⟩ := tiny (K * r ^ 2) ε hε
  obtain ⟨δ, hδ, h⟩ := WideAPI.close 1 ha
  refine ⟨δ, hδ, fun d hd hs => ?_⟩
  have hc := contDiff_infty.mp hd
  have h := h d (hc _) ((WideAPI.mono (by omega) _).trans_lt hs)
  rw [← dist_zero_right, ← show rest 0 = 0 by simp [rest]]
  rw [mul_assoc] at ha'
  refine (flux_bound hd r 0 _ (fun n _ => ?_)).trans_lt ha'
  rw [show radial 0 n = 0 by ext <;> simp [radial], sub_zero, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (sq_nonneg _)
  · have h₁ := (h 1 le_rfl (r • n)).le
    rw [pair_norm (hc 1), norm_iteratedFDeriv_one] at h₁
    exact (pi_norm_le_iff_of_nonneg ha.le).mpr fun i =>
      (norm_pd_le i d.h _).trans (max_le_iff.mp h₁).1
  · have h₀ := (h 0 (by decide) (r • n)).le
    rw [norm_iteratedFDeriv_zero] at h₀
    exact (max_le_iff.mp h₀).2

/-! ## Tail summation -/

lemma limit_of_increments {α : Type*} [MetricSpace α] [CompleteSpace α]
    {f : ℝ → α} {r : ℕ → ℝ} {b : ℕ → ℝ}
    (hm : Monotone r) (hr : Tendsto r atTop atTop)
    (hb : Summable b)
    (h : ∀ n, ∀ x ∈ Icc (r n) (r (n + 1)), dist (f x) (f (r n)) ≤ b n) :
    ∃ a, Tendsto f atTop (𝓝 a) ∧ dist (f (r 0)) a ≤ ∑' n, b n := by
  have hs (n) : dist (f (r n)) (f (r (n + 1))) ≤ b n :=
    (dist_comm _ _).trans_le (h n _ ⟨hm n.le_succ, le_rfl⟩)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (u := fun n => f (r n))
    (cauchySeq_of_dist_le_of_summable _ hs hb)
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε => ?_,
    dist_le_tsum_of_dist_le_of_tendsto₀ _ hs hb ha⟩
  have h0 : Tendsto (fun n => b n + dist (f (r n)) a) atTop (𝓝 0) := by
    simpa using hb.tendsto_atTop_zero.add (ha.dist (tendsto_const_nhds (x := a)))
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (r n)] with x hx
  by_contra hbad
  have hle (m) (hm : n ≤ m) : r m ≤ x := by
    induction m, hm using Nat.le_induction with
    | base => exact hx
    | succ m hnm ih =>
      by_contra! hgt
      exact hbad ((dist_triangle _ _ _).trans_lt
        ((add_le_add_left (h m x ⟨ih, hgt.le⟩) _).trans_lt (hn m hnm)))
  obtain ⟨m, hnm, hgt⟩ :=
    ((eventually_ge_atTop n).and (hr.eventually (eventually_gt_atTop x))).exists
  exact (hle m hnm).not_gt hgt

lemma small_control (hj : 100 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ ∞ d → wideSq j d < δ →
      ∃ q, Control d q ∧ ∑' n, q n < ε := by
  have h : Tendsto (fun z => fee * z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := fee)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto id (𝓝[>] (0 : ENNReal)) (𝓝 0))
      (.inr ENNReal.ofReal_lt_top.ne)
  obtain ⟨δ, hδ, h⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  refine ⟨δ, hδ, fun d hd hs => ?_⟩
  obtain ⟨q, hq, bound⟩ := control hj hd (hs.trans_le le_top)
  have h' : fee * wideSq j d < ofReal ε := (mul_le_mul_right hs.le _).trans_lt h
  exact ⟨q, hq, bound.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt
    (h'.trans_le le_top).ne).mp h')⟩

lemma stability [Patch.API] [WideAPI] (hj : 100 ≤ j) (hd : Wide j d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ e : Data, e.SmoothVac → wideSq j (e - d) < η →
      ∃ z, Tendsto (flux (e - d)) atTop (𝓝 z) ∧ ‖z‖ < ε := by
  obtain ⟨δ, hδ, C, hC, step⟩ := step
  obtain ⟨a, ha, ha'⟩ := tiny C (ε / 2) (half_pos hε)
  have ht := half_pos (lt_min ha hδ)
  -- First choose tail by base data, then small perturbation and one sphere.
  obtain ⟨p, hp, -⟩ := control hj (show ContDiff ℝ ∞ (d - Data.euclidean) from
    hd.cd.sub contDiff_const) hd.finite
  obtain ⟨N, ht₁⟩ := ((tendsto_sum_nat_add p).eventually (gt_mem_nhds ht)).exists
  obtain ⟨η, hη, fixed⟩ := fixed hj (radius N) (ε / 2) (half_pos hε)
  obtain ⟨η', hη', pay⟩ := small_control hj _ ht
  refine ⟨_, lt_min hη hη', fun e he hs => ?_⟩
  have hc : ContDiff ℝ ∞ (e - d) := he.cd.sub hd.cd
  obtain ⟨q, hq, ht₂⟩ := pay _ hc (lt_min_iff.mp hs).2
  have ps := (summable_nat_add_iff N).mpr hp.summable
  have qs := (summable_nat_add_iff N).mpr hq.summable
  let w := fun n => p (n + N) + q (n + N)
  have ws : Summable w := ps.add qs
  have bound : ∑' n, w n ≤ min a δ := by
    have ht₂' : ∑' n, q (n + N) ≤ ∑' n, q n :=
      (le_add_of_nonneg_left (Finset.sum_nonneg (fun n _ => hq.nonneg n))).trans
        (hq.summable.sum_add_tsum_nat_add N).le
    exact (ps.tsum_add qs).le.trans
      ((add_le_add ht₁.le (ht₂'.trans ht₂.le)).trans_eq (add_halves _))
  have ok n : w n ≤ δ :=
    (ws.le_tsum n (fun i _ => add_nonneg (hp.nonneg _) (hq.nonneg _))).trans
      (le_min_iff.mp bound).2
  let r := fun n => radius (n + N)
  have hm : Monotone r := by
    intro i j h
    unfold r radius
    gcongr
    norm_num
  have hr : Tendsto r atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat N)).atTop_mul_const (by norm_num)
  obtain ⟨z, hz, hz'⟩ := limit_of_increments (f := flux (e - d)) hm hr (ws.mul_left C)
    (fun n x hx => step hd.toSmoothVac he hp hq (n + N) (ok n) x
      ⟨hx.1, by rw [add_right_comm _ N]; exact hx.2⟩)
  rw [tsum_mul_left, show r 0 = radius N by simp [r]] at hz'
  refine ⟨z, hz, ?_⟩
  calc
    ‖z‖ ≤ dist (flux (e - d) (radius N)) z + ‖flux (e - d) (radius N)‖ := by
      rw [dist_comm, ← dist_zero_right, ← dist_zero_right]
      exact dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
      ((hz'.trans (mul_le_mul_of_nonneg_left (le_min_iff.mp bound).1 hC)).trans_lt ha')
      (fixed _ hc (lt_min_iff.mp hs).1)
    _ = _ := add_halves _

public theorem make [WideAPI] [Static.API] [Launch.StrongLift] [Patch.API] :
    PositiveAPI where
  fine hd hf := fine hd hf
  rest := by
    intro _ hj _ _ h
    rw [← read_rest]
    exact hasADM h.cd (strong hj h)
  nbhd := by
    intro j hj d m R hd hs hm
    have hz := strong hj (Launch.StrongLift.of_static hd.toSmoothVac hm hs j)
    let cone := {z : Pair | rad (sp (read (z + rest m))) < read (z + rest m) 0}
    have hcone : IsOpen cone := by
      have hsp : Continuous (sp : V 4 → V 3) :=
        continuous_pi fun _ => continuous_apply _
      have h := cont_read.comp (continuous_id.add (continuous_const (y := rest m)))
      exact isOpen_lt (continuous_rad.comp (hsp.comp h)) ((continuous_apply _).comp h)
    have h0 : 0 ∈ cone := by simpa [cone, read_rest]
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hcone 0 h0
    obtain ⟨η, hη, stable⟩ := stability hj hd ε hε
    obtain ⟨v, hv, hvd, sub⟩ := hd.exists_open hη
    refine ⟨_, hv, hvd, fun e hei => ?_⟩
    have hedge := (hv.wide _ hei).toSmoothVac
    obtain ⟨z, hf, hsmall⟩ := stable e hedge (sub _ hei)
    refine ⟨_, hasADM hedge.cd ?_, he (mem_ball_zero_iff.mpr hsmall)⟩
    exact (hf.add hz).congr' (.of_forall fun r => by
      rw [flux_sub hedge.cd hd.cd, sub_add_cancel])

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Positive.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Positive
