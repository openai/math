module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Source estimates

For the long reversal force (ADS Y setup/yearly). We prove the
negative-half time regularity estimate from small mass on time lines;
a version with spatial supports is convenient for angular localization.
See `Line.temp_cost`, `Line.sector`.

Also here: a spatial translation trick (`Slip.shift`) for directional
control. This gives a particularly direct route from physical bounds
on the launch strip to microlocal tests of a wave source on that strip.
In the spacetime L² estimate we replace tiny spatial translations by
tiny **time translations**. On the latter we can use exact temporal
frequency support, feeding the observed momentum just the temporal
frequency pointing in the local radial direction. We quantify the error
also against kernels with rapid decay and no prior measurability in time
(`Slip.Tangential.radialize`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith Ultra.Auction Ultra.Grow

open Ultra Micro RM Years MeasureTheory Set Filter
open scoped Real ContDiff Topology ComplexConjugate
open scoped Years.TimePrice FastInstances FastInstances.Normed

/-! ## Logarithmic bound for time frequencies -/

section Classical

variable {I : Type} [Period]

omit [Period] in
private lemma harmonic_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (|(k : ℝ)| + 1)⁻¹ ≤ 2 * (1 + Real.log (n+1)) := by
  suffices ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (|(k : ℝ)| + 1)⁻¹ ≤ 2 * harmonic (n+1) from
    this.trans (mul_le_mul_of_nonneg_left (by
      simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (n+1)) (by norm_num))
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : Finset.Icc (-(n.succ : ℤ)) n.succ =
        insert (n.succ : ℤ) (insert (-(n.succ : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), harmonic_succ]
    push_cast
    rw [abs_neg, abs_of_pos (by positivity)]
    rarith [ih]

private lemma tlam_bound (k : ℤ) :
    (tlam k)⁻¹ ≤ Period.len * (|(k : ℝ)| + 1)⁻¹ := by
  have h := abs_tau_le k
  rw [tau, abs_div, abs_neg, abs_of_pos Period.rad_pos] at h
  have ht := one_le_tlam k
  unfold Period.len
  aprice [h, ht, Period.valid, Real.two_le_pi]

private lemma fiber_norm_sq (k : ℤ) {v : SField I} {A} (hv : Ball 1 v A) :
    wnorm (wfiber k (temp (-0.5))) v ^ 2 ≤ Period.len * (|(k : ℝ)|+1)⁻¹ * A ^ 2 := by
  apply le_trans (b := (tlam k)⁻¹ * A ^ 2) _ (mul_le_mul_of_nonneg_right (tlam_bound k) (sq_nonneg _))
  have hk := tlam_pos k
  have hw := hv.wmono_mul (w' := wfiber k (temp (-0.5))) (c := tlam k ^ (-0.5 : ℝ))
    (by positivity) (by intro i; rw [Wt.one_apply, mul_one]; exact le_rfl)
  refine (pow_le_pow_left₀ (wnorm_nonneg ..) hw.wnorm_le 2).trans ?_
  rw [mul_pow, ←Real.rpow_mul_natCast hk.le]
  norm_num
  rw [Real.rpow_neg_one]

variable [BaseAPI]

lemma log_ball {u : CField I} {A B} (h₁ : Ball 1 u B)
    (h₂ : ∀ k, Ball 1 (fiber k u) (A / √Period.len)) (n : ℕ) :
    Ball (temp (-0.5)) u
      (√(A^2 * (2 * (1 + Real.log (n+1))) + Period.len / (n+1) * B^2)) := by
  have hf : Fits (temp (-0.5)) u := h₁.fits.wmono (temp.le_one (by norm_num))
  apply hf.ball_iff.mpr
  apply Real.le_sqrt_of_sq_le
  let s := Finset.Icc (-(n : ℤ)) n
  let q (k : ℤ) := if k ∈ s then (|(k : ℝ)|+1)⁻¹ else (0:ℝ)
  have hq : HasSum q (∑ k ∈ s, q k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  have hp := Period.len_pos
  have step := (hq.mul_left (A^2)).add ((hasSum_wnorm_fiber h₁.fits).mul_left (Period.len / (n+1)))
  refine (hasSum_le (fun k => ?_) (hasSum_wnorm_fiber hf) step).trans ?_
  · by_cases hk : k ∈ s
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine (fiber_norm_sq k (h₂ k)).trans ?_
      rw [div_pow, Real.sq_sqrt hp.le, show q k = _ from ite_eq_left hk]
      field_simp
      exact le_rfl
    · rw [show q k = 0 from ite_eq_right hk, mul_zero, zero_add]
      have he : (n : ℝ) ≤ |(k : ℝ)| := by
        simp only [s, Finset.mem_Icc] at hk
        exact_mod_cast (show (n : ℤ) ≤ |k| by rw [abs_eq_max_neg]; omega)
      refine (fiber_norm_sq k (fits_fiber h₁.fits k).self).trans ?_
      rw [div_eq_mul_inv]
      gcongr
  · exact add_le_add (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k hk => (show q k = _ from ite_eq_left hk).le).trans (harmonic_sum n))
      (sq_nonneg _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wnorm_nonneg ..) h₁.wnorm_le _)
      (by positivity))

end Classical

section
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E}

lemma lp_two_eq (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ x, ‖f x‖^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
  norm_num [one_div]

lemma lp_patch {s} (hs : MeasurableSet s) (hs' : μ s ≠ ⊤)
    {B} (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B ∧ (x ∉ s → f x = 0)) :
    lpNorm f 2 μ ≤ √(μ.real s) * B := by
  by_cases ha : AEStronglyMeasurable f μ
  · rw [lp_two_eq ha, ← Real.sqrt_sq hB, ←Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hs]
    refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ?_ (hf.mono ?_)
    · exact (integrable_indicator_iff hs).mpr (integrableOn_const hs')
    · rintro x ⟨g, h⟩
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) g _
      · simp [h hx, hx]
  · rw [lpNorm_of_not_aestronglyMeasurable ha]
    positivity

end

section

variable {I : Type} [Period] [Fintype I] {f : ESU → Arr I}

private def channel (k : ℤ) (f : ESU → Arr I) (x : S3) (i : I) :=
  ∫ t, conj (tmode k t) * f (t,x) i ∂timeVol

omit [Fintype I] in
private lemma channel_cont (hf : Continuous f) (k : ℤ) :
    Continuous (channel k f) := by
  unfold channel timeVol
  simp_rw [←integral_Icc_eq_integral_Ioc]
  refine continuous_pi fun i => continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  unfold Function.uncurry tmode tchar
  fun_prop

variable [BaseAPI]

private lemma fiber_eq (hf : Continuous f) (k : ℤ) :
    fiber k (coeff f) = scoeff (channel k f) := by
  funext ⟨p,i⟩
  change coeff f ((k,p),i) = _
  rw [coeff_apply (memLp_one_iff_integrable.mp (memLp_cylVol hf)),
    scoeff_apply (memLp_one_iff_integrable.mp (memLp_area3 (channel_cont hf k)))]
  have he : Continuous fun x => conj (cmode (k,p) x) * f x i :=
    (cm_cmode _).continuous.star.mul ((continuous_apply _).comp hf)
  rw [cylVol, integral_prod_symm _ (memLp_one_iff_integrable.mp (memLp_cylVol he))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold channel
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [cmode, map_mul, ←mul_assoc, mul_comm (conj (tmode _ _))]

lemma fiber_bound (hf : Continuous f) {s} (hs : MeasurableSet s)
    (ho : ∀ x, x ∉ s → ∀ t, f (t,x) = 0)
    {A} (ha : 0 ≤ A)
    (h : ∀ x, (∫ t, ‖f (t,x)‖ ∂timeVol) ≤ A) (k : ℤ) :
    Ball 1 (fiber k (coeff f)) (√(Fintype.card I) * (√(area3.real s) * A) / √Period.len) := by
  have hlen := Period.len_pos
  have hadd : 0 ≤ A / √Period.len := by positivity
  rw [fiber_eq hf k, mul_div_assoc, mul_div_assoc]
  have hc := memLp_area3 (p := 2) (channel_cont hf k)
  apply (fits_scoeff hc).ball_iff.mpr
  refine (wnorm_scoeff_le hc).trans (mul_le_mul_of_nonneg_left
    (lp_patch hs (measure_ne_top area3 _) hadd (.of_forall fun x => ⟨?_,?_⟩)) (by positivity))
  · refine (pi_norm_le_iff_of_nonneg hadd).mpr fun i => (norm_integral_le_integral_norm ..).trans ?_
    apply le_trans _ (div_le_div_of_nonneg_right (h x) (by positivity : 0 ≤ √Period.len))
    rw [← integral_div]
    refine integral_mono_of_nonneg (.of_forall fun t => norm_nonneg _) ?_ (.of_forall fun t => ?_)
    · exact (hf.comp (continuous_id.prodMk continuous_const)).norm.div_const _
        |>.integrableOn_Ioc
    · dsimp only
      rw [norm_mul, Complex.norm_conj, tmode, norm_div, norm_tchar, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_le_pi_norm ..) (by positivity)
  · intro hx
    funext i
    simp [channel, ho x hx]

lemma coeff_bound (hf : Continuous f) {s} (hs : MeasurableSet s)
    (ho : ∀ x, x ∉ s → ∀ t, f (t,x) = 0)
    {B} (hb : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B) :
    Ball 1 (coeff f) (√(Fintype.card I) * (√(Period.len * area3.real s) * B)) := by
  have hc := memLp_cylVol (p := 2) hf
  have ht : cylVol.real (univ ×ˢ s) = Period.len * area3.real s := by
    simp [cylVol,Measure.real,timeVol,Period.len_pos.le]
  rw [← ht]
  apply (fits_coeff hc).ball_iff.mpr
  refine (wnorm_coeff_le hc).trans (mul_le_mul_of_nonneg_left
    (lp_patch (MeasurableSet.univ.prod hs) (measure_ne_top cylVol _) hb
      (.of_forall fun x => ⟨h x, fun hx => ?_⟩)) (by positivity))
  exact ho x.2 (fun he => hx ⟨trivial, he⟩) x.1

end

lemma upper {X : Type} [Nonempty X] {r : Budget} {a : Hy ℝ} (b : Hy (X → ℝ))
    (h : ∀ x : Hy X, b x ≲[r] a) :
    ∃ A : Hy ℝ, A ≲[r] a ∧ Ev (0 ≤ A ∧ ∀ x, b x ≤ A) := by
  obtain ⟨C,hc,cp,h⟩ := r.uniform (fun _ => True) b (fun _ => a) (fun x _ => h x)
  let A : Hy ℝ := C * |a|
  refine ⟨A, by unfold A; aprice [hc],
    (cp.and h).mono fun g => ⟨mul_nonneg g.1.le (abs_nonneg _),
      fun x => (le_abs_self _).trans (g.2 x trivial)⟩⟩

section

variable [Request] [Design] [Scene]

/-- Subpower in the pump scale (`Soft.puff`). -/
abbrev tone := Budget.subpow 0 M⁻¹
abbrev haze := Budget.poly 0 M⁻¹

namespace Cost

lemma huge_M : Huge 0 M⁻¹ := by
  intro x hx; obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

lemma huge_m : Huge 0 m⁻¹ := by
  intro x hx; obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

lemma tone_small : M ≺[tone] 1 := by price [huge_M.one_strict]
lemma tone_haze : tone ≤ haze := Budget.subpow_le_poly _ _
lemma faint_small : m ≺[faint] 1 := by price [huge_m.one_strict]
lemma faint_coarse : faint ≤ coarse := Budget.subpow_le_poly _ _

lemma haze_faint [Sparse] : haze ≤ faint :=
  (huge_M.poly_le_iff (Budget.subpow_powers _ _)).mpr
    (huge_m.bound_subpow_iff.mpr (by
      intro x hx p; obtain ⟨a, ha⟩ := std_zero_iff.mp hx
      price [p, ha]))

lemma log_m : Real.log m ≲[tone] 1 := by
  have h : Ev (0 ≤ -Real.log m ∧ -Real.log m ≤ Real.log M⁻¹ ^ 2) := by price []
  aprice [h, huge_M.log_subpow]

end Cost

variable {I : Type} [Fintype I] {r : Budget} {f : Hy (ESU → Arr I)}

/-- Bounds on lines in the time direction for a raw source field. -/
structure Line (r : Budget) (f : Hy (ESU → Arr I)) : Prop where
  cont : Ev (Continuous f)
  sup (x : Hy ESU) : ‖f x‖ ≲[r] 1
  mass (x : Hy S3) : ∫ t, ‖f (t,x)‖ ∂timeVol ≲[r] m

lemma Line.uniform_mass (hf : Line r f) :
    ∃ A : Hy ℝ, A ≲[r] m ∧ Ev (0 ≤ A ∧ ∀ x, (∫ t, ‖f (t,x)‖ ∂timeVol) ≤ A) := by
  exact upper _ hf.mass

omit [Fintype I] in
private lemma log_o [BaseAPI] {u : Hy (CField I)} {a b w : Hy ℝ}
    (hr : tone ≤ r)
    (ha : a ≲[r] m * w)
    (hb : b ≲[r] √Yperiod * w)
    (h : Ev (Ball 1 u b ∧ ∀ k, Ball 1 (fiber k u) (a / √Yperiod))) :
    OBall r (temp (-0.5)) u (m * w) := by
  let n : Hy ℕ := ⌊m⁻¹ ^ 10⌋₊
  have logr : Real.log (n+1 : ℝ) ≲[r] 1 := by
    have hu : Ev ((n+1 : ℝ) ≤ m⁻¹ ^ 11) := by unfold n; price []
    have hx : Ev (Real.log (n+1 : ℝ) ≤ Real.log (m⁻¹ ^ 11)) :=
      hu.mono fun g => Real.log_le_log (by positivity) g
    have hmin : Ev (0 ≤ Real.log (n+1 : ℝ)) :=
      .of_forall (Real.log_nonneg (by simp))
    simp_rw [Real.log_pow, Real.log_inv] at hx
    aprice [Cost.log_m, hr, hx, hmin]
  have tail : Yperiod / (n+1 : ℝ) * √Yperiod ^ 2 ≲ m^2 := by
    unfold n
    price [Yperiod_bounds]
  refine ⟨_, h.mono (fun g => log_ball g.1 g.2 n), ?_⟩
  simp only [len_eq]
  aprice [logr, tail, ha, hb]

lemma Line.sector [BaseAPI] (hf : Line r f) (hr : tone ≤ r)
    {s : Hy (Set S3)}
    (hs : Ev (MeasurableSet s))
    (ho : Ev (∀ x, x ∉ s → ∀ t, f (t,x) = 0)) :
    OBall r (temp (-0.5)) (coeff f) (m * √(area3.real s)) := by
  obtain ⟨A,a,ha⟩ := hf.uniform_mass
  obtain ⟨B,b,hb⟩ := upper (fun x => ‖f x‖) hf.sup
  refine log_o hr (a := √(Fintype.card I) * (√(area3.real s) * A))
    (b := √(Fintype.card I) * (√(Yperiod * area3.real s) * B)) (by aprice [a])
    (by aprice [b, Ev.of_forall Yperiod_pos]) ?_
  filter_upwards [hf.cont, hs, ho, ha, hb] with i c s o m p
  exact ⟨coeff_bound c s o p.1 p.2, fiber_bound c s o m.1 m.2⟩

lemma Line.temp_cost [BaseAPI] (hf : Line r f) (hr : tone ≤ r) :
    OBall r (temp (-0.5)) (coeff f) m :=
  (hf.sector hr (s := univ) (.of_forall MeasurableSet.univ)
    (.of_forall fun _ h => (h trivial).elim)).trans (by aprice [])

end

open Gauge

/-! ## Time-line mass criterion -/

private lemma kernel_integral [Period] {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc 0 Period.len) :
    (∫ s, (a + |s-t|)⁻¹ ∂timeVol) ≤ 2 * Real.log ((a + Period.len)/a) := by
  have hℓ := Period.len_pos.le
  let g x := (a + |x|)⁻¹
  have hc : Continuous g := (continuous_const.add continuous_id.abs).inv₀ fun _ =>
    (add_pos_of_pos_of_nonneg ha (abs_nonneg _)).ne'
  have h : (∫ x in (0 : ℝ)..Period.len, g x) = Real.log ((a + Period.len)/a) := by
    calc
      _ = ∫ x in (0 : ℝ)..Period.len, (a + x)⁻¹ := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hℓ] at hx
        simp only [g, abs_of_nonneg hx.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹), add_zero, integral_inv]
        rw [uIcc_of_le (le_add_of_nonneg_right hℓ)]
        exact fun hx => ha.not_ge hx.1
  have h' : (∫ x in -Period.len..0, g x) = Real.log ((a + Period.len)/a) := by
    rw [← h]
    simpa [g] using (intervalIntegral.integral_comp_neg (a := 0) (b := Period.len) g).symm
  change (∫ s, g (s-t) ∂timeVol) ≤ _
  apply le_trans (b := ∫ x in -Period.len..Period.len, g x)
  · rw [timeVol, ←intervalIntegral.integral_of_le hℓ, intervalIntegral.integral_comp_sub_right]
    exact intervalIntegral.integral_mono_interval (by rarith [ht.2])
      (sub_le_sub_right hℓ _) (sub_le_self _ ht.1)
      (.of_forall fun _ => inv_nonneg_of_nonneg (add_nonneg ha.le (abs_nonneg _)))
      (hc.intervalIntegrable ..)
  · rw [←intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ 0) (hc.intervalIntegrable ..), h, h', ←two_mul]

section
variable [Request] [Design] [Scene] {r : Budget}

lemma kernel_line (hr : tone ≤ r) (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 Yperiod)) :
    (fun s => (m + |s-t|)⁻¹) ≲g[r,L1 timeVol] 1 := by
  have hp : Ev (∀ s : ℝ, 0 < m + |s-t|) :=
    .of_forall fun _ => add_pos_of_pos_of_nonneg m_pos (abs_nonneg _)
  refine GBound.lof_integral ?_ ?_
  · exact hp.mono fun g =>
      (((continuous_const.add (continuous_id.sub continuous_const).abs).inv₀
        (fun s => (g s).ne')).norm).integrableOn_Ioc
  · have hx : Ev (0 ≤ (∫ s, ‖(m + |s-t|)⁻¹‖ ∂timeVol) ∧
        (∫ s, ‖(m + |s-t|)⁻¹‖ ∂timeVol) ≤ 2 * Real.log ((m+Yperiod)/m)) :=
      (hp.and ht).mono fun g => ⟨integral_nonneg fun _ => norm_nonneg _, by
        simp_rw [Real.norm_of_nonneg (inv_nonneg_of_nonneg (g.1 _).le)]
        exact kernel_integral m_pos g.2⟩
    have hlog : Ev (Real.log ((m+Yperiod)/m) ≤ -3 * Real.log m) := by
      have : Ev ((m+Yperiod)/m ≤ m⁻¹ ^ 3) := by price [Yperiod_bounds]
      filter_upwards [this] with i h
      have h' := Real.log_le_log (div_pos (add_pos m_pos Yperiod_pos) m_pos) h
      simpa [Real.log_pow, Real.log_inv] using h'
    aprice [hlog, hx, hr, Cost.log_m]

lemma line_mass (hr : tone ≤ r) (F : Hy (ℝ → ℝ)) (hc : Ev (Continuous F))
    (h : ∀ (s t : Hy ℝ), Ev (s ∈ Icc 0 Yperiod) → Ev (t ∈ Icc 0 Yperiod) →
      min |F s| |F t| * (m + |s-t|) ≲[r] m) :
    (∫ s, F s ∂timeVol) ≲[r] m := by
  obtain ⟨t,ht⟩ := ev_exists.mp (hc.mono fun c => isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Yperiod_pos.le) c.abs.continuousOn)
  have hm := ht.mono fun g => g.1
  apply GBound.lintegral_real
  refine ((kernel_line hr t hm).lscaleOn (s := m) (fun s => s ∈ Icc 0 Yperiod)
    (.of_forall ((ae_restrict_mem measurableSet_Ioc).mono fun _ hk => ⟨hk.1.le,hk.2⟩)) ?_).trans
      (by ugrow [])
  intro s hs
  have he : Ev (|F s| ≤ |F t|) := (ht.and hs).mono fun g => g.1.2 g.2
  have hp : Ev (0 < m) := .of_forall m_pos
  aprice [h s t hs hm, he, hp]

end

/-! ## Physical and spectral L² costs -/

lemma ltwo_iff {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Hy (Measure X)} {f : Hy (X → E)}
    (hf : Ev (MemLp f 2 μ)) {r : Budget} {a : Hy ℝ} :
    f ≲g[r, L2 μ] a ↔ lpNorm f 2 μ ≲[r] a := by
  have he : Ev (lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ) :=
    hf.mono fun h => by rw [lp_two_eq h.aestronglyMeasurable, Real.sq_sqrt
      (integral_nonneg fun x => sq_nonneg _)]
  constructor
  · intro h
    ugrow [he, h.lintegral_sq]
  · intro g
    exact GBound.lof_integral_sq (hf.mono fun h => h.integrable_norm_pow (by norm_num))
      (by ugrow [g,he])
section
variable [BaseAPI] {I : Type} [Fintype I] {r : Budget} {a : Hy ℝ}

lemma cyl_iff [Request] [Design] [Scene]
    {f : Hy (ESU → Arr I)} {u : Hy (CField I)} (hf : Ev (CRep u f)) :
    f ≲g[r, L2 cylVol] a ↔ OBall r 1 u a := by
  rw [ltwo_iff (hf.mono fun h => h.memLp), OBall, RBall.iff, and_iff_right (hf.mono fun h => h.fits)]
  have he : Ev (0 ≤ lpNorm f 2 cylVol ∧
      lpNorm f 2 cylVol ≤ wnorm 1 u ∧ wnorm 1 u ≤ √(Fintype.card I) * lpNorm f 2 cylVol) :=
    hf.mono fun h => by rw [← h.coeff_eq]; exact
      ⟨lpNorm_nonneg, lpNorm_le_wnorm_coeff h.memLp, wnorm_coeff_le h.memLp⟩
  constructor <;> intro h <;> ugrow [h, he]

lemma space_iff
    {f : Hy (S3 → Arr I)} {u : Hy (SField I)} (hf : Ev (SRep u f)) :
    f ≲g[r, L2 area3] a ↔ OBall r 1 u a := by
  rw [ltwo_iff (hf.mono fun h => h.memLp), OBall, RBall.iff, and_iff_right (hf.mono fun h => h.fits)]
  have he : Ev (0 ≤ lpNorm f 2 area3 ∧
      lpNorm f 2 area3 ≤ wnorm 1 u ∧ wnorm 1 u ≤ √(Fintype.card I) * lpNorm f 2 area3) :=
    hf.mono fun h => by rw [← h.coeff_eq]; exact
      ⟨lpNorm_nonneg, lpNorm_le_wnorm_scoeff h.memLp, wnorm_scoeff_le h.memLp⟩
  constructor <;> intro h <;> ugrow [h, he]

end

lemma integral_exchange {r : Budget} {X Y E F : Type} [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Hy (Measure X)} {ν : Hy (Measure Y)}
    (hm : Ev (SFinite μ)) (hn : Ev (SFinite ν))
    {s t : Hy ℝ} {w : Hy (Y → ℝ)} (hw : w ≲g[r,L2 ν] s)
    {f : Hy (X × Y → E)} (hf : f ≲g[r,L2 (μ.prod ν)] t)
    {g : Hy (X → Y → F)}
    (h : ∀ (x : Hy X) (y : Hy Y), ‖g x y‖ ≲[r] ‖w y‖ * ‖f (x,y)‖) :
    (fun x => ∫ y, g x y ∂ν) ≲g[r,L2 μ] (s*t) := by
  obtain ⟨a,b,hb⟩ := hf.lslice hm hn
  refine b.lscaleOn (fun x => L2 ν (fun y => f (x,y)) (a x)) hb fun x hx => ?_
  refine (hw.lcs (g := fun y => f (x,y)) (s := ‖a x‖) ?_ (h x)).lintegral
  exact ⟨a x, hx, by ugrow []⟩

private abbrev decay (v : V 3) : ℝ := ((1 + ‖v‖)^2)⁻¹

private lemma decay_ok {r : Budget} : decay ≲g[r,L2 volume] 1 := by
  refine GBound.lof_integral_sq (.of_forall ?_) (by ugrow [])
  refine (integrable_one_add_norm (r := 4) (E := V 3) ?_).congr (.of_forall fun x => ?_)
  · norm_num [V, Module.finrank_pi]
  · simp [decay, Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖)]
    norm_num [← pow_mul]

lemma rapid_exchange {r : Budget} {X E F : Type} [Nonempty X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Hy (Measure X)} (hm : Ev (SFinite μ)) {s t : Hy ℝ}
    {f : Hy (V 3 → X → E)}
    (hme : Ev (AEStronglyMeasurable (Function.uncurry f) (volume.prod μ)))
    (hf : ∀ v : Hy (V 3), f v ≲g[r,L2 μ] ((1+‖v‖)^2 * t))
    {g : Hy (X → V 3 → F)}
    (h : ∀ (x : Hy X) (v : Hy (V 3)), ‖g x v‖ * (1+‖v‖)^6 ≲[r] s * ‖f v x‖) :
    (fun x => ∫ v, g x v) ≲g[r,L2 μ] (s*t) := by
  have v : Ev (SFinite (volume : Measure (V 3))) := .of_forall inferInstance
  have dr := decay_ok (r := r)
  have hprod :
      (fun p => decay p.1 ^ 2 * ‖f p.1 p.2‖) ≲g[r,L2 (volume.prod μ)] t := by
    refine (dr.lunsliceOn (s := t) v hm ?_ (fun _ => True)
      (.of_forall (.of_forall fun _ => trivial)) ?_).trans (by ugrow [])
    · exact hme.mono fun g => (by fun_prop :
        AEStronglyMeasurable (fun p => decay p.1 ^ 2) (volume.prod μ)).mul g.norm
    · intro y _
      refine ((hf y).lscale (s := decay y ^ 2) ?_).trans (by unfold decay; aprice [])
      intro x
      aprice []
  have w : (fun y => s * decay y) ≲g[r,L2 volume] s :=
    (dr.lscale (s := s) (fun _ => by aprice [])).trans (by ugrow [])
  refine integral_exchange hm v w (hprod.lswap v hm) ?_
  intro x y
  simp only [Prod.swap_prod_mk, decay]
  aprice [h x y]

/-!
## Shift estimate

Used with radial unit direction `n` on a pole patch (cut off smoothly
elsewhere). A *pullback* by spatial multiplication `x ↦ exp(v) x`
is approximated by the pullback by time translation by `-n(x) · v`.
Proof: interpolate along the one-parameter group. Crucial here is that a
first spatial derivative, corrected by a multiple of the time derivative,
differentiates tangentially to the launch sheet and need not pay a frequency
factor.
-/

namespace Slip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ESU → E}

private lemma joint_path {g d e : ℝ → ℝ → E}
    (hd : ∀ x y, HasDerivAt (fun t => g t y) (d x y) x)
    (he : ∀ x y, HasDerivAt (g x) (e x y) y)
    (cd' : Continuous (Function.uncurry d)) (ce : Continuous (Function.uncurry e))
    {t : ℝ → ℝ} {s a : ℝ} (ht : HasDerivAt t a s) :
    HasDerivAt (fun u => g (t u) u) (a • d (t s) s + e (t s) s) s := by
  have hh := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ)
    (u := (t s,s)) (f := g)
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (d x y))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (e x y))
    (.of_forall fun _ => (hd ..).hasFDerivAt)
    (.of_forall fun _ => (he ..).hasFDerivAt) ?_ ?_
  · rw [← one_smul ℝ (e (t s) s)]
    exact hh.hasFDerivAt.comp_hasDerivAt (f := fun x => (t x,x)) s
      (ht.prodMk (hasDerivAt_id' s))
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ..)).continuous.comp
      cd').continuousAt
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ..)).continuous.comp
      ce).continuousAt

local instance : ContinuousMul S3 := ⟨(S3.cd_mul (k := 0)).continuous⟩
lemma curve (hc : Cm ESU ∞ f) {t : ℝ → ℝ} {a s}
    (ht : HasDerivAt t a s) (v : V 3) (q : S3) :
    let p x : ESU := (t x, S3.exp (x • v) * q)
    HasDerivAt (fun x => f (p x))
      (a • Ederiv 0 f (p s) + ∑ i, v i • Ederiv i.succ f (p s)) s := by
  let p (x y : ℝ) : ESU := (x, S3.exp (y • v) * q)
  have cp : Continuous (Function.uncurry p) := continuous_fst.prodMk
    (((S3.cd_exp (k := 0)).continuous.comp (continuous_snd.smul continuous_const)).mul continuous_const)
  have h1 : Cm ESU 1 f := hc.of_le (by simp)
  refine joint_path (g := fun x y => f (p x y)) (d := fun x y => Ederiv 0 f (p x y))
    (e := fun x y => ∑ i, v i • Ederiv i.succ f (p x y))
    (fun x y => hasDerivAt_Ederiv (h1 _)) ?_ ((hc.Ederiv _).continuous.comp cp) ?_ ht
  · intro x y
    simp only [p, Ederiv_space (h1 (p x y))]
    exact S3.hasDerivAt_basis ((h1 _).slice_right S3.reg)
      (S3.hasDerivAt_exp_mul ..)
  · exact continuous_finsetSum _ fun i _ =>
      continuous_const.smul ((hc.Ederiv _).continuous.comp cp)

section
omit [NormedSpace ℝ E]

variable [BaseAPI] [Period]

omit [BaseAPI] in
lemma integral_shift {h : ℝ → ℝ} (hp : Function.Periodic h Period.len) (d : ℝ) :
    ∫ t, h (t+d) ∂timeVol = ∫ t, h t ∂timeVol := by
  unfold timeVol
  rw [← intervalIntegral.integral_of_le Period.len_pos.le,
    ← intervalIntegral.integral_of_le Period.len_pos.le,
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hp.intervalIntegral_add_eq d 0

lemma integral_slip (q : S3) {d : S3 → ℝ} (hd : Continuous d)
    {g : ESU → ℝ} (hg : Continuous g) (hp : Per g) :
    ∫ p, g (p.1 + d p.2, q * p.2) ∂cylVol = ∫ p, g p ∂cylVol := by
  have h : Continuous fun p : ESU => g (p.1 + d p.2, q * p.2) := hg.comp
    ((continuous_fst.add (hd.comp continuous_snd)).prodMk (continuous_const.mul continuous_snd))
  rw [cylVol, integral_prod_symm _ (memLp_one_iff_integrable.mp (memLp_cylVol h)),
    integral_prod_symm _ (memLp_one_iff_integrable.mp (memLp_cylVol hg))]
  refine Eq.trans ?_ ((S3.area_mp_mul_left q).integral_comp ?_ _)
  · refine integral_congr_ae (.of_forall fun x =>
      integral_shift (h := fun t => g (t, q*x)) (fun t => hp (t,q*x)) (d x))
  · exact (continuous_const.mul continuous_id).measurableEmbedding (mul_right_injective q)
end

variable [Request] [Design] [Scene] [BaseAPI]

omit [NormedSpace ℝ E] in
lemma cost_slip (q : Hy S3) {d : Hy (S3 → ℝ)} (hd : Ev (Continuous d))
    {f : Hy (ESU → E)} (hf : Ev (Continuous f)) (hp : Ev (Per f))
    {r : Budget} {a : Hy ℝ} (h : f ≲g[r,L2 cylVol] a) :
    (fun p => f (p.1 + d p.2, q * p.2)) ≲g[r,L2 cylVol] a := by
  refine GBound.lof_integral_sq ?_ ?_
  · exact (hf.and hd).mono fun g => memLp_one_iff_integrable.mp
      (memLp_cylVol ((g.1.comp ((continuous_fst.add (g.2.comp continuous_snd)).prodMk
        (continuous_const.mul continuous_snd))).norm.pow _))
  · have he : Ev (∫ p, ‖f (p.1 + d p.2, q * p.2)‖ ^ 2 ∂cylVol = ∫ p, ‖f p‖ ^ 2 ∂cylVol) :=
      ((hf.and hp).and hd).mono fun g => integral_slip q g.2 (g.1.1.norm.pow _)
        (fun x => congrArg (fun z => ‖z‖ ^ 2) (g.1.2 x))
    ugrow [he, h.lintegral_sq]

/-- Tangential derivative. -/
def across (n : S3 → V 3) (i : Fin 3) (f : ESU → E) (p : ESU) : E :=
  Ederiv i.succ f p + n p.2 i • Ederiv 0 f p

def err (n : S3 → V 3) (f : ESU → E) (v : V 3) (p : ESU) :=
  f (p.1, S3.exp v * p.2) - f (p.1 - v ⬝ᵥ n p.2, p.2)

private def route (n : S3 → V 3) (v : V 3) (s : ℝ) (p : ESU) : ESU :=
  (p.1 + (s-1)*(v ⬝ᵥ n p.2), S3.exp (s • v) * p.2)

private def rate (n : S3 → V 3) (v : V 3) (f : ESU → E) (s : ℝ) (p : ESU) : E :=
  (v ⬝ᵥ n p.2) • Ederiv 0 f (route n v s p) +
    ∑ i, v i • Ederiv i.succ f (route n v s p)

omit [Request] [Design] [Scene] [BaseAPI] in
private lemma rate_cont {n : S3 → V 3} (hn : Continuous n) (hc : Cm ESU ∞ f) (v : V 3) :
    Continuous (Function.uncurry (rate n v f)) := by
  have h : Continuous (fun p : ℝ × ESU => v ⬝ᵥ n p.2.2) :=
    continuous_const.dotProduct (hn.comp continuous_snd.snd)
  have hr : Continuous (Function.uncurry (route n v)) :=
    (continuous_snd.fst.add ((continuous_fst.sub continuous_const).mul h)).prodMk
      (((S3.cd_exp (k := 0)).continuous.comp (continuous_fst.smul continuous_const)).mul
        continuous_snd.snd)
  exact (h.smul ((hc.Ederiv _).continuous.comp hr)).add
    (continuous_finsetSum _ fun _ _ => continuous_const.smul ((hc.Ederiv _).continuous.comp hr))

omit [Request] [Design] [Scene] [BaseAPI] in
private lemma err_eq [CompleteSpace E] {n : S3 → V 3} (hn : Continuous n)
    (hc : Cm ESU ∞ f) (v : V 3) (p : ESU) :
    err n f v p = ∫ s in Ioc 0 1, rate n v f s p := by
  have hd (s : ℝ) : HasDerivAt (fun u => f (route n v u p)) (rate n v f s p) s :=
    curve hc (by simpa using (((hasDerivAt_id' s).sub_const 1).mul_const (v ⬝ᵥ n p.2)).const_add p.1)
      v p.2
  have cr : Continuous (fun s => rate n v f s p) :=
    (rate_cont hn hc v).comp (continuous_id.prodMk continuous_const)
  rw [←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (cr.intervalIntegrable ..)]
  simp [route, S3.exp_zero, err, sub_eq_add_neg]

omit [Request] [Design] [Scene] [BaseAPI] in
private lemma rate_eq (n : S3 → V 3) (v : V 3) (s : ℝ) :
    rate n v f s = fun p =>
      ∑ i, (v i • across n i f (route n v s p) +
        (v i * (n p.2 i - n (route n v s p).2 i)) • Ederiv 0 f (route n v s p)) := by
  funext p
  rw [rate, dotProduct, Finset.sum_smul, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [across, smul_add, ←mul_smul, mul_sub, sub_smul]
  abel

lemma shift [CompleteSpace E] [SecondCountableTopology E]
    {n : Hy (S3 → V 3)} {f : Hy (ESU → E)} {r : Budget} {P : Hy ℝ}
    (hn : Ev (Continuous n)) (hP : Ev (0 ≤ P))
    (lip : ∀ (x : Hy S3) (v : Hy (V 3)) (i : Fin 3),
      n x i - n (S3.exp v * x) i ≲[r] ‖v‖)
    (hc : Ev (Cm ESU ∞ f)) (hp : Ev (Per f))
    (ht : Ederiv 0 f ≲g[r, L2 cylVol] P)
    (hx : ∀ i, across n i f ≲g[r, L2 cylVol] 1) (v : Hy (V 3)) :
    err n f v ≲g[r, L2 cylVol] (‖v‖ + P * ‖v‖^2) := by
  have he : Ev ((fun p => ∫ s in Ioc 0 1, rate n v f s p) = err n f v) :=
    (hn.and hc).mono fun g => funext fun p => (err_eq g.1 g.2 _ p).symm
  refine GBound.congr (GBound.lminkowskiOn ?_ (.of_forall inferInstance)
    ((hn.and hc).mono fun g => (rate_cont g.1 g.2 v).aestronglyMeasurable)
    (fun s => s ∈ Ioc 0 1) (.of_forall (ae_restrict_mem measurableSet_Ioc)) ?_) he
  · exact .of_forall ⟨by simp⟩
  intro s hs
  have hd : Ev (Continuous (fun x => (s-1)*(v ⬝ᵥ n x))) :=
    hn.mono fun g => continuous_const.mul (continuous_const.dotProduct g)
  have ec i : Ev (Continuous (Ederiv i f)) := hc.mono fun g => (g.Ederiv i).continuous
  have ep i : Ev (Per (Ederiv i f)) := (hp.and hc).mono fun g =>
    g.1.ederiv (g.2.of_le (by simp)) i
  simp_rw [rate_eq]
  apply GBound.lsum
  intro i _
  have vi : Ev (‖v i‖ ≤ ‖v‖) := .of_forall (norm_le_pi_norm ..)
  apply GBound.ladd
  · have hc : Ev (Continuous (across n i f)) :=
      ((ec i.succ).and (hn.and (ec 0))).mono fun g => g.1.add
        (((continuous_apply _).comp (g.2.1.comp continuous_snd)).smul g.2.2)
    have hp : Ev (Per (across n i f)) :=
      ((ep i.succ).and (ep 0)).mono fun g => fun x => by
        rw [across, across, g.1 x, g.2 x]; rfl
    have hh : (fun p => across n i f (route n v s p)) ≲g[r,L2 cylVol] 1 :=
      cost_slip _ hd hc hp (hx i)
    refine (hh.lscale (s := ‖v‖) (fun x => ?_)).trans (by aprice [hP])
    simp only [norm_smul]
    ugrow [vi]
  · have hh : (fun p => Ederiv 0 f (route n v s p)) ≲g[r,L2 cylVol] P :=
      cost_slip _ hd (ec 0) (ep 0) ht
    refine (hh.lscale (s := ‖v‖^2) (fun x => ?_)).trans (by aprice [hP])
    have hs' : Ev (‖s • v‖ ≤ ‖v‖) := hs.mono fun g => by
      rw [norm_smul, Real.norm_of_nonneg g.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) g.2
    have hl : (n x.2 i - n (route n v s x).2 i) ≲[r] ‖s • v‖ := lip _ _ _
    simp only [norm_smul, norm_mul]
    ugrow [hs', hl, vi]

structure Tangential (r : Budget) (P : Hy ℝ) (n : Hy (S3 → V 3)) (f : Hy (ESU → E)) : Prop where
  p : Ev (0 < P)
  dir : Ev (Continuous n)
  lip (x : Hy S3) (v : Hy (V 3)) (i : Fin 3) :
    n x i - n (S3.exp v * x) i ≲[r] ‖v‖
  cm : Ev (Cm ESU ∞ f)
  per : Ev (Per f)
  time : Ederiv 0 f ≲g[r,L2 cylVol] P
  space (i) : across n i f ≲g[r,L2 cylVol] 1

lemma Tangential.radialize [CompleteSpace E] [SecondCountableTopology E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : Budget} {P : Hy ℝ} {n : Hy (S3 → V 3)} {f : Hy (ESU → E)} (h : Tangential r P n f)
    {s : Hy ℝ} {g : Hy (ESU → V 3 → F)}
    (hg : ∀ (x : Hy ESU) (z : Hy (V 3)),
      ‖g x z‖ * (1+‖z‖)^6 ≲[r] s * ‖err n f ((-P⁻¹) • z) x‖) :
    (fun x => ∫ z, g x z) ≲g[r,L2 cylVol] (s * P⁻¹) := by
  refine rapid_exchange (.of_forall inferInstance) (f := fun z => err n f ((-P⁻¹) • z)) ?_ ?_ hg
  · filter_upwards [h.dir, h.cm] with i hd hc
    have hv : Continuous fun y : V 3 × ESU => (-P⁻¹ : ℝ) • y.1 :=
      (continuous_const (y := (-P⁻¹ : ℝ))).smul continuous_fst
    exact ((hc.continuous.comp (continuous_snd.fst.prodMk
      (((S3.cd_exp (k := 0)).continuous.comp hv).mul continuous_snd.snd))).sub
      (hc.continuous.comp ((continuous_snd.fst.sub
        (hv.dotProduct (hd.comp continuous_snd.snd))).prodMk continuous_snd.snd))).aestronglyMeasurable
  · intro v
    refine (shift h.dir (h.p.mono fun g => g.le) h.lip h.cm h.per h.time h.space _).trans ?_
    simp only [norm_smul]
    aprice [h.p]

end Slip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
