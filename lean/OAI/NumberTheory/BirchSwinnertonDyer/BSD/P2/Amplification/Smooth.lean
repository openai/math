module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Conv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

namespace Smooth

open scoped Classical ContDiff Matrix.Norms.Frobenius
open Common MeasureTheory Real

/-! ### A shrinking probability density -/

def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma radius_le (n : ℕ) : radius n ≤ 1 :=
  (div_le_one (by positivity)).mpr (by simp)

variable (F) (n : ℕ)

def bump : ContDiffBump (0 : ℝ) where
  rIn := radius n / 2
  rOut := radius n
  rIn_pos := by unfold radius; positivity
  rIn_lt_rOut := half_lt_self (by unfold radius; positivity)

def k := (bump n).normed volume

lemma k_smooth : ContDiff ℝ ∞ (k n) := (bump n).contDiff_normed
lemma k_compact : HasCompactSupport (k n) := (bump n).hasCompactSupport_normed
lemma k_nonneg (x) : 0 ≤ k n x := (bump n).nonneg_normed x
lemma k_integrable : Integrable (k n) := (bump n).integrable_normed
lemma k_mass : ∫ t, k n t = 1 := (bump n).integral_normed

lemma k_supp {x} (hx : k n x ≠ 0) : |x| ≤ radius n := by
  change x ∈ Function.support (k n) at hx
  rw [k, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hx
  exact hx.le

def raw (z : TimeAxis) :=
  if F.res z.g = 1 then exp (-(z.t/2)) * (Fintype.card F.G * k n z.t) else 0

lemma raw_level : Function.FactorsThrough (raw F n) F.resTime := by
  intro x y h
  have ht : x.t = y.t := by simpa using congrArg TimeType.t h
  have hg : F.res x.g = F.res y.g := congrArg TimeType.g h
  rw [raw, raw, ht, hg]

lemma raw_supp (z) (hz : raw F n z ≠ 0) : |z.t| ≤ radius n :=
  k_supp n (by contrapose! hz; simp [raw, hz])

def seed : Seam := Seam.ofCompact (raw F n) ⟨F, raw_level F n⟩
  (fun g ↦ by
    simp only [raw]
    split_ifs
    · exact (by fun_prop : ContDiff ℝ ∞ (fun t ↦ exp (-(t/2)))).mul
        (contDiff_const.mul (k_smooth n))
    · exact contDiff_const)
  ⟨_,raw_supp F n⟩

def A : Profile := (seed F n).toProfile

lemma A_smooth : (A F n).Smooth := (seed F n).smooth
lemma A_supp : (A F n).RadialSupp (radius n) := raw_supp F n

lemma A_good : Good F (A F n) := by
  refine ⟨fun z ↦ ?_, ⟨_,A_supp F n⟩, raw_level F n, (A_smooth F n).bv⟩
  change 0 ≤ raw F n z
  have := k_nonneg n z.t
  unfold raw
  split_ifs <;> positivity

lemma A_bal (z) :
    (A F n).bal z = if F.res z.g = 1 then Fintype.card F.G * k n z.t else 0 := by
  change exp _ * raw F n z = _
  simp [raw, ← mul_assoc, ← exp_add]

private lemma integrate_slot {f : ℝ → ℝ} (hf : Integrable f) (g : F.G) :
    ∫ z : TimeAxis,
      (if F.res z.g = g then Fintype.card F.G * f z.t else 0) = ∫ t, f t := by
  let v (x : F.Time) := if x.g = g then Fintype.card F.G * f x.t else 0
  have hi : Integrable v :=
    ((TimeType.measurePreserving_t.integrable_comp_of_integrable hf).const_mul _).indicator (s := {x | x.g = g})
      (measurableSet_eq_fun (f := TimeType.g) TimeType.measurable_g measurable_const)
  refine (integral_res F hi.1).trans ?_
  rw [TimeType.integral_eq_sum hi, Finset.sum_eq_single g, smul_eq_mul]
  · simp [v, integral_const_mul]
  · intro _ _ hx; simp [v,hx]
  · simp

lemma probability : ∫ z, (A F n).bal z = 1 := by
  simp_rw [A_bal]
  exact (integrate_slot F (k_integrable n) 1).trans (k_mass n)

variable {F}

lemma smooth_signal (hp : Good F p) (g : GQ) :
    (p.convolve (A F n)).signal g =
      convolution (p.signal g) (k n) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext t
  have hi : Integrable (fun s ↦ p.signal g s * k n (t-s)) :=
    (k_compact n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (p.integrable_bal_slice g).locallyIntegrable (k_smooth n).continuous t
  rw [signal, bal_convolve]
  refine Eq.trans ?_ (integrate_slot F hi (F.res g))
  congr 1
  ext z
  simp only [A_bal, TimeType.mul_g, TimeType.inv_g, map_mul, map_inv, inv_mul_eq_one,
    TimeType.mul_t, TimeType.inv_t]
  split_ifs with hz
  · rw [← hp.level.signalDown_res z.g z.t, hz, hp.level.signalDown_res,
      show -z.t + t = t - z.t by ring, signal, mul_left_comm]
  · rw [mul_zero]

lemma smoothed (hp : Good F p) : (p.convolve (A F n)).Smooth := by
  apply Profile.Smooth.of_compact (hp.convolve (A_good F n)).compact
  intro g
  change ContDiff ℝ ∞ ((p.convolve (A F n)).rawFibers g)
  rw [rawFibers_eq, Pi.mul_apply, smooth_signal n hp]
  exact ContDiff.mul (by fun_prop) ((k_compact n).contDiff_convolution_right _
    (p.integrable_bal_slice g).locallyIntegrable (k_smooth n))

/-! ### Spectral multiplier -/

open P1

def phase (y : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ := Complex.exp ((center y - 1/2) * t) * f t

lemma norm_phase (y : ℝ) (f : ℝ → ℝ) (t : ℝ) : ‖phase y f t‖ = ‖f t‖ := by
  simp [phase, Complex.norm_exp]

lemma phase_integrable (y : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (phase y f) :=
  hf.mono (by unfold phase; have := hf.1; fun_prop)
    (ae_of_all _ fun _ ↦ (norm_phase ..).le)

/-- Scalar multiplier at each ordinate. -/
def multiplier (y : ℝ) : ℂ := ∫ t, phase y (k n) t

lemma norm_multiplier (y) : ‖multiplier n y‖ ≤ 1 := by
  rw [← k_mass n]
  exact norm_integral_le_of_norm_le (k_integrable n) (ae_of_all _ fun t ↦ by
    rw [norm_phase, norm_of_nonneg (k_nonneg n _)])

lemma phase_conv (y) (f h : ℝ → ℝ) :
    phase y (convolution f h (ContinuousLinearMap.mul ℝ ℝ) volume) =
      convolution (phase y f) (phase y h) (ContinuousLinearMap.mul ℝ ℂ) volume := by
  ext1 t
  rw [phase, convolution_def, convolution_def, ← integral_complex_ofReal,
    ← integral_const_mul]
  congr 1
  ext1 s
  change _ * (((f s * h (t-s) : ℝ) : ℂ)) = _ * phase y h (t-s)
  unfold phase
  rw [Complex.ofReal_mul, mul_mul_mul_comm _ (f s : ℂ), ← Complex.exp_add,
    ← mul_add]
  simp

lemma fourier_smoothed (hp : Good F p) (r : Irr F.G) (y) :
    (p.convolve (A F n)).fourier F r y = multiplier n y • p.fourier F r y := by
  unfold Profile.fourier P1.fourier fourierC
  rw [← map_smul]
  congr 1
  ext1 g
  let x := (F.liftTime ⟨0,g⟩).g
  change ∫ t, phase y ((p.convolve (A F n)).signal x) t =
    multiplier n y * ∫ t, phase y (p.signal x) t
  have hi : Integrable (p.signal x) := p.integrable_bal_slice x
  rw [smooth_signal n hp x, phase_conv,
    integral_convolution _ (phase_integrable y hi)
      (phase_integrable y (k_integrable n)), mul_comm (multiplier n y)]
  rfl

lemma energy_smoothed (hp : Good F p) :
    (p.convolve (A F n)).energy ≤ p.energy := by
  have hq := hp.convolve (A_good F n)
  rw [hq.level.energy_eq, hp.level.energy_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
  refine (hq.bv.fourier_summable F r).tsum_le_tsum (fun y ↦ ?_) (hp.bv.fourier_summable F r)
  rw [fourier_smoothed n hp, norm_smul]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_multiplier n y)

/-! ### Triple smoothing -/

def polish (F : Level) (n : ℕ) (p : Profile) :=
  ((p.convolve (A F n)).convolve (A F n)).convolve (A F n)

lemma polish_good (hp : Good F p) : Good F (polish F n p) :=
  let ha := A_good F n
  ((hp.convolve ha).convolve ha).convolve ha

lemma polish_supp {R : ℝ} (hp : p.RadialSupp R) :
    (polish F n p).RadialSupp (R+3) :=
  let ha := A_supp F n
  (((hp.convolve ha).convolve ha).convolve ha).mono (by linarith [radius_le n])

lemma polish_energy (hp : Good F p) : (polish F n p).energy ≤ p.energy :=
  let ha := A_good F n
  (energy_smoothed n ((hp.convolve ha).convolve ha)).trans
    ((energy_smoothed n (hp.convolve ha)).trans (energy_smoothed n hp))

private lemma dist_smoothed (hp : Good F p) {g : GQ} {t a b : ℝ}
    (h : ∀ s, dist t s ≤ radius n → dist (p.signal g s) a ≤ b) :
    dist ((p.convolve (A F n)).signal g t) a ≤ b := by
  have hi : Integrable (fun s ↦ p.signal g s * k n (t-s)) :=
    (k_compact n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (p.integrable_bal_slice g).locallyIntegrable (k_smooth n).continuous t
  have hj : Integrable (fun s ↦ k n (t-s)) := (k_integrable n).comp_sub_left t
  have hm (x : ℝ) : (∫ s, x * k n (t-s)) = x := by
    rw [integral_const_mul, integral_sub_left_eq_self, k_mass, mul_one]
  rw [smooth_signal n hp, convolution_def]
  change dist (∫ s, p.signal g s * k n (t-s)) a ≤ b
  rw [dist_eq_norm_sub, ← hm a, ← hm b, ← integral_sub hi (hj.const_mul a)]
  refine norm_integral_le_of_norm_le (hj.const_mul b) (ae_of_all _ fun s ↦ ?_)
  rw [← sub_mul, norm_mul, norm_of_nonneg (k_nonneg n _)]
  by_cases he : k n (t-s) = 0
  · simp [he]
  · exact mul_le_mul_of_nonneg_right (h s (k_supp n he)) (k_nonneg n _)

lemma dist_polish (hp : Good F p) (z : TimeAxis) {a b : ℝ}
    (h : ∀ s, dist s z.t ≤ 3*radius n → dist (p.bal ⟨s,z.g⟩) a ≤ b) :
    dist ((polish F n p).bal z) a ≤ b := by
  have ha := A_good F n
  change dist ((polish F n p).signal z.g z.t) a ≤ b
  refine dist_smoothed n ((hp.convolve ha).convolve ha) fun v hv ↦
    dist_smoothed n (hp.convolve ha) fun u hu ↦
    dist_smoothed n hp fun s hs ↦ h s ?_
  rw [dist_comm]
  linarith [dist_triangle z.t v u, dist_triangle z.t u s]

lemma polish_pointwise (hp : Good F p) :
    ∀ᵐ z, Tendsto (fun n ↦ (polish F n p).bal z) atTop (𝓝 (p.bal z)) := by
  filter_upwards [hp.bv.ae_continuousAt] with z hz
  have hc : ContinuousAt p.bal z := by unfold bal; fun_prop
  have ht : Tendsto (fun s ↦ p.bal ⟨s,z.g⟩) (𝓝 z.t) (𝓝 (p.bal z)) :=
    hc.tendsto.comp ((show Continuous (fun s ↦ (⟨s,z.g⟩ : TimeAxis)) by fun_prop).tendsto _)
  have ht' : Tendsto (fun n ↦ 3*radius n) atTop (𝓝 0) := by
    simpa [radius] using (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_mul 3
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhds_nhds.mp ht _ (half_pos hε)
  filter_upwards [ht'.eventually_lt_const hδ] with n hn
  exact lt_of_le_of_lt (dist_polish n hp z fun s hs ↦ (h (hs.trans_lt hn)).le)
    (half_lt_self hε)

private lemma off (n : ℕ) {R : ℝ} (hs : p.RadialSupp R)
    (z) (hz : z ∉ slab (R+3)) :
    polish F n p z = 0 ∧ p z = 0 :=
  ⟨not_ne_iff.mp (mt (polish_supp n hs z) hz),
    not_ne_iff.mp (mt (hs.mono (show R ≤ R+3 by linarith) z) hz)⟩

lemma polish_signal (hp : Good F p) :
    Tendsto (fun n ↦ ∫ z, dist ((polish F n p).bal z) (p.bal z)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hp.compact
  obtain ⟨C,hC⟩ := p.bounded_bal
  rw [← integral_zero (α := TimeAxis) (μ := volume) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    ((polish F n p).integrable_bal.sub p.integrable_bal).norm.1)
    (integrable_slab (R+3) (C+C)) ?_ ?_
  · intro n
    refine ae_of_all _ fun z ↦ ?_
    rw [norm_of_nonneg dist_nonneg]
    by_cases hz : z ∈ slab (R+3)
    · rw [Set.indicator_of_mem hz]
      exact dist_polish n hp z fun s _ ↦
        (dist_le_norm_add_norm ..).trans (add_le_add (hC _) (hC _))
    · obtain ⟨h1,h2⟩ := off (F := F) n hR z hz
      simp [hz, bal, h1, h2]
  · filter_upwards [polish_pointwise hp] with z hz
    exact tendsto_iff_dist_tendsto_zero.mp hz

lemma polish_profile (hp : Good F p) :
    Tendsto (fun n ↦ ∫ z, |polish F n p z - p z|) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hp.compact
  have ht := (polish_signal hp).const_mul (exp ((R+3)/2))
  rw [mul_zero] at ht
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) ht
  rw [← integral_const_mul]
  refine integral_mono ((polish F n p).integrable.sub p.integrable).norm
    (((polish F n p).integrable_bal.sub p.integrable_bal).norm.const_mul _) (fun z ↦ ?_)
  change |polish F n p z - p z| ≤ _ * |(polish F n p).bal z - p.bal z|
  rw [bal, bal, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc, ← exp_add]
  by_cases hz : z ∈ slab (R+3)
  · apply le_mul_of_one_le_left (abs_nonneg _)
    change |z.t| ≤ R+3 at hz
    exact one_le_exp (by linarith [(abs_le.mp hz).1])
  · obtain ⟨h1,h2⟩ := off (F := F) n hR z hz
    simp [h1,h2]

end Smooth

open Smooth

theorem upper_via_smooth (h : Bounds F P E)
    (triple : ∀ {a b c}, Good F a → a.Smooth → Good F b → b.Smooth → Good F c → c.Smooth →
      E ((a.convolve b).convolve c) = ((a.convolve b).convolve c).energy)
    (hp : Good F p) : E p ≤ p.energy := by
  obtain ⟨R,hR⟩ := hp.compact
  apply le_of_forall_lt_imp_le_of_dense
  intro x hx
  obtain ⟨n,hn⟩ := (h.lsc hp (fun n ↦ polish_good n hp)
    ⟨_,fun n ↦ polish_supp n hR⟩ (polish_profile hp) x hx).exists
  have ha := A_good F n
  have hs := A_smooth F n
  exact hn.trans ((triple (hp.convolve ha) (smoothed n hp) ha hs ha hs).le.trans
    (polish_energy n hp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification
