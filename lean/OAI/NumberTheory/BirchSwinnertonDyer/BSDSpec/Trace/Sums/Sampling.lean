module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Complex (I)
open scoped RealInnerProductSpace

section
variable {g h : ℝ → ℂ}

private lemma point (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ x, HasDerivAt g (h x) x)
    {a b t K : ℝ} (hK : 0 < K) (hw : 1/K ≤ b-a) (ht : t ∈ Icc a b) :
    ‖g t‖^2 ≤ K * (∫ x in Ioc a b, ‖g x‖^2) +
      2 * (∫ x in Ioc a b, ‖g x‖ * ‖h x‖) := by
  let M := 2 * (∫ x in Ioc a b, ‖g x‖ * ‖h x‖)
  have he (y) (hy : y ∈ Ioc a b) : ‖g t‖^2 - ‖g y‖^2 ≤ M := by
    have c : Continuous (fun x => 2 * ⟪g x, h x⟫) := by fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd x).norm_sq) (c.intervalIntegrable _ _)]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    have hsub : uIoc y t ⊆ Ioc a b :=
      Ioc_subset_Ioc (le_min hy.1.le ht.1) (max_le hy.2 ht.2)
    apply (setIntegral_mono_set (c.norm.integrableOn_Ioc)
      (.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans
    unfold M
    rw [← integral_const_mul]
    apply integral_mono (c.norm.integrableOn_Ioc)
      ((continuous_const.mul (hg.norm.mul hh.norm)).integrableOn_Ioc)
    intro x
    change ‖2 * ⟪g x, h x⟫‖ ≤ 2 * _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact abs_real_inner_le_norm _ _
  apply sub_le_iff_le_add.mp
  by_cases hp : ‖g t‖^2 ≤ M
  · exact (sub_nonpos.mpr hp).trans (by positivity)
  change ‖g t‖^2 - M ≤ _
  rw [mul_comm, ← div_le_iff₀ hK]
  calc
    _ = (1/K) * (‖g t‖^2 - M) := by ring
    _ ≤ volume.real (Ioc a b) * (‖g t‖^2 - M) :=
        mul_le_mul_of_nonneg_right (by rw [volume_real_Ioc]; exact le_max_of_le_left hw)
          (by linarith)
    _ ≤ _ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _)
        ((hg.norm.pow 2).integrableOn_Ioc) measurableSet_Ioc
        (fun x hx => by linarith [he x hx])

variable {ι : Type*} [Fintype ι] {a b t : ι → ℝ} {K : ℝ}

lemma sample_sobolev (hg : Continuous g) (hh : Continuous h)
    (hmg : MemLp g 2 volume) (hmh : MemLp h 2 volume)
    (hd : ∀ x, HasDerivAt g (h x) x) (hK : 0 < K)
    (ha : Apart a b) (hw : ∀ i, 1/K ≤ b i - a i)
    (ht : ∀ i, t i ∈ Icc (a i) (b i)) :
    ∑ i, ‖g (t i)‖^2 ≤ K * l2 g ^ 2 + 2 * (l2 g * l2 h) := by
  apply (Finset.sum_le_sum (fun i _ => point hg hh hd hK (hw i) (ht i))).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l2_sq]
  gcongr
  · exact ha.sum_integral_le (l2_integrable hmg) (fun _ => sq_nonneg _)
  · exact (ha.sum_integral_le (hmg.norm.integrable_mul hmh.norm)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (l2_cs hmg hmh)

lemma sample_hat_sq {m D : ℝ} (hg : Short g)
    (hD : 0 ≤ D) (hs : ∀ x ∈ Function.support g, |x - m| ≤ D)
    (hK : 0 < K) (ha : Apart a b) (hw : ∀ i, 1/K ≤ b i - a i)
    (ht : ∀ i, t i ∈ Icc (a i) (b i)) :
    ∑ i, ‖hat g (t i)‖^2 ≤ 25 * (K+D) * l2 g ^ 2 := by
  let u := fun x => g (x+m)
  let v := fun x => u x * (-I * x)
  have hu : Short u := hg.add_right m
  have hv : Short v := hu.mul (by fun_prop)
  have hn : 0 ≤ l2 g := l2_nonneg
  have h1 : l2 (hat u) ≤ 3 * l2 g := by
    simpa only [u, l2_add_right] using hu.hat_l2_le
  have h2 : l2 (hat v) ≤ 3 * (D * l2 g) := by
    apply hv.hat_l2_le.trans
    gcongr
    rw [← l2_add_right g m]
    apply l2_le_mul hD hu.mem
    refine .of_forall fun x => ?_
    unfold v u
    by_cases hx : g (x+m) = 0
    · simp [hx]
    rw [norm_mul, mul_comm]
    gcongr
    simpa using hs (x+m) hx
  have he (i) : ‖hat u (t i)‖ = ‖hat g (t i)‖ := by
    unfold u
    rw [hat_add_right, norm_mul, norm_phase, one_mul]
  simp_rw [← he]
  apply (sample_sobolev hu.hat_contDiff.continuous hv.hat_contDiff.continuous
    hu.hat_mem hv.hat_mem hu.hasDerivAt_hat hK ha hw ht).trans
  have hnu : 0 ≤ l2 (hat u) := l2_nonneg
  have hnv : 0 ≤ l2 (hat v) := l2_nonneg
  calc
    _ ≤ K * (3*l2 g)^2 + 2 * ((3*l2 g)*(3*(D*l2 g))) := by gcongr
    _ = (9*K+18*D) * l2 g ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

lemma sample_hat {m D : ℝ} (hg : Short g)
    (hD : 0 ≤ D) (hs : ∀ x ∈ Function.support g, |x - m| ≤ D)
    (hK : 0 < K) (ha : Apart a b) (hw : ∀ i, 1/K ≤ b i - a i)
    (ht : ∀ i, t i ∈ Icc (a i) (b i)) :
    √(∑ i, ‖hat g (t i)‖^2) ≤ 5 * √(K+D) * l2 g := by
  have hn : 0 ≤ l2 g := l2_nonneg
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  rw [show (5:ℝ)^2 = 25 by norm_num]
  exact sample_hat_sq hg hD hs hK ha hw ht

end

/-- Finitely many atoms minus a density. A local part of the discrepancy. -/
structure WindowSum where
  u : Finset ℕ
  t : u → ℝ
  a : u → ℂ
  density : ℝ → ℂ
  short : Short density

namespace WindowSum

variable (w : WindowSum)

def run (ψ : ℝ → ℂ) : ℂ :=
  ∑ i, w.a i * ψ (w.t i) - ∫ x, w.density x * ψ x

def FT (ξ : ℝ) : ℂ := w.run (fun x => phase x ξ)

lemma FT_eq (ξ : ℝ) :
    w.FT ξ = ∑ i, w.a i * phase (w.t i) ξ - hat w.density ξ := rfl

lemma FT_cont : Continuous w.FT :=
  (continuous_finsetSum _ (fun _ _ => continuous_const.mul (by unfold phase; fun_prop))).sub
    w.short.hat_contDiff.continuous

lemma FT_bound : ∃ C, ∀ ξ, ‖w.FT ξ‖ ≤ C := by
  refine ⟨(∑ i, ‖w.a i‖) + ∫ x, ‖w.density x‖, fun ξ => ?_⟩
  rw [FT_eq]
  apply (norm_sub_le ..).trans
  exact add_le_add (norm_sum_le_of_le _ fun _ _ => by simp [norm_phase]) (hat_le ..)

lemma integrable_FT {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => g ξ * w.FT ξ) := by
  obtain ⟨C, hC⟩ := w.FT_bound
  exact hg.mul_bdd w.FT_cont.aestronglyMeasurable (.of_forall hC)

lemma run_hat {g : ℝ → ℂ} (hg : Integrable g) :
    w.run (hat g) = ∫ ξ, g ξ * w.FT ξ := by
  have hi (i) : Integrable (fun ξ => g ξ * (w.a i * phase (w.t i) ξ)) :=
    hg.mul_bdd (by unfold phase; fun_prop)
      (.of_forall (fun ξ => by simp [norm_phase]) : ∀ᵐ ξ ∂volume, _ ≤ ‖w.a i‖)
  rw [run, hat_flip w.short.integrable hg]
  simp_rw [FT_eq, mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hi i))
    (hg.mul_bdd w.short.hat_contDiff.continuous.aestronglyMeasurable
      (.of_forall (hat_le _))), integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hat, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [phase_comm, mul_left_comm]

structure Limited (N W : ℝ) : Prop where
  pos : 0 < N
  nonneg : 0 ≤ W
  card : (w.u.card : ℝ) ≤ N
  apart : Apart w.t (fun i => w.t i + 1/N)
  atom : ∀ i, ‖w.a i‖ ≤ W/N
  sup : ∀ x, ‖w.density x‖ ≤ W
  mass : (∫ x, ‖w.density x‖) ≤ W

variable {w} {N W Y : ℝ}

lemma Limited.mono (h : w.Limited N W) {V : ℝ} (hle : W ≤ V) : w.Limited N V :=
  ⟨h.pos, h.nonneg.trans hle, h.card, h.apart,
    fun i => (h.atom i).trans (by gcongr; exact h.pos.le),
    fun x => (h.sup x).trans hle, h.mass.trans hle⟩

lemma Limited.sum_atom (h : w.Limited N W) : ∑ i, ‖w.a i‖ ≤ W := by
  have hn := h.pos
  have hw := h.nonneg
  apply (Finset.sum_le_sum (fun i _ => h.atom i)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← mul_div_assoc, div_le_iff₀ hn, mul_comm W]
  gcongr
  exact h.card

lemma Limited.density_l2 (h : w.Limited N W) : l2 w.density ≤ W := by
  apply le_of_sq_le_sq _ h.nonneg
  rw [l2_sq, pow_two]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.mass h.nonneg)
  rw [← integral_const_mul]
  refine integral_mono (l2_integrable w.short.mem) (w.short.integrable.norm.const_mul _) ?_
  exact fun x => by simpa [sq] using mul_le_mul_of_nonneg_right (h.sup x) (norm_nonneg _)

lemma Limited.sample (h : w.Limited N W) (hY : 0 ≤ Y) {g : ℝ → ℂ}
    (hg : Short g) (hs : ∀ x ∈ Function.support g, |x| ≤ 2*Y) :
    ‖w.run (hat g)‖ ≤ (20 * W * √(1+Y/N)) * l2 g := by
  have hn := h.pos
  have hw := h.nonneg
  have hl : 0 ≤ l2 g := l2_nonneg
  have hatom : ∑ i, ‖w.a i‖^2 ≤ W/N * W := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.sum_atom (by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [sq]
    gcongr
    exact h.atom i
  rw [run, show (20:ℝ) = 10+10 by norm_num, add_mul, add_mul, add_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    simp_rw [norm_mul]
    apply le_of_sq_le_sq _ (by positivity)
    apply (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
    have hm : ∑ i, ‖hat g (w.t i)‖^2 ≤ 25 * (N + 2*Y) * l2 g ^ 2 :=
      sample_hat_sq (m := 0) hg (by positivity) (by simpa) hn h.apart (fun _ => by simp)
        (fun _ => ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
    apply (mul_le_mul hatom hm (by positivity) (by positivity)).trans
    rw [mul_pow (_ * √_), mul_pow _ (√_), sq_sqrt (by positivity)]
    calc
      _ = (10 * W)^2 * (1/4 + Y/N/2) * l2 g ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr 2; linarith [div_nonneg hY hn.le]
  · apply (l2_cs_int w.short.mem hg.hat_mem).trans
    apply (mul_le_mul h.density_l2 hg.hat_l2_le l2_nonneg hw).trans
    have hz : 1 ≤ √(1+Y/N) := (one_le_sqrt).mpr (le_add_of_nonneg_right (by positivity))
    calc
      _ = 3 * W * 1 * l2 g := by ring
      _ ≤ _ := by gcongr; norm_num

end WindowSum

lemma l2_dual {s : Set ℝ} {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : Continuous f)
    (test : ∀ g : ℝ → ℂ, Continuous g →
      ‖∫ x in s, g x * f x‖ ≤ C * l2 g (volume.restrict s)) :
    l2 f (volume.restrict s) ≤ C := by
  let g := fun x => (starRingEnd ℂ) (f x)
  have h := test g (by unfold g; fun_prop)
  have he : l2 g (volume.restrict s) = l2 f (volume.restrict s) := by simp [g, l2]
  have hfg (x) : g x * f x = ↑(‖f x‖^2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [he, hfg, integral_complex_ofReal, ← l2_sq, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith

namespace WindowSum

lemma run_hat_set (w : WindowSum) {s : Set ℝ} (hs : IsCompact s)
    {g : ℝ → ℂ} (hg : Continuous g) :
    w.run (hat (s.indicator g)) = ∫ ξ in s, g ξ * w.FT ξ := by
  rw [w.run_hat (Short.of_cont_indicator hg hs).integrable, ← integral_indicator hs.measurableSet]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hξ : ξ ∈ s <;> simp [hξ]

lemma Limited.zone {w : WindowSum} {N W Y : ℝ} (h : w.Limited N W) (hY : 0 ≤ Y)
    {s : Set ℝ} (hs : Zone Y s) :
    l2 w.FT (volume.restrict s) ≤ 20 * W * √(1+Y/N) := by
  have hw := h.nonneg
  apply l2_dual (by positivity) w.FT_cont
  intro g hg
  rw [← w.run_hat_set hs.compact hg, ← l2_indicator hs.meas]
  apply h.sample hY (Short.of_cont_indicator hg hs.compact)
  intro x hx
  exact hs.abs_le (by by_contra hn; exact hx (indicator_of_notMem hn _))

end WindowSum

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
