module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Samples
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Stairs

/-!
# Exponential rates at principal stations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

lemma Space.Spec.chi_norm {S : Space n} (a : S.Spec) {Q : ℝ} (pos : 0 < Q)
    (k : Lag n) :
    ‖a.chi (-k)‖ = Real.exp (-(work k (a.weight Q) * Q)) := by
  unfold chi work dot
  rw [norm_prod, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_zpow, ← Real.exp_log (zpow_pos (norm_pos_iff.mpr (a.ne i)) _), Real.log_zpow]
  congr 1
  simp [weight]
  field_simp

private lemma phase_mul (z w) : phase (z * w) = phase z * phase w := by
  simp [phase, div_mul_div_comm]

private lemma phase_chi {S : Space n} (a : S.Spec) (k : Lag n) :
    phase (a.chi (-k)) = ∏ i, (phase (a i) ^ k i)⁻¹ := by
  simp [Space.Spec.chi, phase, div_zpow, norm_prod, Finset.prod_div_distrib]
  ring

namespace Trial

variable (t : Trial n) (a : t.X.Spec) (b : t.Y.Spec)

def weightSum := a.weight t.Q + b.weight t.P

lemma rate_norm (s) :
    ‖t.rate a b s‖ =
    Real.exp (-dot (t.time s) (t.weightSum a b) + dot (t.δ s) (a.weight t.Q)) := by
  rw [rate, norm_mul, a.chi_norm t.Q_pos, b.chi_norm t.P_pos, ← Real.exp_add]
  congr 1
  unfold work dot
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [time, δ, weightSum, Pi.add_apply]
  ring

variable {t} {a : t.X.Spec} {b : t.Y.Spec} {L : Filter (Stop n)}

namespace Returns

variable (ret : t.Returns L)

include ret

private lemma error (x : Weight n) :
    Tendsto (fun s => dot (t.δ s) x) L (𝓝 0) := by
  simpa [dot] using tendsto_finsetSum Finset.univ (fun i _ => (ret.close i).mul_const (x i))

lemma rising (h : Up (t.weightSum a b)) :
    Tendsto (t.rate a b) L (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [rate_norm]
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp (h.grows ret.sep)).atBot_add (ret.error _))

lemma falling (h : Up (-(t.weightSum a b))) :
    Tendsto (fun s => (t.rate a b s)⁻¹) L (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, rate_norm, ← Real.exp_neg]
  have grows : Tendsto (fun s => -dot (t.time s) (t.weightSum a b)) L atTop := by
    simpa [dot] using h.grows ret.sep
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (grows.atTop_add (ret.error _)))

lemma matched (h : t.weightSum a b = 0) :
    Tendsto (fun s => (t.rate a b s)⁻¹) L (𝓝 1) := by
  suffices r : Tendsto (t.rate a b) L (𝓝 1) by simpa using r.inv₀ one_ne_zero
  have p : Tendsto (fun s => phase (t.rate a b s)) L (𝓝 1) := by
    simp_rw [rate, phase_mul, phase_chi]
    simpa using
      (tendsto_finsetProd Finset.univ (fun i _ => (ret.phase_l a i).inv₀ one_ne_zero)).mul
      (tendsto_finsetProd Finset.univ (fun i _ => (ret.phase_k b i).inv₀ one_ne_zero))
  have d : Tendsto (fun s => ‖t.rate a b s‖) L (𝓝 1) := by
    simp_rw [rate_norm, h]
    simpa [dot] using (ret.error (a.weight t.Q)).rexp
  simpa [phase, div_mul_cancel₀, rate_ne] using p.mul d.ofReal

end Returns

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
