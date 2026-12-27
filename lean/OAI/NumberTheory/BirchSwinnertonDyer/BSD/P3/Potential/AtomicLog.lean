module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient

/-! # Meromorphic functions as potentials -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {z : ℂ} {F : ℂ → ℂ} {s : Set ℂ}

lemma atomicAt_log_norm_all (hF : MeromorphicAt F z) :
    AtomicAt (fun w => log ‖F w‖) z ∧
      residue (fun w => log ‖F w‖) z = (meromorphicOrderAt F z).untop₀ ∧
      regular (fun w => log ‖F w‖) z = log ‖meromorphicTrailingCoeffAt F z‖ := by
  by_cases ht : meromorphicOrderAt F z = ⊤
  · rw [ht, MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top ht, norm_zero, log_zero]
    simpa only [WithTop.untop₀_top, Int.cast_zero] using
      (AtomicAt.of_harmonic_eq (f := fun w => log ‖F w‖) (z := z)
        (harmonicAt_const 0) (by
          apply Eventually.filter_mono (nhds_ae_le_nhdsNE z)
          filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with w hw
          simp [hw]))
  obtain ⟨g, hg, hz, he⟩ := (meromorphicOrderAt_ne_top_iff hF).mp ht
  rw [hg.meromorphicTrailingCoeffAt_of_eq_nhdsNE he]
  apply AtomicAt.of_model (hg.harmonicAt_log_norm hz)
  apply Eventually.filter_mono (nhds_ae_le_nhdsNE z)
  filter_upwards [self_mem_nhdsWithin, he,
    (hg.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds] with w hw he hne
  rw [he, smul_eq_mul, norm_mul, norm_zpow, log_mul
    (zpow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))) (norm_ne_zero_iff.mpr hne),
    log_zpow]

lemma atomicAt_log_norm (hF : MeromorphicAt F z) :
    AtomicAt (fun w => log ‖F w‖) z :=
  (atomicAt_log_norm_all hF).1

lemma atomicOn_log_norm (hF : MeromorphicOn F s) :
    AtomicOn (fun w => log ‖F w‖) s :=
  fun z hz => atomicAt_log_norm (hF z hz)

lemma residue_log_norm (hF : MeromorphicAt F z) :
    residue (fun w => log ‖F w‖) z = (meromorphicOrderAt F z).untop₀ :=
  (atomicAt_log_norm_all hF).2.1

lemma regular_log_norm (hF : MeromorphicAt F z) :
    regular (fun w => log ‖F w‖) z = log ‖meromorphicTrailingCoeffAt F z‖ :=
  (atomicAt_log_norm_all hF).2.2

lemma residue_log_norm_of_ne (hF : AnalyticAt ℂ F z) (hz : F z ≠ 0) :
    residue (fun w => log ‖F w‖) z = 0 :=
  (AtomicAt.of_harmonic_eq (hF.harmonicAt_log_norm hz) EventuallyEq.rfl).2.1

lemma regular_log_norm_of_ne (hF : AnalyticAt ℂ F z) (hz : F z ≠ 0) :
    regular (fun w => log ‖F w‖) z = log ‖F z‖ :=
  (AtomicAt.of_harmonic_eq (hF.harmonicAt_log_norm hz) EventuallyEq.rfl).2.2

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
