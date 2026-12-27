module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Cut Real

variable {ι : Type} {q : ι → ℕ} {t : ι → ℕ → ℂ} {m : ℂ → ℝ}

lemma Radio.taut (h : Radio q t m) : Taut m 2 := by
  obtain ⟨C,hC,r⟩ := h.disk
  refine ⟨by norm_num,le_rfl,C*5^2,by positivity,fun N hN j s b d => ?_⟩
  have h0 := zero_lt_one.trans_le hN
  obtain e | ⟨z,hz⟩ := s.eq_empty_or_nonempty
  · rw [e, Finset.sum_empty]; positivity
  rw [mul_assoc, Real.rpow_two, ← mul_pow]
  apply r z.im
  · have u : 2 + |z.im| ≤ 3 * exp (2*N) := by
      linarith [(b z hz).2, add_one_le_exp (2*N)]
    have v := log_le_log (by positivity) u
    rw [log_mul (by positivity) (by positivity), log_exp] at v
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  · intro w hw
    have e : |w.im-z.im| ≤ N := by
      simpa [show (2:ℝ)-1=1 by norm_num] using d w hw z hz
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa using show |w.re| + |w.im-z.im| ≤ 5*(N+j) by linarith [(b w hw).1.2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
