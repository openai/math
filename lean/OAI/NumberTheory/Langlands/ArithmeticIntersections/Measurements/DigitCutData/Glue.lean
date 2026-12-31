module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Idem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Digit local glue law

First through one digit, using the untilt glue axiom and scaling by
a sufficiently negative power of Frobenius. Then through more digits
by rectangularity and induction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitCutData

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts
variable [DigitRing.Laws p A] [S.CutsLaws]

lemma glue_small {c : Cell E} (hc : ¬ c.IsCentral) (x : R)
    {b : ℝ} (hb : b ≤ Real.log p)
    (h : ∀ᵐ q : E ∂volume, q ∈ c → ENNReal.ofReal b ≤ S.digitProfile 1 x q) :
    ENNReal.ofReal b ≤ depth 1 ((P).proj c x) := by
  refine ofReal_le_by_lt fun a ap ab => ?_
  have ha := ab.le.trans hb
  have ha' : a ≤ (1 : ℕ) * Real.log p := by simpa
  refine depth_gain 1 ha' ?_ ?_
  · rw [S.theta_proj]
    apply S.glue hc
    filter_upwards [h] with q hq hqc
    obtain ⟨d,hd,hdep⟩ := S.lt_digitProfile_iff.mp (ofReal_lt_by_le ap.le ab (hq hqc))
    exact ⟨d, hd, by rw [← S.theta_proj]; exact grade_theta 1 ha' hdep.le⟩
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ha)]
    exact bot_le

lemma glue_first {c : Cell E} (hc : ¬ c.IsCentral) (x : R)
    {b : ℝ}
    (h : ∀ᵐ q : E ∂volume, q ∈ c → ENNReal.ofReal b ≤ S.digitProfile 1 x q) :
    ENNReal.ofReal b ≤ depth 1 ((P).proj c x) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i, hi⟩ := exists_smaller_zpow_mul (a := b) hp (Real.log_pos hp)
  have hs : 0 < (p : ℝ) ^ i := zpow_pos (zero_lt_one.trans hp) _
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,
    ← depth_phi_zpow, ← S.digitProj_phi_zpow, ← ENNReal.ofReal_mul hs.le]
  apply S.glue_small (by simpa) _ hi.le
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne')).ae h]
    with q hq hqc
  have ht := (S.ofReal_le_digitProfile_phi_zpow i _ _ _).mpr (hq (Cell.mem_dilate.mp hqc))
  rwa [smul_inv_smul₀ hs.ne'] at ht

lemma glue_rect {c : Cell E} (hc : ¬ c.IsCentral) {r : ℚ} {k : ℕ} (x : R)
    (h : ∀ᵐ q : E ∂volume, q ∈ c →
      ENNReal.ofReal (r * Real.log p) ≤ S.digitProfile k x q) :
    ENNReal.ofReal (r * Real.log p) ≤ depth k ((P).proj c x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have first : ENNReal.ofReal (r * Real.log p) ≤ depth 1 ((P).proj c x) := by
      apply S.glue_first hc
      filter_upwards [h] with q hq hqc
      exact (hq hqc).trans (S.digitProfile_anti (by omega) ..)
    obtain ⟨y,z,hz⟩ := clear_bracket first
    have ihz : ENNReal.ofReal (r * Real.log p) ≤ depth k ((P).proj c z) := by
      apply ih
      filter_upwards [h] with q hq hqc
      rw [← S.digitProfile_p_mul, eq_sub_of_add_eq' hz.symm]
      refine (le_min ((hq hqc).trans (S.digitProfile_le_proj ..)) ?_).trans (S.digitProfile_sub ..)
      exact (bracket_bound _ r y).trans (S.depth_le_digitProfile_self ..)
    rw [← ((P).on_proj c x).proj_eq, hz, map_add, S.digitProj_smul,
      ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [← depth_p_mul] at ihz
    exact (le_min (bracket_bound ..) ihz).trans (depth_add ..)

theorem prove_local : S.LocalLaws where
  digit_glue {k x c b} h h₀ := by
    refine depth_order p (fun r hb => ?_)
    have aux {e : Cell E} (he : e ≤ c) (he₀ : ¬ e.IsCentral) :
        ENNReal.ofReal (r * Real.log p) ≤ depth k ((P).proj e x) := by
      apply S.glue_rect he₀
      filter_upwards [h] with q hq hqe
      exact hb.le.trans (hq (he hqe))
    by_cases hc : c.IsCentral
    · obtain ⟨d,hd,hdep⟩ := S.lt_digitProfile_iff.mp (hb.trans_le (h₀ hc))
      obtain ⟨s,hs,hsd⟩ := c.exists_isSubdivision_decide {d}
      rw [← (P).sum_proj hs]
      refine le_depth_sum _ (fun e he => ?_)
      rcases hsd e he d (Finset.mem_singleton_self _) with hi | hi
      · exact hdep.le.trans (S.depth_digitProj_mono k hi x)
      · exact aux (hs.le e he) (fun he => Cell.disjoint_iff_notMem.mp hi he hd)
    · exact aux le_rfl hc

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
