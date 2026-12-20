module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Moments
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# The distribution of centering shifts has tight squared tails
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Filter Topology MeasureTheory
open scoped NNReal
variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
  {I : Type} [Fintype I] [DecidableEq I]
  (s : Sample C β) (x : I × Fin 2 → ℝ)

def drift : SLaw :=
  ∑ α, (s.weight α).toNNReal • SLaw.dirac ((s.wordG α).quad x)

theorem drift_call (t) :
    (s.drift x).call t = ∑ α, s.weight α * max ((s.wordG α).quad x - t) 0 := by
  simp [drift, Real.coe_toNNReal _ (s.weight_nonneg _)]

theorem drift_square : (s.drift x).Square :=
  SLaw.square_sum.mpr fun _ _ => (SLaw.square_dirac _).smul _

private theorem tail_term {r : ℝ} (hr : 0 < r) (v : ℝ) :
    max (|v| - r) 0 ^ 2 / 2 ≤ v ^ 4 / r ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total |v| r with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), sq, zero_mul, zero_div, zero_mul]
    positivity
  rw [show v ^ 4 = |v| ^ 2 * |v| ^ 2 by rw [sq_abs]; ring]
  refine mul_le_mul ((div_le_self (by positivity) (by norm_num)).trans ?_)
    (pow_le_pow_left₀ hr.le h _) (sq_nonneg _) (sq_nonneg _)
  exact pow_le_pow_left₀ (le_max_right ..) (max_le (sub_le_self _ hr.le) (abs_nonneg _)) _

theorem drift_tail {r : ℝ} (hr : 0 < r) :
    (s.drift x).tailReal r ≤
      (∑ α, s.weight α * (s.wordG α).quad x ^ 4) / r ^ 2 := by
  rw [SLaw.tailReal_eq _ hr.le, drift, SLaw.μ_sum, integral_finsetSum_measure,
    Finset.sum_div]
  · refine Finset.sum_le_sum fun α _ => ?_
    rw [SLaw.μ_smul, integral_smul_nnreal_measure, SLaw.μ_dirac, integral_dirac,
      NNReal.smul_def, Real.coe_toNNReal _ (s.weight_nonneg α), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tail_term hr _) (s.weight_nonneg α)
  · intro α _
    exact ((SLaw.square_dirac _).smul _).tailReal_int hr.le

variable [C.Rectangle] [C.Linear KB] {s}

theorem Valid.drift_mass (h : s.Valid) : (s.drift x).mass = 1 := by
  simpa [drift, Real.coe_toNNReal _ (s.weight_nonneg _)] using h.weight_total (I := I)

theorem Valid.drift_moment (h : s.Valid) : (s.drift x).moment = 0 := by
  simpa [drift, Real.coe_toNNReal _ (s.weight_nonneg _), ← β.sq_dot] using
    congrArg (β.sq x).dot h.weight_wordG

theorem ValidSeq.drift_ui [Nonempty I]
    {u : Ultrafilter ℕ} {S : Finset TBin} {s : ℕ → Sample C β}
    (h : ValidSeq u S s) :
    SLaw.UI2 (fun i => (s i).drift x) u := by
  refine SLaw.UI2.mk ⟨1, Eventually.of_forall fun i => ((h.valid i).drift_mass x).le⟩
    (Eventually.of_forall fun i => (s i).drift_square x) (fun ε hε => ?_)
  obtain ⟨B,hB⟩ := h.fourth_word x
  have t : Tendsto (fun r : ℝ => B / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (t.eventually (gt_mem_nhds hε))).exists
  exact ⟨r,hr.le,hB.mono fun i hi => ((s i).drift_tail x hr).trans
    ((div_le_div_of_nonneg_right hi (sq_nonneg _)).trans he.le)⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Sample
