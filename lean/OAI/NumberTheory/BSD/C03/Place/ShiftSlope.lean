module
public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-! # Slopes under shifts -/

public section
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) (t : ℝ) (B : A.Bundle) (s : ℝ)

theorem D_tw : (v.tw t B).D = B.D.shift (v.n * t) := by
  symm
  refine Degree.ext _ _ (fun X => (v.good_tw t B X).symm) fun X h => ?_
  rw [B.D.d_shift (show B.D.reg X from h)]
  exact (v.price_tw t B h).symm


theorem law_tw : (v.tw t B).law = B.law.shift (v.n * t) := by
  rw [Bundle.law, D_tw]
  exact B.closed_D.law_shift _

theorem call_tw : (v.tw t B).call s = B.call (s - v.n * t) := by
  rw [Bundle.call, D_tw]
  exact B.D.call_shift _ _

theorem put_tw : (v.tw t B).put s = B.put (s - v.n * t) := by
  rw [Bundle.put, D_tw]
  exact B.D.put_shift _ _

theorem strict_tw : (v.tw t B).strict s = B.strict (s - v.n * t) := by
  rw [Bundle.strict, D_tw]
  exact B.D.strict_shift _ _

theorem weak_tw : (v.tw t B).weak s = B.weak (s - v.n * t) := by
  rw [Bundle.weak, D_tw]
  exact B.D.weak_shift _ _

theorem slopesLE_tw : (v.tw t B).SlopesLE s ↔ B.SlopesLE (s - v.n * t) := by
  simp only [Bundle.SlopesLE, call_tw]

theorem slopesGE_tw : (v.tw t B).SlopesGE s ↔ B.SlopesGE (s - v.n * t) := by
  simp only [Bundle.SlopesGE, put_tw]

theorem semistable_tw : (v.tw t B).Semistable s ↔ B.Semistable (s - v.n * t) := by
  simp only [Bundle.semistable_iff_slopes, slopesLE_tw, slopesGE_tw]

theorem neutral_tw : (v.tw t B).Neutral ↔ B.Semistable (-(v.n * t)) := by
  rw [Bundle.Neutral, semistable_tw, zero_sub]

theorem neutral_tw_neg_div : (v.tw (-s / v.n) B).Neutral ↔ B.Semistable s := by
  rw [neutral_tw, mul_comm, div_mul_cancel₀ _ v.n_pos.ne', neg_neg]

end OAI.NumberTheory.BSD.AC.BarePlace
