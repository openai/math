module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Prism.Sends.PrismCue

/-! Cue inequalities in the arithmetic prisms. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Place

variable {R : Arith} [LengthComplete R.G] {v : R.Place}
    (s : Specialization v) [s.Good] (A : Row R.B) {a b : ℝ}

private lemma gap_sys [LMS.CompletionTheory.{0}] (h : a ≤ b) (x y : A.bdl.Cut) :
    gap ((s.prismSystem A).strip a b x) ((s.prismSystem A).strip a b y) =
      gap (s.sp a b A.bdl x) (s.sp a b A.bdl y) / v.weight := by
  rw [Weight.gap_eq_mul, show A.dimPos.val = A.dim from rfl,
    strip_prismSystem _ _ h, strip_prismSystem _ _ h, Lat.gap_pt,
    mul_div_cancel₀ _ A.dim_ne_zero, gap, strip, strip, ← grow_inf, rank_grow, rank_grow,
    add_sub_add_left_eq_sub, Place.len, Place.len, ← sub_div, gap, rk_sb, rk_sb]

private lemma gap_eval [LMS.RevalueAPI.{0}] [EvalRank]
    (e : v.Eval) (h : a ≤ b) (x y : A.bdl.Cut) :
    gap ((s.prismEval e A).strip a b x) ((s.prismEval e A).strip a b y) =
      e.gap (s.sp a b A.bdl x) (s.sp a b A.bdl y) := by
  rw [Weight.gap_eq_mul, show A.dimPos.val = A.dim from rfl,
    strip_prismEval _ _ _ h, strip_prismEval _ _ _ h, gap,
    ← e.pt_inf, e.rank_pt, e.rank_pt, ← sub_div, mul_div_cancel₀ _ A.dim_ne_zero,
    strip, strip, ← grow_inf, e.value_grow, e.value_grow, add_sub_add_left_eq_sub]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Arith EN

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good]

private theorem sends_sun (t : PosReal) (v : R.Place) {A} (x : State N.gen A) (T : ℝ) :
    (v.canSpec.prismSystem (G.row t A)).Sends ((G.flag t x).toScore.scale T)
      ⟨G.loc t v (N.sun v (dilate T x))⟩ := by
  have := G.blue
  rw [← show (G.flag t (dilate T x)).toScore = (G.flag t x).toScore.scale T from by
    rw [G.flag_dilate, Score2.dilate_eq]; rfl, ← G.solar]
  exact v.canSpec.sends_app _

private theorem cuesAt_pf : G.CuesAt := by
  intro v t A x y s r T a b hr ht h
  have := BTMetric.rankCC (v.Total (G.row t A))
  dsimp only
  rw [← v.canSpec.gap_sys _ (by nlinarith : a ≤ b)]
  refine ((G.sends_sun t v x T).cue_scale (G.sends_sun t v y T) s hr ht h).trans ?_
  rw [Weight.gap_eq_mul, show (G.row t A).dimPos.val = 1 from G.dim .., one_mul]
  refine (BTMetric.gap_le_dist ..).trans ?_
  rw [LMS.mass, Real.sqrt_one, one_mul, (G.loc t v).dist_eq]

variable [evalRank : EvalRank]
include evalRank

private theorem sends_eval (t : PosReal) {v : R.Place} (e : v.Eval) {A} (x : State N.gen A) (T : ℝ) :
    (v.canSpec.prismEval e (G.row t A)).Sends ((G.flag t x).toScore.scale T)
      ⟨G.fiber t e (N.fiberSun e (dilate T x))⟩ := by
  have := G.blue
  rw [← show (G.flag t (dilate T x)).toScore = (G.flag t x).toScore.scale T from by
    rw [G.flag_dilate, Score2.dilate_eq]; rfl, ← Sky.Good.eval_sun,
    ← G.eval _ _ _ (Sky.Good.reg_sun ..), ← G.solar]
  change (v.canSpec.prismEval ..).Sends _ ⟨v.sections.rep (v.canSpec.app _) e⟩
  rw [v.canSpec.rep_app]
  exact v.canSpec.sends_evalApp e _

private theorem cues_pf : G.Cues := by
  intro v e t A x y s r T a b hr ht h
  have := BTMetric.rankCC (e.Total (G.row t A))
  dsimp only
  rw [← v.canSpec.gap_eval _ e (by nlinarith : a ≤ b)]
  refine ((G.sends_eval t e x T).cue_scale (G.sends_eval t e y T) s hr ht h).trans ?_
  rw [Weight.gap_eq_mul, show (G.row t A).dimPos.val = 1 from G.dim .., one_mul]
  refine (BTMetric.gap_le_dist ..).trans ?_
  rw [LMS.mass, Real.sqrt_one, one_mul, (G.fiber t e).dist_eq]

omit [HaveSun] in
public theorem cueAPI : CueAPI where
  cues G _ := cues_pf G
  cuesAt := cuesAt_pf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
