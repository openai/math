module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.SingShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Elementary flags in bath pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Arith MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


namespace Gen

open CategoryTheory.Langlands Probability.Langlands

variable {R : Arith} [Compatible R]

/-- Unshifted. -/
abbrev raw (X : R.Bundle) (c : ℝ≥0) : Score X.Cut :=
  X.hn.scale c

lemma raw_bounded {X : R.Bundle} (hx : X.BoundedSlopes) (c : ℝ≥0) :
    (raw X c).Bounded :=
  (Bundle.boundedSlopes_iff_bounded.mp hx).scale _

lemma flag_bounded {X : R.Bundle} (hx : X.BoundedSlopes) (c : ℝ≥0) (s : ℝ) :
    (flag X c s).Bounded :=
  (raw_bounded hx c).addConst _

lemma tensor_bounded {X Y : R.G} {F : Score (Sb X)} {G : Score (Sb Y)}
    (hf : F.Bounded) (hg : G.Bounded) : (F.tensor G).Bounded :=
  hf.tensor _ hg

lemma flag_one (c : ℝ≥0) : flag R.unit c 0 = 0 := by
  rw [flag, Bundle.hn_eq_zero.mpr (neutral_unit _), Score.zero_scale, Score.addConst_zero]

lemma flag_pair (X Y : R.Bundle) (c : ℝ≥0) (s t : ℝ) :
    (flag X c s).tensor (flag Y c t) = flag (X.tensor Y) c (s+t) := by
  rw [flag, flag, flag, Score.tensor, IndepPair.tensor_addConst_right,
    IndepPair.tensor_addConst_left, Score.addConst_addConst, IndepPair.tensor_scale,
    Bundle.hn_tensor]

lemma flag_cost {X Y : R.Bundle} {f} (hf : X.Integral Y f) (c : ℝ≥0) (s : ℝ) :
    f.ScoreCost (flag X c s) (flag Y c s) 0 := by
  have h : f.ScoreCost X.hn Y.hn 0 := fun z => by rw [sub_zero]; exact hf.hn z
  rw [flag, flag, Mor.scoreCost_addConst_iff, zero_add, sub_self]
  simpa only [mul_zero] using h.scale c.coe_nonneg

variable {A B : Cat R} {T : PairTest A B}

lemma honors_style (hx : Bundle.BoundedSlopes T.X) (hy : Bundle.BoundedSlopes T.Y)
    (hu : Bundle.BoundedSlopes T.U) (hv : Bundle.BoundedSlopes T.V)
    (h : integral T) (c e : ℝ≥0) (s r : ℝ) :
    Honors (style T c e s r) c e s r := by
  refine ⟨flag_bounded hx .., flag_bounded hy .., flag_bounded hu ..,
    flag_bounded hv .., fun l => ?_, fun l => ?_⟩
  · simp only [style]
    erw [flag_pair T.U A c, zero_add]
    exact flag_cost (h l).1 _ _
  · simp only [style]
    erw [flag_pair B T.Y e, add_zero]
    exact flag_cost (h l).2 _ _

lemma style_call [SingAPI R.G]
    (hx : Bundle.BoundedSlopes T.X) (hy : Bundle.BoundedSlopes T.Y)
    (hu : Bundle.BoundedSlopes T.U) (hv : Bundle.BoundedSlopes T.V)
    (f : Mor A B) (c e : ℝ≥0) (s r z : ℝ) :
    callPayoff (law (style T c e s r) f) z =
      singCall ((raw T.X c).tensor (raw T.Y e)) ((raw T.U c).tensor (raw T.V e))
        (arr (T.eval f)) (z-(s-r)) := by
  erw [← call_shift
      (tensor_bounded (raw_bounded hx c) (raw_bounded hy e))
      (tensor_bounded (raw_bounded hu c) (raw_bounded hv e)) _ s r z]
  simp only [law, style, flag, raw, Score.addConst_zero, Score.tensor,
    IndepPair.tensor_addConst_left, IndepPair.tensor_addConst_right]

end Gen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
