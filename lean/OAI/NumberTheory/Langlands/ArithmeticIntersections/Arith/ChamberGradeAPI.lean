module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.PP.Track.TrackLength
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import Mathlib.Tactic.Linarith

/-!
# Chamber grading API (statements)

A chamber on a shorter window can be identified with a subquotient (track)
of the chamber on a longer window, preserving the specialization and markers.

Age increases towards the **initial** end of a window. Marker at age t
is the kernel of restriction to the final segment of that duration.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Place.Eval

variable {R : Arith} {v : Place R} [RankQuotients.{0}] (e : v.Eval)

/-- Chart a chamber on [c,d] as a grade of the chamber on [a,b], from
age r to age r + width c d. -/
structure IsGrade (a b c d r : ℝ) (T : (e.chamber a b).toPP.Track)
    (i : (e.chamber c d).Emb T.rankPP) : Prop where
  surj {X} : Function.Surjective (i.toHom.app (X := X))
  hi : T.hi = e.mark a b r
  lo : T.lo = e.mark a b (r + width c d)
  atSp (s : Specialization v) [s.Good] {A : R.B} (p : R.gen.pp.pred A) :
    i (e.atSp s c d p) = T.grade (e.atSp s a b p)
  mark (t : ℝ) (A : R.B) :
    i (e.mark c d t A) = T.grade (e.mark a b (r + t) A)

/-- Properties of the chamber markers and grading. -/
structure GradeLaws : Prop where
  anti (a b : ℝ) : Antitone (e.mark a b)
  len (a b t : ℝ) (A : R.B) :
    (e.chamber a b).len (e.mark a b t A) =
        max (width a b - max t 0) 0 * R.rank (R.gen A)
  grade {a b c d r : ℝ} (hr : 0 ≤ r) (h : r + width c d ≤ width a b) :
    ∃ T i, e.IsGrade a b c d r T i

end Place.Eval

/-- Interface for the theorem that chamber grading laws hold. -/
class ChamberGrade : Prop where
  laws {R : Arith} {v : Place R} [RankQuotients.{0}] (e : v.Eval) : e.GradeLaws

namespace Place.Eval

variable {R : Arith} {v : Place R} [RankQuotients.{0}] [ChamberGrade] (e : v.Eval)

theorem antitone_mark (a b : ℝ) : Antitone (e.mark a b) :=
  (ChamberGrade.laws e).anti a b

theorem len_mark (a b t : ℝ) (A : R.B) :
    (e.chamber a b).len (e.mark a b t A) =
      max (width a b - max t 0) 0 * R.rank (R.gen A) :=
  (ChamberGrade.laws e).len a b t A

theorem exists_grade {a b c d r : ℝ} (hr : 0 ≤ r) (h : r + width c d ≤ width a b) :
    ∃ T i, e.IsGrade a b c d r T i :=
  (ChamberGrade.laws e).grade hr h

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

end

/-!
# Chamber marker estimates
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} [RankQuotients.{0}] [ChamberGrade]
variable (e : v.Eval) (a b : ℝ)

theorem mark_zero : e.mark a b 0 = ⊤ :=
  PP.Mark.ext fun A => (e.chamber a b).strict.eq_of_le le_top (by
    rw [PP.Mark.top_apply, chamber_top, len_mark, max_self, sub_zero,
      max_eq_left (show 0 ≤ width a b from le_max_right ..)])

theorem mark_eq_top {t : ℝ} (ht : t ≤ 0) : e.mark a b t = ⊤ :=
  top_unique ((e.mark_zero a b).symm.trans_le (e.antitone_mark a b ht))

theorem mark_eq_bot {t : ℝ} (ht : width a b ≤ t) : e.mark a b t = ⊥ := by
  have h : width a b - max t 0 ≤ 0 :=
    sub_nonpos.mpr (ht.trans (le_max_left ..))
  symm
  exact PP.Mark.ext fun A => (e.chamber a b).strict.eq_of_le bot_le (by
    rw [PP.Mark.bot_apply, RawPP.Length.bot, len_mark, max_eq_right h, zero_mul])

omit [RankQuotients] [ChamberGrade] in
private theorem dist_aux (d : ℝ) {t u : ℝ} (h : t ≤ u) :
    max (d - max t 0) 0 - max (d - max u 0) 0 ≤ u - t := by
  have : max u 0 - max t 0 ≤ u - t := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left t 0]) (by linarith [le_max_right t 0])
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (d - max u 0) 0])
    (add_nonneg (sub_nonneg.mpr h) (le_max_right ..))

theorem dist_mark_le (t u : ℝ) (A : R.B) :
    (e.chamber a b).len.dist (e.mark a b t A) (e.mark a b u A) ≤
      |t - u| * R.rank (R.gen A) := by
  wlog h : u ≤ t generalizing t u
  · rw [RawPP.Length.dist_comm, abs_sub_comm]
    exact this _ _ (le_of_not_ge h)
  rw [RawPP.Length.dist_of_le _ (e.antitone_mark a b h A), len_mark, len_mark, ← sub_mul]
  exact mul_le_mul_of_nonneg_right ((dist_aux _ h).trans (le_abs_self _)) (R.rank_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end
