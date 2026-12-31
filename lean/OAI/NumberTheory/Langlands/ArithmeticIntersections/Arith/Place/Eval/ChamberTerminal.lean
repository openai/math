module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI

/-!
# Terminal segments of a chamber
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable [RankQuotients.{0}] {R : Arith} {v : R.Place} (e : v.Eval)

/-- Terminal segment of a chamber as quotient by a mark. -/
structure Segment (d s t : ℝ) where
  up : ∀ {A}, (e.chamber (-s) 0).pred A → (e.chamber (-d) 0).pred A
  mono {A} : Monotone (up (A := A))
  bot (A) : up (⊥ : (e.chamber (-s) 0).pred A) = e.mark (-d) 0 t A
  top (A) : up (⊤ : (e.chamber (-s) 0).pred A) = ⊤
  sup {A} (x y : (e.chamber (-s) 0).pred A) : up (x ⊔ y) = up x ⊔ up y
  map {A B} (f : Mor A B) (x) :
    up ((e.chamber (-s) 0).map f x) = (e.chamber (-d) 0).map f (up x) ⊔ e.mark (-d) 0 t B
  pre {A B} (f : Mor A B) (x) :
    up ((e.chamber (-s) 0).pre f x) = (e.chamber (-d) 0).pre f (up x)
  atSp (S : Specialization v) [S.Good] {A} (p : R.gen.pp.pred A) :
    up (e.atSp S (-s) 0 p) = e.atSp S (-d) 0 p ⊔ e.mark (-d) 0 t A
  colen {A} (x : (e.chamber (-s) 0).pred A) :
    (e.chamber (-d) 0).len (⊤ : (e.chamber (-d) 0).pred A) -
      (e.chamber (-d) 0).len (up x) =
    (e.chamber (-s) 0).len (⊤ : (e.chamber (-s) 0).pred A) -
      (e.chamber (-s) 0).len x

theorem segment [ChamberGrade] (d t : ℝ) :
    Nonempty (e.Segment d (max (min d t) 0) t) := by
  have w (r) : width (-r) 0 = max r 0 := by rw [width, zero_sub, neg_neg]
  have b : 0 + width (-(max (min d t) 0)) 0 ≤ width (-d) 0 := by
    rw [zero_add, w, w, max_assoc, max_self]
    exact max_le_max_right _ (min_le_left ..)
  obtain ⟨T,i,g⟩ := e.exists_grade le_rfl b
  have hi : T.hi = ⊤ := g.hi.trans (e.mark_zero ..)
  have lo : T.lo = e.mark (-d) 0 t := by
    rw [g.lo, zero_add, w, max_assoc, max_self]
    rcases le_total t 0 with h|h
    · rw [max_eq_right ((min_le_right ..).trans h), mark_zero, mark_eq_top _ _ _ h]
    rcases le_total t d with h'|h'
    · rw [min_eq_right h', max_eq_left h]
    · rw [min_eq_left h', mark_eq_bot _ _ _ (w d).le, mark_eq_bot _ _ _ (by
        rw [w]; exact max_le h' h)]
  exact ⟨{
    up := fun x => (i x).val
    mono := by
      intro A x y h
      exact PP.Track.val_le.mpr (i.toHom.mono h)
    top := by intro A; rw [i.app_top, PP.Track.val_top, hi]; rfl
    bot := by intro A; rw [i.app_bot, PP.Track.val_bot, lo]
    sup := by intro A x y; rw [i.app_sup]; rfl
    map := by
      intro A B f x
      rw [i.app_map]
      change (T.pp.map f _).val = _
      rw [PP.Track.val_map, lo]
    pre := by
      intro A B f x
      rw [i.app_pre]
      change (T.pp.pre f _).val = _
      rw [PP.Track.val_pre, hi, PP.Mark.top_apply, inf_top_eq]
    atSp := by
      intro S _ A p
      rw [g.atSp, PP.Track.val_grade, hi, PP.Mark.top_apply, inf_top_eq, lo]
    colen := by
      intro A x
      rw [← i.len_app, ← i.len_app x, i.app_top, PP.Track.rankPP_len,
        PP.Track.length_val, PP.Track.length_val, PP.Track.val_top, hi,
        PP.Mark.top_apply, sub_sub_sub_cancel_right] }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
