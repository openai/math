module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique

/-!
# Reversal relates any two good specializations on visible cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}

variable (h : r.Reflects v w)
  (s : Specialization v) [s.Good] (t : Specialization w) [t.Good]
  {a b c d : ℝ} {A : R.Bundle} {X : A.Cut}

private theorem spec_visible (hx : A.Visible X) :
    (h.spec s).sp c d (r.bundle A) (r.cut X) = t.sp c d (r.bundle A) (r.cut X) :=
  Specialization.Good.agree inferInstance inferInstance c d ((r.visible_cut A X).mpr hx)

theorem windowCut_sp_visible (had : a + d = 0) (hbc : b + c = 0) (hx : A.Visible X) :
    h.windowCut had hbc A (s.sp a b A X) = t.sp c d (r.bundle A) (r.cut X) :=
  (h.windowCut_sp s had hbc A X).trans (h.spec_visible s t hx)

theorem lat_strip_visible (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b) (hx : A.Visible X) :
    h.lat (s.strip a b A X) = t.strip c d (r.bundle A) (r.cut X) := by
  rw [h.lat_strip s had hbc hab, Specialization.strip, h.spec_visible s t hx]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
