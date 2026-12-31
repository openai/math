module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalEscort

/-!
# Strong transport on shifted windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading

open scoped Ac

variable {I : Type} {U : UFrame I} {R S : Arith}
  {p : Passage U (fun _ => R) S} {m : R.Map S} (r : Diagonal p m)
  {v : R.Place} {w : S.Place} (hw : m.place v = w)
  (br : PlaceBridge p (fun _ => v) w)
  {A B : R.Bundle} {X Y : S.Bundle}
  (a : Bridge p (fun _ => A) X) (b : Bridge p (fun _ => B) Y)

private theorem escortMove (s : ℝ) :
    r.escort (move br a s) =
      (m.reshape hw).shiftCmp (Eq.refl s) (r.escort a) := by
  have he : br = r.place hw := Subsingleton.elim _ _
  have el : r.escort (br.line s) = m.lineIso hw s := by
    rw [he]
    exact Bridge.comp_via _ _
  rw [move, r.escort_tensor, el]
  rfl

/-- Canonical comparison of windows: characterized by commuting with the
quotient map on shifted bundles. -/
abbrev over (s d : ℝ) : IsoA (m.c (port v s d A)) (port w s d X) :=
  r.window (move br a s) hw (-d) 0

theorem over_drop (s d : ℝ) :
    m.c.Carries ((m.reshape hw).shiftCmp (Eq.refl s) (r.escort a)) (over r hw br a s d)
      (drop v s d A) (drop w s d X) := by
  rw [← escortMove r hw br]
  let i := r.escort (move br a s)
  have e : (m.reshape hw).reduceCmp (Eq.refl (-d)) (Eq.refl 0) i =
      over r hw br a s d :=
    IsoA.ext ((m.reshape hw).reduceCmp_hom _ _ _)
  rw [← e]
  exact ((m.reshape hw).carries_shiftUnit i).inv.seq
    ((m.reshape hw).carries_proj _ _ i)

variable [GoodModelAPI] [v.Central] [w.Central] {a b br} {f : v.Lhom A B} {g : w.Lhom X Y}

theorem over_read {s t : ℝ}
    (h : br.LMaps a b (fun _ => f) g)
    (hf : v.HasBound f (t - s)) (hg : w.HasBound g (t - s)) (d : ℝ) :
    m.c.Carries (over r hw br a s d) (over r hw br b t d)
      (read hf d) (read hg d) := by
  rw [← send_read h (fun _ => hf) hg]
  exact r.escort_window_mor _ _ hw ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading
