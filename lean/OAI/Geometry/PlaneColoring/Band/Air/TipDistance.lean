module

public import OAI.Geometry.PlaneColoring.Band.Air.Match
public import OAI.Geometry.PlaneColoring.Angular.GapTriangles

/-!
# Distance bounds for two tips

Two pairs of angles determine two tips. The theorem `wind` bounds their distance
using the gap codes of all four angles in a common frame. Two positivity tests on
these codes express membership in the interior of a cap. Triangle inequalities and
chord lengths sharpen the bounds when a step has span one.

`Air.Span` gives the corresponding bounds for a single tip. `Air.Match` and
`Air.Probe` state the individual tests.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.Air
open Pipes Book Angular

namespace Wind

/-- Replace a repeated angle by shifting by -1 and +1. -/
def lo (d : GapI) : SlotId := if d == 0 then 5 else 0
def hi (d : GapI) : SlotId := if d == 0 then 1 else 0

/-- Change in a gap if the ends are shifted. -/
def changeGap (d : GapI) (i j : SlotId) : GapI :=
  shiftGap (shiftGap d.flip i).flip j

/-- Apply cap tests to the shifted endpoints. If either cap degenerates
(d or e is 6) return true. -/
def gain (d e p q r s : GapI) (k : Span) : Bool :=
  d == 6 || (e == 6 ||
    capTest
      (changeGap d (lo d) (hi d)) (changeGap e (lo e) (hi e))
      (changeGap p (lo d) (lo e)) (changeGap q (lo d) (hi e))
      (changeGap r (hi d) (lo e)) (changeGap s (hi d) (hi e)) k)

private lemma valid_lo (d : GapI) : (lo d).valid := by revert d; decide
private lemma valid_hi (d : GapI) : (hi d).valid := by revert d; decide

variable (g : GI)

private lemma after_shift (a b : Ang) {i j : SlotId} (hi : i.valid) (hj : j.valid) :
    diff g (shift g a i) (shift g b j) = changeGap (diff g a b) i j := by
  rw [diff_shift _ _ _ hj, diff_swap, diff_shift _ _ _ hi, diff_swap g a b]
  rfl

private lemma after_positive (a b : Ang) (hd : diff g a b ≤ 6) (h : diff g a b ≠ 6) :
    positive (diff g (shift g a (lo (diff g a b))) (shift g b (hi (diff g a b)))) := by
  rw [after_shift _ _ _ (valid_lo _) (valid_hi _)]
  have key : ∀ d : GapI, d ≤ 6 → d ≠ 6 → positive (changeGap d (lo d) (hi d)) := by decide
  exact key _ hd h

private lemma tip_shift (x : ℂ) (a b : Ang) :
    tip x a b =
      x + (dir (shift g a (lo (diff g a b))) + dir (shift g b (hi (diff g a b)))) := by
  simp only [lo, hi, beq_iff_eq, diff_zero]
  split
  · subst b
    have h : diff g (shift g a 5) (shift g a 1) = 4 := by
      rw [after_shift, diff_self] <;> rfl
    rw [tip_self, sum_of_four g h,
        shift_shift g _ (by rfl) (by rfl), show (5 : SlotId).plus 1 = 0 by rfl, shift_zero]
  · rename_i h
    rw [tip_ne x (Ne.symm h), add_assoc, shift_zero, shift_zero]

private lemma gain_ok (x : ℂ) (a b c d : Ang)
    (h₁ : diff g a b ≤ 6) (h₂ : diff g c d ≤ 6) :
    gain (diff g a b) (diff g c d)
      (diff g a c) (diff g a d) (diff g b c) (diff g b d)
      (span (tip x a b) (tip x c d)) := by
  simp only [gain, Bool.or_eq_true, beq_iff_eq]
  refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun h' => ?_
  rw [tip_shift g, tip_shift g, span_congr (dist_add_left ..)]
  simpa only [after_shift, valid_lo, valid_hi] using
    capTest_ok g _ _ _ _ (after_positive g _ _ h₁ h) (after_positive g _ _ h₂ h')

end Wind
open Wind

def Tests (d e p q r s : GapI) (k : Span) : Prop :=
  d ≤ 6 ∧ e ≤ 6 ∧
  p.valid ∧ q.valid ∧ r.valid ∧ s.valid ∧
  feasible d r p ∧ feasible d s q ∧
  feasible p e q ∧ feasible r e s ∧
  gain d e p q r s k

lemma tests_imp (d e p q r s : GapI) (k : Span) :
    Tests d e p q r s k →
    d ≤ 6 ∧ e ≤ 6 ∧
    p.valid ∧ q.valid ∧ r.valid ∧ s.valid ∧
    feasible d r p ∧ feasible d s q ∧
    feasible p e q ∧ feasible r e s ∧
    gain d e p q r s k := id

lemma wind {H : Cover} {s : Score H} (v : View s) (x : ℂ) (a b c d : Ang)
    (h₁ : v.gap a b ≤ 6) (h₂ : v.gap c d ≤ 6) :
    Tests (v.gap a b) (v.gap c d) (v.gap a c) (v.gap a d)
      (v.gap b c) (v.gap b d) (span (tip x a b) (tip x c d)) :=
  ⟨h₁, h₂, v.valid_gap .., v.valid_gap .., v.valid_gap .., v.valid_gap ..,
    diff_feasible v.f a b c, diff_feasible v.f a b d,
    diff_feasible v.f a c d, diff_feasible v.f b c d,
    gain_ok v.f x a b c d h₁ h₂⟩

end OAI.Geometry.PlaneColoring.Band.Air
