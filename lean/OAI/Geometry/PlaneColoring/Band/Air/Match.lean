module

public import OAI.Geometry.PlaneColoring.Band.Air.Probe

/-! # Tests for two Air caps
Match endpoints, apply triangle inequalities, probe cap membership.
Uses physical angles with gap codes read in an arbitrary common frame g.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.Air
open Pipes Book Angular

namespace Wind

/-- Reject span 3 when legs both ≤ 1 and one < 1. -/
def triangle (i j k : Span) : Bool :=
  !((i == 0 || i == 1) && (j == 0 || j == 1) && (i == 0 || j == 0)) || k != 3

/-- Match endpoints across the caps, obtaining two gaps p and q. -/
def matching (p q : GapI) (k : Span) : Bool :=
  triangle (chord p) (chord q) k &&
  (p != 0 || k == chord q) &&
  (q != 0 || k == chord p)

/-- Test inclusion in the first cap of the second start.
When e = 4 also test inclusion of the second tip itself, which has unit radius. -/
def probeTest (e p r : GapI) (k : Span) : Bool :=
  let u := shiftGap p 1
  let v := (shiftGap r 1).flip
  (k != 3 || !interior p r.flip) &&
  (e != 4 ||
   ((interior u v == (k == 0)) && (boundary u v == (k == 1))))

/-- d and e are the two endpoint gaps. The four cross gaps are
`p q / r s`, rows indexed by first cap endpoint and columns by second. -/
def capTest (d e p q r s : GapI) (k : Span) : Bool :=
  triangle (chord d.opp) (chord e.opp) k &&
  matching p s k && matching q r k &&
  probeTest e p r k && probeTest d p.flip q.flip k &&
  (d != 4 || (e != 4 || k == chord p))

private lemma triangle_ok {x y a b c d : ℂ} (h : dist x y ≤ dist a b + dist c d) :
    triangle (span a b) (span c d) (span x y) := by
  rw [triangle, Bool.or_eq_true]
  apply or_iff_not_imp_left.mpr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, span_zero, span_one, ← le_iff_lt_or_eq,
    bne_iff_ne, span_ne]
  rintro ⟨⟨_,_⟩, _|_⟩ <;> linarith

variable (g : GI) (a b c d : Ang)

private lemma matching_ok :
    matching (diff g a c) (diff g b d) (span (dir a + dir b) (dir c + dir d)) := by
  rw [matching, ← span_chord, ← span_chord]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Ne, diff_zero, ← imp_iff_not_or]
  refine ⟨⟨triangle_ok (dist_add_add_le ..), ?_⟩, ?_⟩
  · rintro rfl; exact span_congr (dist_add_left ..)
  · rintro rfl; exact span_congr (dist_add_right ..)

private lemma probeTest_ok (h : positive (diff g a b)) :
    probeTest (diff g c d) (diff g a c) (diff g b c)
      (span (dir a + dir b) (dir c + dir d)) := by
  simp only [probeTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq, span_ne]
  constructor
  · rw [← diff_swap]
    apply or_iff_not_imp_right.mpr
    rw [Bool.not_eq_false, ← (probe g a b c h).1]
    intro hlt
    refine lt_of_le_of_lt (dist_triangle _ (dir c) _) ?_
    have h2 : dist (dir c) (dir c + dir d) = 1 := by rw [dist_comm]; simp [dist_eq_norm]
    linarith only [hlt, h2]
  · rw [← diff_shift (hi := by rfl), ← diff_shift (hi := by rfl), ← diff_swap]
    rw [Ne, ← imp_iff_not_or]
    intro he
    rw [sum_of_four g he]
    constructor
    · rw [Bool.eq_iff_iff, beq_iff_eq, span_zero, (probe g a b _ h).1]
    · rw [Bool.eq_iff_iff, beq_iff_eq, span_one, (probe g a b _ h).2]

lemma capTest_ok (h : positive (diff g a b)) (h' : positive (diff g c d)) :
    capTest (diff g a b) (diff g c d) (diff g a c) (diff g a d)
      (diff g b c) (diff g b d) (span (dir a + dir b) (dir c + dir d)) := by
  simp only [capTest, Bool.and_eq_true, and_assoc]
  refine ⟨?_, matching_ok .., ?_, probeTest_ok _ _ _ _ _ h, ?_, ?_⟩
  · rw [← span_sum, ← span_sum]
    exact triangle_ok (dist_triangle_right ..)
  · rw [add_comm (dir c)]
    exact matching_ok ..
  · rw [← diff_swap, ← diff_swap, span_swap]
    exact probeTest_ok _ _ _ _ _ h'
  · simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Ne,
      ← imp_iff_not_or]
    intro hd he
    have t : diff g (shift g a 1) (shift g c 1) = diff g a c := by
      simp only [shift, diff, gap_add_add]
    rw [sum_of_four g hd, sum_of_four g he, ← t, ← span_chord]

end Wind

end OAI.Geometry.PlaneColoring.Band.Air
