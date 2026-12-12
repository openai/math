module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Coloring
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Simultaneous

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Set
variable [M : World] [Arith M] [BandRules M] [Side M]
variable {e : ★ Engine} {b : Base e}
variable {X Y U V : b.Orb Unit} {z : ★ ℂ}

theorem twice_gap (K : Band) (X Y U V : b.Orb Unit) :
    gap (band K (twice X Y)) (band K (twice U V)) =
    gap (band K X) (band K U) + gap (band K Y) (band K V) := by
  rw [twice,twice,band_stack,band_stack,gap_rack]
  simp [pick,add_comm]

theorem play_stroke_ht (X : b.Orb Bool) (z : ★ ℂ) :
    tally (play (stroke z) X) = tally X := by
  rw [ht_play (stroke_ne z),stroke_det]
  simp

theorem canvas_ht (X Y : b.Orb Unit) (z : ★ ℂ) :
    tally (canvas X Y z) = tally X + tally Y := by
  rw [canvas,play_stroke_ht,twice,ht_stack]
  simp [pick,add_comm]

theorem canvas_zero (X Y : b.Orb Unit) : canvas X Y 0 = twice X Y := by
  rw [canvas, show stroke 0 = 1 from ?_,play_one]
  ext i j; simp [stroke,Matrix.one_apply]

theorem canvas_box (l : Limited (cnorm z)) (hx : X ∈ Icc U V) (hy : Y ∈ Icc U V) :
    canvas X Y z ∈ Icc (padSections Bool U) (padSections Bool V) := by
  have eq (A : b.Orb Unit) : play (stroke z) (padSections Bool A) = padSections Bool A := by
    refine eq_of_ht_le ?_ (play_stroke_ht ..).ge
    rw [padSections, play_stack_le (stroke_ne z)]
    rintro (_|_) (_|_) <;> simp [stroke]
    exact fun ne => scale_le ne (l.subpower b.huge_k) A
  rw [canvas, ← eq U, ← eq V]
  constructor <;> apply play_mono (stroke_ne z) <;> apply stack_mono
  · exact Bool.rec hx.1 hy.1
  · exact Bool.rec hx.2 hy.2

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
