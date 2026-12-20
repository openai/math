module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs

/-!
# Ultralimits of grids

Raw definitions and unfolding lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {T : Tower}
  {C : ι → Sheet} [∀ i, (C i).Length] (U : Ultrafilter ι)

namespace Grid

variable (W : ∀ i, Grid T (C i))

/-- Pointwise UL grid. -/
def ul : Grid T (UP U C) :=
  make (fun F A => UP.ob U fun i => (W i).X F A)
    (fun e => UP.arr U fun i => (W i).arrow e)

@[simp] theorem ul_X (F A) :
    (ul U W).X F A = UP.ob U (fun i => (W i).X F A) := rfl

@[simp] theorem ul_d (F p A) :
    (ul U W).d F p A = UP.arr U (fun i => (W i).d F p A) := rfl

@[simp] theorem ul_mark (F H A t) :
    (ul U W).mark F H A t = UP.arr U (fun i => (W i).mark F H A t) := rfl

@[simp] theorem ul_res (F G A) :
    (ul U W).res F G A = UP.arr U (fun i => (W i).res F G A) := rfl

theorem ul_arrow (e) :
    (ul U W).arrow e = UP.arr U (fun i => (W i).arrow e) := by
  unfold ul
  rw [make_arrow]

end Grid

namespace PadGrid

variable (W : ∀ i, PadGrid T (C i))

/-- UL grid at each level. -/
def ul : PadGrid T (UP U C) where
  grid s := Grid.ul U fun i => (W i).grid s
  mul s t F G A B := UP.arr U fun i => (W i).mul s t F G A B

@[simp] theorem ul_grid (s) :
    (ul U W).grid s = Grid.ul U (fun i => (W i).grid s) := rfl

@[simp] theorem ul_mul (s t F G A B) :
    (ul U W).mul s t F G A B = UP.arr U (fun i => (W i).mul s t F G A B) := rfl

end PadGrid

end OAI.NumberTheory.BSD.RADCOM.C05
