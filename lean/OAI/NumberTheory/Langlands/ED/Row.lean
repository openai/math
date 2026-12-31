module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Elementary row pencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

variable {d : Type}

/-- The twice-square increment of a row. -/
def twice (x : d → GaussRat) : Width d :=
  (2 : ℚ) • Width.sq x

/-- The row matrix. -/
def row (x : d → GaussRat) : Matrix Unit d GaussRat :=
  Matrix.of fun _ => x

lemma twice_single [DecidableEq d] (i : d) :
    twice (Pi.single i 1) = axis i := by
  unfold twice axis
  congr!

lemma axis_pull_row (x : d → GaussRat) : (axis ()).pull (row x) = twice x := by
  simp [axis, twice, row]

namespace Division

variable [Division] [Fintype d]

/-- Pull an axis arrow at an offset width. -/
def sqArrow (W : Width d) (x : d → GaussRat)
    (f : Arrow 0 (0 + axis ())) : Arrow W (W + twice x) :=
  castArrow (by simp) (by simp [axis_pull_row, add_comm])
    (tensor (pull (row x) f) (id W))

/-- The first theta coordinate for a row. -/
def sqS (W : Width d) (x : d → GaussRat) : Arrow W (W + twice x) :=
  sqArrow W x (s 0 ())

/-- The second theta coordinate for a row. -/
def sqT (W : Width d) (x : d → GaussRat) : Arrow W (W + twice x) :=
  sqArrow W x (t 0 ())

end Division

end OAI.NumberTheory.Langlands.ED
