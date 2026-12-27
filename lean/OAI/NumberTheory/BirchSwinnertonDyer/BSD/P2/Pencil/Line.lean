module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilData.LineData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LineImpl

/-! The standard pencil (identity map) on the projective line. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries

namespace BSD.P2.Pencil

local notation "𝕂" => AlgebraicClosure ℚ

theorem line_good : PencilData.projectiveLine.Good := by
  exact PencilData.projectiveLine_good

/-- The projective line. Points indexed by `Option 𝕂`, with `none` for infinity. -/
@[instance_reducible]
def line : Pencil := ⟨PencilData.projectiveLine, line_good⟩

@[simp] theorem line_deg : line.deg = 1 := rfl

@[simp] theorem line_start (g : line.Gen) : line.start g = 0 := rfl

@[simp] theorem line_tGen (p : line.Point) (g : line.Gen) : line.tGen p g = 1 := rfl

@[simp] theorem line_tX_some (a : 𝕂) :
    line.tX (some a) = PowerSeries.C a + PowerSeries.X := rfl

@[simp] theorem line_tY_some (a : 𝕂) : line.tY (some a) = 1 := rfl

@[simp] theorem line_tX_none : line.tX none = 1 := rfl

@[simp] theorem line_tY_none : line.tY none = PowerSeries.X := rfl

@[simp] theorem line_weight (m : line.Mon) : line.weight m = m.x + m.y := by
  simp [PencilData.weight]

end BSD.P2.Pencil

end OAI.NumberTheory.BirchSwinnertonDyer
