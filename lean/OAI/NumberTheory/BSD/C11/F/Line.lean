module

public import OAI.NumberTheory.BSD.C11.F.Double
public import OAI.NumberTheory.BSD.C11.F.RowZI
public import OAI.NumberTheory.BSD.AG.Rel.Forms

/-! The actual doubled lines on powers of the auxiliary curve. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.Double
open AG AuxGeom
open scoped AuxFast

variable {ι : Type} [Fintype ι]

/-- The line of a doubled theta word. -/
def line : Double ι →+ Line (pow ι).sp :=
  FreeAbelianGroup.lift (fun u => 2 • θ (Map.rowZI u))

@[simp] theorem line_of (u : ι → ZI) :
    line (.of u) = 2 • θ (Map.rowZI u) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem rigid_line (L : Double ι) : Rigid L.line := by
  induction L using FreeAbelianGroup.induction_on with
  | zero =>
    rw [map_zero]
    exact .zero
  | of x =>
    rw [line_of]
    exact (rigid_θ _).nsmul _
  | neg x ih =>
    rw [map_neg]
    exact ih.neg
  | add x y hx hy =>
    rw [map_add]
    exact hx.add hy

end OAI.NumberTheory.BSD.C11.Double
