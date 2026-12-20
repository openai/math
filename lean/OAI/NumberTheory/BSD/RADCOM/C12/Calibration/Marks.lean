module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Base
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Degree

/-! # Mark arithmetic -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}

open CategoryTheory AG AG.Space
variable (c)

def markHom : (I → ℤ) →+ (c.X ⟶ Curve.aux.X KB) :=
  .mk' c.mark (by simp [mark, add_smul, Finset.sum_add_distrib])

theorem mark_zero : c.mark 0 = 0 := c.markHom.map_zero

theorem mark_zsmul (x : I → ℤ) (n : ℤ) :
    c.mark (n • x) = n • c.mark x :=
  map_zsmul c.markHom n x

def pairHom : (I → ℤ) × (I → ℤ) →+ (c.P ⟶ Curve.aux.X KB) :=
  .mk' (fun u => (c.left ≫ c.markHom u.1) + (c.right ≫ c.markHom u.2)) (by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add, map_add, Hom.comp_add]
    exact add_add_add_comm ..)

theorem pairLine_left (x) :
    c.pairLine x 0 = (c.unaryLine x).pull c.left := by
  rw [pairLine, mark_zero, Hom.comp_zero, add_zero, unaryLine, ← AG.Line.pull_comp]

theorem pairLine_right (y) :
    c.pairLine 0 y = (c.unaryLine y).pull c.right := by
  rw [pairLine, mark_zero, Hom.comp_zero, zero_add, unaryLine, ← AG.Line.pull_comp]

theorem unaryLine_mem (x) : c.unaryLine x ∈ pencilSpan c.X := theta_mem_pencilSpan _

theorem pairLine_mem (x y) : c.pairLine x y ∈ pencilSpan c.P := theta_mem_pencilSpan _

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
