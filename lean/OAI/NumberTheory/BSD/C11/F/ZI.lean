module

public import OAI.NumberTheory.BSD.AG.Widths.Gaussian

/-! Real and imaginary parts of Gaussian integers. -/

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.BSD.ZI

@[expose] def I : ZI := ⟨Complex.I, I_mem_ZI⟩

@[simp] theorem coe_I : (I : ℂ) = Complex.I := rfl

@[simp] theorem I_mul_I : I * I = -1 := Subtype.ext Complex.I_mul_I

private def reAux (z : ZI) : ℤ := (mem_ZI.mp z.property).1.choose
private def imAux (z : ZI) : ℤ := (mem_ZI.mp z.property).2.choose

private theorem reAux_spec (z : ZI) : (reAux z : ℝ) = (z : ℂ).re :=
  (mem_ZI.mp z.property).1.choose_spec.symm

private theorem imAux_spec (z : ZI) : (imAux z : ℝ) = (z : ℂ).im :=
  (mem_ZI.mp z.property).2.choose_spec.symm

def re : ZI →+ ℤ where
  toFun := reAux
  map_zero' := by apply Int.cast_injective (α := ℝ); simp [reAux_spec]
  map_add' _ _ := by apply Int.cast_injective (α := ℝ); simp [reAux_spec]

def im : ZI →+ ℤ where
  toFun := imAux
  map_zero' := by apply Int.cast_injective (α := ℝ); simp [imAux_spec]
  map_add' _ _ := by apply Int.cast_injective (α := ℝ); simp [imAux_spec]

@[simp] theorem coe_re (z : ZI) : (re z : ℝ) = (z : ℂ).re := reAux_spec z
@[simp] theorem coe_im (z : ZI) : (im z : ℝ) = (z : ℂ).im := imAux_spec z

@[simp] theorem re_add_im (z : ZI) : re z + im z * I = z := by
  apply Subtype.ext; apply Complex.ext <;> simp

@[simp] theorem re_intCast (n : ℤ) : re n = n := by
  apply Int.cast_injective (α := ℝ); simp

@[simp] theorem im_intCast (n : ℤ) : im n = 0 := by
  apply Int.cast_injective (α := ℝ); simp

@[simp] theorem re_I_mul (z : ZI) : re (I * z) = -im z := by
  apply Int.cast_injective (α := ℝ); simp

@[simp] theorem im_I_mul (z : ZI) : im (I * z) = re z := by
  apply Int.cast_injective (α := ℝ); simp

end OAI.NumberTheory.BSD.ZI
