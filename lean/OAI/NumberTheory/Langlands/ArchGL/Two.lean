module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Elementary matrices in degree two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Two

variable {R : Type} [CommRing R]

/-- Upper unipotent. -/
def upper (x : R) : MGL 2 R :=
  MGL.root (i := 0) (j := 1) (by decide) x

/-- Lower unipotent. -/
def lower (x : R) : MGL 2 R :=
  MGL.root (i := 1) (j := 0) (by decide) x

/-- Diagonal with last entry one. -/
def torus (a : Rˣ) : MGL 2 R :=
  MGL.diag ![a, 1]

@[simp] lemma upper_val (x : R) : (upper x).val = !![1,x;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, MGL.val_root, Matrix.transvection]

@[simp] lemma lower_val (x : R) : (lower x).val = !![1,0;x,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, MGL.val_root, Matrix.transvection]

@[simp] lemma torus_val (a : Rˣ) : (torus a).val = !![(a : R),0;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus, MGL.val_diag]

@[simp] lemma upper_zero : upper (0 : R) = 1 := MGL.root_zero _

@[simp] lemma lower_zero : lower (0 : R) = 1 := MGL.root_zero _

lemma upper_add (x y : R) : upper (x+y) = upper x * upper y := MGL.root_add ..

lemma lower_add (x y : R) : lower (x+y) = lower x * lower y := MGL.root_add ..

@[simp] lemma torus_one : torus (1 : Rˣ) = 1 := by
  have h : (![1, 1] : Fin 2 → Rˣ) = 1 := by funext i; fin_cases i <;> rfl
  rw [torus, h, map_one]

lemma torus_mul (a b : Rˣ) : torus (a*b) = torus a * torus b := by
  have h : ![a*b, 1] = ![a, 1] * ![b, 1] := by funext i; fin_cases i <;> simp
  rw [torus, h, map_mul]; rfl

@[simp] lemma upper_det (x : R) : MGL.det (upper x) = 1 := by
  ext
  simp [Matrix.det_fin_two]

@[simp] lemma lower_det (x : R) : MGL.det (lower x) = 1 := by
  ext
  simp [Matrix.det_fin_two]

@[simp] lemma torus_det (a : Rˣ) : MGL.det (torus a) = a := by
  ext
  simp [Matrix.det_fin_two]

end OAI.NumberTheory.Langlands.ArchGL.Two
