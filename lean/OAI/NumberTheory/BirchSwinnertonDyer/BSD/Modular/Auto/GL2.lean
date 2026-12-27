module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A small GL₂ API

`GL2` is a wrapper around `GL (Fin 2)` for concision and to give elaboration
a natural stopping point. No implicit coercions except to function (entry access).

Everything here is general-purpose. For the application to finite adèles,
see `Group.lean`. An element of `G` has a component
in `GL2 ℚ_[q]` at each prime q. For all but finitely many q, this
component lies in the local maximal compact subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

namespace BSD.Modular.Auto

/-- Two-by-two general linear group. -/
def GL2 (R : Type*) [CommRing R] : Type _ := GL (Fin 2) R

namespace GL2

variable {R S : Type*} [CommRing R] [CommRing S]

instance : Group (GL2 R) := inferInstanceAs (Group (GL (Fin 2) R))

/-- Comparison with mathlib. -/
def gl : GL2 R ≃* GL (Fin 2) R := MulEquiv.refl _

/-- Underlying matrix. -/
def mat (g : GL2 R) : Matrix (Fin 2) (Fin 2) R := g.gl.val

instance : CoeFun (GL2 R) (fun _ => Fin 2 → Fin 2 → R) := ⟨fun g => g.mat⟩

instance : Inhabited (GL2 R) := ⟨1⟩

lemma mat_injective : Function.Injective (mat (R := R)) :=
  fun _ _ h => gl.injective (Units.ext h)

@[ext] lemma ext {g h : GL2 R} (he : ∀ i j, g i j = h i j) : g = h :=
  mat_injective (Matrix.ext he)

instance [Finite R] : Finite (GL2 R) :=
  Finite.of_injective _ mat_injective

lemma mat_one : (1 : GL2 R).mat = 1 := rfl

lemma mat_mul (g h : GL2 R) : (g * h).mat = g.mat * h.mat := rfl

@[simp]
lemma one_apply (i j) : (1 : GL2 R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

lemma mul_apply (g h : GL2 R) (i j) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  rw [mat_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant unit. -/
def det : GL2 R →* Rˣ :=
  GeneralLinearGroup.det

lemma det_mat (g : GL2 R) : g.mat.det = (g.det : R) := rfl

lemma det_eq (g : GL2 R) :
    (g.det : R) = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
  g.mat.det_fin_two

/-- Constructor from matrix. -/
def mk (m : Matrix (Fin 2) (Fin 2) R) (h : IsUnit m.det) : GL2 R :=
  GeneralLinearGroup.mk'' m h

@[simp] lemma mat_mk (m : Matrix (Fin 2) (Fin 2) R) (h) : (mk m h).mat = m := rfl

/-- Constructor from entries. -/
def of (a b c d : R) (h : IsUnit (a*d - b*c)) : GL2 R :=
  mk !![a, b; c, d] (by simpa [det_fin_two] using h)

@[simp] lemma mat_of (a b c d : R) (h) :
    (of a b c d h).mat = !![a, b; c, d] := rfl

/-- Push through a ring map. -/
def map (f : R →+* S) : GL2 R →* GL2 S :=
  GeneralLinearGroup.map f

lemma mat_map (f : R →+* S) (g : GL2 R) :
    (map f g).mat = g.mat.map f := rfl

@[simp] lemma map_apply (f : R →+* S) (g : GL2 R) (i j) :
    map f g i j = f (g i j) := rfl

@[simp] lemma det_map (f : R →+* S) (g : GL2 R) :
    (map f g).det = Units.map f.toMonoidHom g.det := by
  ext
  simp [det_eq]

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) :=
  fun _ _ h => ext fun _ _ => hf (congrArg (fun g : GL2 S => g _ _) h)

/-- Scalar matrices. -/
def scalar : Rˣ →* GL2 R :=
  GeneralLinearGroup.scalar (Fin 2)

@[simp] lemma scalar_apply (a : Rˣ) (i j) :
    scalar a i j = if i = j then (a : R) else 0 := by
  change (Matrix.scalar _ (a : R)) i j = _
  rw [Matrix.scalar_apply, diagonal_apply]

lemma scalar_commute (a : Rˣ) (g : GL2 R) : Commute (scalar a) g :=
  GeneralLinearGroup.scalar_commute a g.gl

@[simp] lemma det_scalar (a : Rˣ) : (scalar a).det = a^2 := by
  ext
  simp [det_eq, sq]

/-- Diagonal matrix. -/
def diag (a d : Rˣ) : GL2 R :=
  of a 0 0 d (by simp)

@[simp] lemma mat_diag (a d : Rˣ) :
    (diag a d).mat = !![(a : R), 0; 0, (d : R)] := rfl

@[simp] lemma det_diag (a d : Rˣ) : (diag a d).det = a*d := by
  ext
  simp [det_eq]

lemma diag_mul (a d a' d' : Rˣ) :
    diag a d * diag a' d' = diag (a*a') (d*d') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

lemma diag_self (a : Rˣ) : diag a a = scalar a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma diag_one_one : diag (R := R) 1 1 = 1 := by
  rw [diag_self, map_one]

@[simp] lemma inv_diag (a d : Rˣ) : (diag a d)⁻¹ = diag a⁻¹ d⁻¹ :=
  inv_eq_of_mul_eq_one_right (by simp [diag_mul])

@[simp] lemma map_diag (f : R →+* S) (a d : Rˣ) :
    map f (diag a d) = diag (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_scalar (f : R →+* S) (a : Rˣ) :
    map f (scalar a) = scalar (Units.map f.toMonoidHom a) := by
  simp only [← diag_self, map_diag]

/-- Upper unitriangular matrix. -/
def upper (x : R) : GL2 R := of 1 x 0 1 (by simp)

@[simp] lemma mat_upper (x : R) : (upper x).mat = !![1, x; 0, 1] := rfl

@[simp] lemma det_upper (x : R) : (upper x).det = 1 := by
  ext
  simp [det_eq]

@[simp] lemma upper_zero : upper (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma upper_add (x y : R) : upper (x+y) = upper x * upper y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply, add_comm]

@[simp] lemma inv_upper (x : R) : (upper x)⁻¹ = upper (-x) :=
  inv_eq_of_mul_eq_one_right (by simp [← upper_add])

/-- Lower unitriangular matrix. -/
def lower (x : R) : GL2 R := of 1 0 x 1 (by simp)

@[simp] lemma mat_lower (x : R) : (lower x).mat = !![1, 0; x, 1] := rfl

@[simp] lemma det_lower (x : R) : (lower x).det = 1 := by
  ext
  simp [det_eq]

@[simp] lemma lower_zero : lower (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma lower_add (x y : R) : lower (x+y) = lower x * lower y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

@[simp] lemma inv_lower (x : R) : (lower x)⁻¹ = lower (-x) :=
  inv_eq_of_mul_eq_one_right (by simp [← lower_add])

lemma upper_nsmul (x : R) (n : ℕ) : upper (n • x) = (upper x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, upper_add, ih, pow_succ]

@[simp] lemma map_upper (f : R →+* S) (x : R) :
    map f (upper x) = upper (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma lower_nsmul (x : R) (n : ℕ) : lower (n • x) = (lower x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, lower_add, ih, pow_succ]

@[simp] lemma map_lower (f : R →+* S) (x : R) :
    map f (lower x) = lower (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Swap of the two coordinates. -/
def swap : GL2 R := of 0 1 1 0 (by simp)

@[simp] lemma mat_swap : (swap (R := R)).mat = !![0, 1; 1, 0] := rfl

@[simp] lemma det_swap : (swap (R := R)).det = -1 := by
  ext
  simp [det_eq]

@[simp] lemma swap_mul_swap : swap (R := R) * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

@[simp] lemma inv_swap : (swap (R := R))⁻¹ = swap :=
  inv_eq_of_mul_eq_one_right swap_mul_swap

lemma swap_upper (x : R) : swap * upper x = lower x * swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

lemma swap_diag (a d : Rˣ) : swap * diag a d = diag d a * swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

@[simp] lemma map_swap (f : R →+* S) : map f swap = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma mat_inv (g : GL2 R) : (g⁻¹).mat = g.mat⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, mat, mat, Ring.inverse_unit, map_inv]

lemma inv_eq (g : GL2 R) :
    (g⁻¹).mat = ((g.det⁻¹ : Rˣ) : R) • !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  rw [mat_inv, Matrix.inv_def, det_mat, Ring.inverse_unit, Matrix.adjugate_fin_two]

section

open scoped MatrixGroups

/-- Inclusion of SL₂. -/
def sl : SL(2, R) →* GL2 R := SpecialLinearGroup.toGL

@[simp] lemma mat_sl (g : SL(2, R)) : (sl g).mat = g := rfl

@[simp] lemma det_sl (g : SL(2, R)) : (sl g).det = 1 := by
  ext
  exact g.property

lemma sl_injective : Function.Injective (sl (R := R)) :=
  fun _ _ h => Subtype.ext (congrArg mat h)

lemma mem_range_sl (g : GL2 R) : g ∈ sl.range ↔ g.det = 1 := by
  constructor
  · rintro ⟨_, rfl⟩; exact det_sl _
  · intro h
    exact ⟨⟨g.mat, by rw [det_mat, h]; rfl⟩, mat_injective rfl⟩

end

end GL2

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
