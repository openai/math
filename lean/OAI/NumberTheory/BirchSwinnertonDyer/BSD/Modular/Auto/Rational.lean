module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Basic.Real.Basic

/-!
# Rational positive GL₂ and rational cusps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto

namespace GL2

variable {K : Type*} [Field K] [DecidableEq K]

instance : MulAction (GL2 K) (OnePoint K) :=
  MulAction.compHom _ gl.toMonoidHom

/-- Cusp in homogeneous coordinates (arbitrary if both inputs zero). -/
def cuspOf (x y : K) : OnePoint K :=
  if y = 0 then ∞ else ↑(x/y)

@[simp] lemma cuspOf_one (x : K) : cuspOf x 1 = (x : OnePoint K) := by
  simp [cuspOf]

@[simp] lemma cuspOf_zero (x : K) : cuspOf x 0 = ∞ := by
  simp [cuspOf]

lemma smul_infty (g : GL2 K) :
    g • (∞ : OnePoint K) = cuspOf (g 0 0) (g 1 0) :=
  smul_infty_eq_ite g.gl

lemma smul_coe (g : GL2 K) (x : K) :
    g • (x : OnePoint K) = cuspOf (g 0 0 * x + g 0 1) (g 1 0 * x + g 1 1) :=
  smul_some_eq_ite (g := g.gl)

lemma smul_zero (g : GL2 K) :
    g • (↑(0 : K) : OnePoint K) = cuspOf (g 0 1) (g 1 1) := by
  simp [smul_coe]

@[simp] lemma smul_infty_eq (g : GL2 K) :
    g • (∞ : OnePoint K) = ∞ ↔ g 1 0 = 0 :=
  smul_infty_eq_self_iff (g := g.gl)

lemma cuspOf_scale (x y a : K) (ha : a ≠ 0) : cuspOf (x*a) (y*a) = cuspOf x y := by
  simp [cuspOf, ha, mul_div_mul_right _ _ ha]

lemma smul_cuspOf (g : GL2 K) {x y : K} (hne : x ≠ 0 ∨ y ≠ 0) :
    g • cuspOf x y =
      cuspOf (g 0 0 * x + g 0 1 * y) (g 1 0 * x + g 1 1 * y) := by
  by_cases hy : y = 0
  · subst y
    have hx := hne.resolve_right (not_not.mpr rfl)
    simp [smul_infty, cuspOf_scale _ _ x hx]
  · calc
      _ = g • (↑(x/y) : OnePoint K) := by simp [cuspOf, hy]
      _ = _ := by
        rw [smul_coe, ← cuspOf_scale _ _ y hy]
        simp [add_mul, mul_assoc, hy]

lemma map_smul {L : Type*} [Field L] [DecidableEq L] (f : K →+* L)
    (g : GL2 K) (x : OnePoint K) :
    OnePoint.map f (g • x) = map f g • OnePoint.map f x :=
  OnePoint.map_smul f g.gl x

@[simp] lemma scalar_smul (a : Kˣ) (x : OnePoint K) :
    scalar a • x = x := by
  cases x
  · simp
  · simp [smul_coe, cuspOf]

end GL2

/-- Positive-determinant rational GL₂. -/
def GQ : Type := GLPos (Fin 2) ℚ

namespace GQ

instance : Group GQ := inferInstanceAs (Group (GLPos (Fin 2) ℚ))
instance : Inhabited GQ := ⟨1⟩

def toGL : GQ →* GL2 ℚ := (GLPos (Fin 2) ℚ).subtype

def gl : GQ →* GL (Fin 2) ℚ := toGL

def mat (g : GQ) : Matrix (Fin 2) (Fin 2) ℚ := g.toGL.mat

instance : CoeFun GQ (fun _ => Fin 2 → Fin 2 → ℚ) := ⟨fun g => g.mat⟩

lemma toGL_injective : Function.Injective toGL :=
  Subtype.val_injective

lemma mat_injective : Function.Injective mat :=
  GL2.mat_injective.comp toGL_injective

@[ext] lemma ext {g h : GQ} (he : ∀ i j, g i j = h i j) : g = h :=
  mat_injective (Matrix.ext he)

def det : GQ →* ℚ :=
  ((Units.coeHom ℚ).comp GL2.det).comp toGL

lemma det_pos (g : GQ) : 0 < g.det :=
  (mem_glpos g.gl).mp g.2

lemma det_eq (g : GQ) : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
  GL2.det_eq g.toGL

lemma det_mat (g : GQ) : g.mat.det = g.det := rfl

@[simp] lemma mat_toGL (g : GQ) : g.toGL.mat = g.mat := rfl

lemma mat_one : (1 : GQ).mat = 1 := rfl

lemma mat_mul (g h : GQ) : (g*h).mat = g.mat * h.mat := rfl

@[simp] lemma one_apply (i j) : (1 : GQ) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

lemma mul_apply (g h : GQ) (i j) :
    (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j :=
  GL2.mul_apply g.toGL h.toGL i j

lemma mat_inv (g : GQ) : (g⁻¹).mat = g.mat⁻¹ :=
  GL2.mat_inv g.toGL

lemma inv_eq (g : GQ) :
    (g⁻¹).mat = g.det⁻¹ • !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  change (g.toGL⁻¹).mat = _
  rw [GL2.inv_eq, Units.val_inv_eq_inv_val]
  rfl

def ofGL (g : GL2 ℚ) (h : 0 < (g.det : ℚ)) : GQ :=
  ⟨g, (mem_glpos _).mpr h⟩

@[simp] lemma toGL_ofGL (g : GL2 ℚ) (h) : (ofGL g h).toGL = g := rfl

def mk (m : Matrix (Fin 2) (Fin 2) ℚ) (h : 0 < m.det) : GQ :=
  ofGL (GL2.mk m (isUnit_iff_ne_zero.mpr h.ne')) h

@[simp] lemma mat_mk (m : Matrix (Fin 2) (Fin 2) ℚ) (h) : (mk m h).mat = m := rfl

def of (a b c d : ℚ) (h : 0 < a*d-b*c) : GQ :=
  mk !![a, b; c, d] (by simpa [det_fin_two] using h)

@[simp] lemma mat_of (a b c d : ℚ) (h) :
    (of a b c d h).mat = !![a, b; c, d] := rfl

def sl : SL(2, ℚ) →* GQ :=
  SpecialLinearGroup.toGLPos

@[simp] lemma mat_sl (g : SL(2, ℚ)) : (sl g).mat = g := rfl
@[simp] lemma det_sl (g : SL(2, ℚ)) : (sl g).det = 1 := g.property

def int : SL(2, ℤ) →* GQ :=
  sl.comp (SpecialLinearGroup.map (Int.castRingHom ℚ))

@[simp] lemma int_apply (g : SL(2, ℤ)) (i j) : int g i j = g i j := rfl
@[simp] lemma det_int (g : SL(2, ℤ)) : (int g).det = 1 := det_sl _

lemma int_injective : Function.Injective int :=
  fun _ _ h => Matrix.SpecialLinearGroup.ext _ _ fun i j =>
    Int.cast_injective (α := ℚ) (congrArg (fun g : GQ => g i j) h)

/-- Scalar matrices. -/
def scalar : ℚˣ →* GQ where
  toFun a := ofGL (GL2.scalar a) (by
    rw [GL2.det_scalar, Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero a.ne_zero)
  map_one' := toGL_injective (map_one GL2.scalar)
  map_mul' a b := toGL_injective (map_mul GL2.scalar a b)

@[simp] lemma toGL_scalar (a : ℚˣ) :
    (scalar a).toGL = GL2.scalar a := rfl

@[simp] lemma scalar_apply (a : ℚˣ) (i j) :
    scalar a i j = if i=j then (a : ℚ) else 0 :=
  GL2.scalar_apply a i j

lemma scalar_commute (a : ℚˣ) (g : GQ) : Commute (scalar a) g :=
  toGL_injective (GL2.scalar_commute a g.toGL)

/-- Diagonal matrix. -/
def diag (a d : ℚ) (h : 0 < a*d) : GQ :=
  of a 0 0 d (by simpa using h)

@[simp] lemma mat_diag (a d : ℚ) (h) :
    (diag a d h).mat = !![a, 0; 0, d] := rfl

@[simp] lemma det_diag (a d : ℚ) (h) :
    (diag a d h).det = a*d := by simp [det_eq]

lemma diag_mul (a d a' d' : ℚ) (h : 0 < a*d) (h' : 0 < a'*d') :
    diag a d h * diag a' d' h' = diag (a*a') (d*d') (by rw [mul_mul_mul_comm]; exact mul_pos h h') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply]

/-- Upper unitriangular matrix. -/
def upper (x : ℚ) : GQ :=
  ofGL (GL2.upper x) (by simp)

@[simp] lemma mat_upper (x : ℚ) :
    (upper x).mat = !![1, x; 0, 1] := rfl

@[simp] lemma toGL_upper (x : ℚ) :
    (upper x).toGL = GL2.upper x := rfl

@[simp] lemma det_upper (x : ℚ) :
    (upper x).det = 1 := by simp [det_eq]

@[simp] lemma upper_zero : upper 0 = 1 :=
  toGL_injective GL2.upper_zero

lemma upper_add (x y : ℚ) : upper (x+y) = upper x * upper y :=
  toGL_injective (GL2.upper_add x y)

@[simp] lemma inv_upper (x : ℚ) :
    (upper x)⁻¹ = upper (-x) := toGL_injective (GL2.inv_upper x)

/-- Lower unitriangular matrix. -/
def lower (x : ℚ) : GQ :=
  ofGL (GL2.lower x) (by simp)

@[simp] lemma mat_lower (x : ℚ) :
    (lower x).mat = !![1, 0; x, 1] := rfl

@[simp] lemma toGL_lower (x : ℚ) :
    (lower x).toGL = GL2.lower x := rfl

@[simp] lemma det_lower (x : ℚ) :
    (lower x).det = 1 := by simp [det_eq]

@[simp] lemma lower_zero : lower 0 = 1 :=
  toGL_injective GL2.lower_zero

lemma lower_add (x y : ℚ) : lower (x+y) = lower x * lower y :=
  toGL_injective (GL2.lower_add x y)

@[simp] lemma inv_lower (x : ℚ) :
    (lower x)⁻¹ = lower (-x) := toGL_injective (GL2.inv_lower x)

/-- Standard rotation. -/
def rot : GQ := int ModularGroup.S

@[simp] lemma mat_rot :
    rot.mat = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, ModularGroup.coe_S]

@[simp] lemma det_rot : rot.det = 1 := det_int _

/-- Map to the real group. -/
def real : GQ →* GL (Fin 2) ℝ :=
  (GeneralLinearGroup.map (Rat.castHom ℝ)).comp gl

@[simp] lemma real_apply (g : GQ) (i j) :
    g.real i j = g i j := rfl

lemma real_injective : Function.Injective real := by
  intro g h he
  exact ext fun i j => Rat.cast_injective (α := ℝ) (congrArg (fun m : GL (Fin 2) ℝ => m i j) he)

lemma det_real (g : GQ) : (g.real.det : ℝ) = g.det := by
  change g.real.val.det = _
  simp [det_fin_two, det_eq]

lemma det_real_pos (g : GQ) : 0 < (g.real.det : ℝ) := by
  rw [det_real]
  exact_mod_cast g.det_pos

lemma real_int (g : SL(2, ℤ)) : (int g).real = g.mapGL ℝ := by
  ext i j
  simp

instance : MulAction GQ (OnePoint ℚ) :=
  MulAction.compHom _ toGL

lemma smul_infty (g : GQ) :
    g • (∞ : OnePoint ℚ) = GL2.cuspOf (g 0 0) (g 1 0) :=
  GL2.smul_infty g.toGL

lemma smul_coe (g : GQ) (x : ℚ) :
    g • (x : OnePoint ℚ) = GL2.cuspOf (g 0 0 * x + g 0 1) (g 1 0 * x + g 1 1) :=
  GL2.smul_coe g.toGL x

lemma smul_zero (g : GQ) :
    g • (↑(0 : ℚ) : OnePoint ℚ) = GL2.cuspOf (g 0 1) (g 1 1) :=
  GL2.smul_zero g.toGL

lemma smul_cuspOf (g : GQ) {x y : ℚ} (hne : x ≠ 0 ∨ y ≠ 0) :
    g • GL2.cuspOf x y =
      GL2.cuspOf (g 0 0 * x + g 0 1 * y) (g 1 0 * x + g 1 1 * y) :=
  GL2.smul_cuspOf g.toGL hne

@[simp] lemma smul_infty_eq (g : GQ) :
    g • (∞ : OnePoint ℚ) = ∞ ↔ g 1 0 = 0 :=
  GL2.smul_infty_eq g.toGL

lemma map_real_smul (g : GQ) (x : OnePoint ℚ) :
    OnePoint.map (Rat.cast : ℚ → ℝ) (g • x) = g.real • OnePoint.map Rat.cast x :=
  OnePoint.map_smul (Rat.castHom ℝ) g.gl x

@[simp] lemma scalar_smul (a : ℚˣ) (x : OnePoint ℚ) :
    scalar a • x = x :=
  GL2.scalar_smul a x

@[simp] lemma rot_infty :
    rot • (∞ : OnePoint ℚ) = (↑(0 : ℚ) : OnePoint ℚ) := by simp [smul_infty]

@[simp] lemma rot_zero :
    rot • (↑(0 : ℚ) : OnePoint ℚ) = ∞ := by simp [smul_zero]

/-
`exists_int` adapts (with changes) the short proof in
`OnePoint.exists_mem_SL2` (Mathlib/NumberTheory/ModularForms/Cusps.lean).
Credit notice for the source only (not authors of this file);
license copy `LICENSE` at the repository root:

Copyright (c) 2025 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
/-- Every rational cusp comes from ∞ by SL₂(ℤ). -/
lemma exists_int (x : OnePoint ℚ) :
    ∃ g, int g • (∞ : OnePoint ℚ) = x := by
  cases x with
  | infty => exact ⟨1, by simp⟩
  | coe q =>
    obtain ⟨g, h₁, h₂⟩ := q.isCoprime_num_den.exists_SL2_col 0
    exact ⟨g, by simp [smul_infty, h₁, h₂, GL2.cuspOf, Rat.num_div_den]⟩

/-- Transitivity on ordered distinct pairs. -/
lemma exists_pair {x y : OnePoint ℚ} (hne : x ≠ y) :
    ∃ r : GQ, r • (∞ : OnePoint ℚ) = x ∧ r • (↑(0 : ℚ) : OnePoint ℚ) = y := by
  obtain ⟨g, rfl⟩ := exists_int x
  cases h : (int g)⁻¹ • y with
  | infty => exact (hne (by rw [← h, smul_inv_smul])).elim
  | coe z =>
    refine ⟨int g * upper z, ?_, ?_⟩
    · rw [mul_smul]; congr 1; simp
    · rw [mul_smul, smul_eq_iff_eq_inv_smul, h]
      simp [smul_zero]

end GQ

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
