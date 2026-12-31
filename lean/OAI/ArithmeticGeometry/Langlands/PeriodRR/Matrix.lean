module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Helpers for working in ambient rings, tracking matrices over subrings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix

variable {K L : Type} {m n k : Type}

section UnitMat

variable [CommRing K] [CommRing L] [Fintype n] [DecidableEq n]

/-- Shorthand to allow dot notation for inverse manipulations. -/
def UnitMat (X : Matrix n n K) : Prop := IsUnit X.det

omit [Fintype n] [DecidableEq n] in
theorem map_inj_mat {f : K →+* L} (hf : Function.Injective f)
    {X Y : Matrix m n K} (h : X.map f = Y.map f) : X = Y :=
  Matrix.map_injective hf h

omit [Fintype n] in
theorem map_one_mat (f : K →+* L) : (1 : Matrix n n K).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

theorem map_det_mat (f : K →+* L) (X : Matrix n n K) :
    f X.det = (X.map f).det :=
  f.map_det X

namespace UnitMat

variable {X Y : Matrix n n K}

theorem iff : UnitMat X ↔ IsUnit X := (X.isUnit_iff_isUnit_det).symm

theorem isUnit (h : UnitMat X) : IsUnit X := iff.mp h

theorem det (h : UnitMat X) : IsUnit X.det := h

theorem ne [Nontrivial K] (h : UnitMat X) : X.det ≠ 0 := h.det.ne_zero

theorem one : UnitMat (1 : Matrix n n K) := iff.mpr isUnit_one

theorem mul (h : UnitMat X) (h' : UnitMat Y) : UnitMat (X * Y) :=
  iff.mpr (h.isUnit.mul h'.isUnit)

theorem inv (h : UnitMat X) : UnitMat X⁻¹ :=
  X.isUnit_nonsing_inv_det h

theorem of_right (h : X * Y = 1) : UnitMat X := isUnit_det_of_right_inverse h

theorem of_left (h : Y * X = 1) : UnitMat X := isUnit_det_of_left_inverse h

theorem map (h : UnitMat X) (f : K →+* L) : UnitMat (X.map f) :=
  iff.mpr (h.isUnit.map f.mapMatrix)

theorem inv_mul (h : UnitMat X) : X⁻¹ * X = 1 := X.nonsing_inv_mul h

theorem mul_inv (h : UnitMat X) : X * X⁻¹ = 1 := X.mul_nonsing_inv h

theorem inv_inv (h : UnitMat X) : X⁻¹⁻¹ = X := X.nonsing_inv_nonsing_inv h

theorem mul_inv_left (h : UnitMat X) (Z : Matrix n m K) :
    X * (X⁻¹ * Z) = Z := X.mul_nonsing_inv_cancel_left Z h

theorem inv_mul_left (h : UnitMat X) (Z : Matrix n m K) :
    X⁻¹ * (X * Z) = Z := X.nonsing_inv_mul_cancel_left Z h

theorem mul_inv_right (h : UnitMat X) (Z : Matrix m n K) :
    Z * X * X⁻¹ = Z := X.mul_nonsing_inv_cancel_right Z h

theorem inv_mul_right (h : UnitMat X) (Z : Matrix m n K) :
    Z * X⁻¹ * X = Z := X.nonsing_inv_mul_cancel_right Z h

theorem cancel (h : UnitMat X) {Y Z : Matrix n m K} (e : X * Y = X * Z) : Y = Z := by
  rw [← h.inv_mul_left Y, e, h.inv_mul_left]

theorem cancel_right (h : UnitMat X) {Y Z : Matrix m n K} (e : Y * X = Z * X) : Y = Z := by
  rw [← h.mul_inv_right Y, e, h.mul_inv_right]

theorem map_inv (h : UnitMat X) (f : K →+* L) : X⁻¹.map f = (X.map f)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← Matrix.map_mul, h.inv_mul, map_one_mat])).symm

end UnitMat
end UnitMat

theorem UnitMat.of_ne [Field K] [Fintype n] [DecidableEq n] {X : Matrix n n K}
    (h : X.det ≠ 0) : UnitMat X := h.isUnit

theorem det_inv [Field K] [Fintype n] [DecidableEq n] (X : Matrix n n K) :
    X⁻¹.det = X.det⁻¹ := (det_nonsing_inv X).trans (Ring.inverse_eq_inv _)

section Lives

variable [CommRing K] [CommRing L] {R S : Subring K} {T : Subring L}

/-- All entries live over a given subring. -/
def Lives (R : Subring K) (X : Matrix m n K) : Prop := ∀ i j, X i j ∈ R

namespace Lives

variable {X Y : Matrix m n K}

theorem mono (h : Lives R X) (hle : R ≤ S) : Lives S X :=
  fun i j => hle (h i j)

theorem inf (h : Lives R X) (h' : Lives S X) : Lives (R ⊓ S) X :=
  fun i j => ⟨h i j, h' i j⟩

theorem left (h : Lives (R ⊓ S) X) : Lives R X := h.mono inf_le_left

theorem right (h : Lives (R ⊓ S) X) : Lives S X := h.mono inf_le_right

theorem map (h : Lives R X) {f : K →+* L} (hf : ∀ ⦃x⦄, x ∈ R → f x ∈ T) :
    Lives T (X.map f) := fun i j => hf (h i j)

theorem zero : Lives R (0 : Matrix m n K) := fun _ _ => R.zero_mem

theorem one [DecidableEq n] : Lives R (1 : Matrix n n K) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact R.one_mem
  · exact R.zero_mem

theorem mul [Fintype n] {Y : Matrix n k K} (h : Lives R X) (h' : Lives R Y) :
    Lives R (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact R.sum_mem (fun z _ => R.mul_mem (h i z) (h' z j))

theorem mulVec [Fintype n] (h : Lives R X) {x : n → K} (hx : ∀ j, x j ∈ R)
    (i : m) : (X *ᵥ x) i ∈ R :=
  R.sum_mem (fun j _ => R.mul_mem (h i j) (hx j))

theorem smul {r : K} (h : Lives R X) (hr : r ∈ R) : Lives R (r • X) :=
  fun i j => R.mul_mem hr (h i j)

theorem add (h : Lives R X) (h' : Lives R Y) : Lives R (X + Y) :=
  fun i j => R.add_mem (h i j) (h' i j)

theorem sub (h : Lives R X) (h' : Lives R Y) : Lives R (X - Y) :=
  fun i j => R.sub_mem (h i j) (h' i j)

theorem neg (h : Lives R X) : Lives R (-X) :=
  fun i j => R.neg_mem (h i j)

theorem range (f : K →+* L) (X : Matrix m n K) : Lives f.range (X.map f) :=
  fun i j => ⟨X i j, rfl⟩

theorem lift {f : K →+* L} {X : Matrix m n L} (h : Lives f.range X) :
    ∃ Y : Matrix m n K, Y.map f = X := by
  choose Y hY using h
  exact ⟨Matrix.of Y, Matrix.ext hY⟩

theorem subtype (h : Lives R X) : ∃ Y : Matrix m n R, Y.map R.subtype = X :=
  ⟨Matrix.of (fun i j => ⟨_, h i j⟩), rfl⟩

variable [Fintype n] [DecidableEq n] {X : Matrix n n K}

theorem det (h : Lives R X) : X.det ∈ R := by
  obtain ⟨Y, rfl⟩ := h.subtype
  rw [← map_det_mat]
  exact Y.det.property

theorem adjugate (h : Lives R X) : Lives R X.adjugate := by
  obtain ⟨Y, rfl⟩ := h.subtype
  change Lives R (R.subtype.mapMatrix Y).adjugate
  rw [← RingHom.map_adjugate]
  exact fun i j => (Y.adjugate i j).property

end Lives

variable [Fintype n] [DecidableEq n]

/-- Invertible over a subring. -/
structure GoodMat (R : Subring K) (X : Matrix n n K) : Prop where
  unit : UnitMat X
  lives : Lives R X
  lives_inv : Lives R X⁻¹

namespace GoodMat

variable {X Y : Matrix n n K}

theorem mono (h : GoodMat R X) (hle : R ≤ S) : GoodMat S X :=
  ⟨h.unit, h.lives.mono hle, h.lives_inv.mono hle⟩

theorem map (h : GoodMat R X) {f : K →+* L} (hf : ∀ ⦃x⦄, x ∈ R → f x ∈ T) :
    GoodMat T (X.map f) :=
  ⟨h.unit.map f, h.lives.map hf, (h.unit.map_inv f) ▸ h.lives_inv.map hf⟩

theorem one : GoodMat R (1 : Matrix n n K) :=
  ⟨.one, .one, by rw [inv_one]; exact .one⟩

theorem inv (h : GoodMat R X) : GoodMat R X⁻¹ :=
  ⟨h.unit.inv, h.lives_inv, by rw [h.unit.inv_inv]; exact h.lives⟩

theorem mul (h : GoodMat R X) (h' : GoodMat R Y) : GoodMat R (X * Y) :=
  ⟨h.unit.mul h'.unit, h.lives.mul h'.lives, by
    rw [Matrix.mul_inv_rev]
    exact h'.lives_inv.mul h.lives_inv⟩

theorem of_right (h : Lives R X) (h' : Lives R Y) (he : X * Y = 1) : GoodMat R X :=
  ⟨.of_right he, h, by rwa [inv_eq_right_inv he]⟩

theorem of_left (h : Lives R X) (h' : Lives R Y) (he : Y * X = 1) : GoodMat R X :=
  ⟨.of_left he, h, by rwa [inv_eq_left_inv he]⟩

theorem range (h : UnitMat X) (f : K →+* L) : GoodMat f.range (X.map f) :=
  ⟨h.map f, .range f X, (h.map_inv f) ▸ Lives.range f X⁻¹⟩

theorem lift {f : K →+* L} {X : Matrix n n L} (h : GoodMat f.range X)
    (hf : Function.Injective f) : ∃ Y : Matrix n n K, UnitMat Y ∧ Y.map f = X := by
  obtain ⟨Y, hY⟩ := h.lives.lift
  obtain ⟨Z, hZ⟩ := h.lives_inv.lift
  refine ⟨Y, .of_right (Y := Z) ?_, hY⟩
  apply map_inj_mat hf
  rw [Matrix.map_mul, hY, hZ, h.unit.mul_inv, map_one_mat]

end GoodMat
end Lives

variable [Field K] [Fintype n] [DecidableEq n] {R : Subring K} {X : Matrix n n K}

theorem Lives.inv (h : Lives R X) (hd : X.det⁻¹ ∈ R) : Lives R X⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjugate.smul hd

theorem GoodMat.of_det (h : UnitMat X) (hl : Lives R X) (hd : X.det⁻¹ ∈ R) :
    GoodMat R X :=
  ⟨h, hl, hl.inv hd⟩

end OAI.ArithmeticGeometry.Langlands.PeriodRR
