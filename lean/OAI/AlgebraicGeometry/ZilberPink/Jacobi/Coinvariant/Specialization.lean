module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import OAI.LinearAlgebra.Matrix.WeightAdaptedMinor
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Basic.Complex.Basic

/-!
# Adapted bases for a family of filtered quotients

Apply prior weight pivot lemma over the ring of functions,
to pick simultaneously in a family (adaptation not losing
its grading wherever the chosen columns project to a basis).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Matrix Set

variable {n : Type} [Fintype n] [DecidableEq n]

variable {m : Type}

def pluck (R : Type) [CommRing R] (f : m → n) : Matrix n m R :=
  (1 : Matrix n n R).submatrix id f

variable {R S : Type} [CommRing R] [CommRing S]

omit [Fintype n] in
lemma map_pluck (σ : R →+* S) (f : m → n) :
    (pluck R f).map σ = pluck S f := by
  ext
  simp [pluck,Matrix.one_apply,apply_ite σ]

lemma mul_pluck {l : Type} (A : Matrix l n R) (f : m → n) :
    A * pluck R f = A.submatrix id f :=
  mul_submatrix_one (.refl _) f A

omit [Fintype n] in
lemma pluck_filtered (g : n → ℤ) (f : m → n) :
    ShiftGE g (g ∘ f) 0 (pluck R f) := by
  intro i j h
  dsimp only [Function.comp_apply] at h
  have : i ≠ f j := by rintro rfl; omega
  simp [pluck,this]

variable [Fintype m] [DecidableEq m]

private lemma weigh [Nontrivial R] (g : n → ℤ)
    (A : Matrix m n R) (P : Matrix n m R) (s : A * P = 1) :
    ∃ f : m → n,
      let C := A * pluck R f
      C.det ≠ 0 ∧ ShiftGE (g ∘ f) g 0 (C.adjugate * A) := by
  obtain ⟨f,h⟩ := OAI.LinearAlgebra.Matrix.exists_weightAdaptedMinor (-g) Aᵀ Pᵀ
    (by rw [← transpose_mul,s,transpose_one])
  refine ⟨f,?_,fun i j l => ?_⟩
  · rw [mul_pluck,← det_transpose]
    exact h.det_ne_zero
  rw [mul_pluck,← transpose_apply (_ * A),transpose_mul,adjugate_transpose]
  exact h.zero_of_lt_weight _ _ (neg_lt_neg (sub_neg.mp l))

lemma pivotFamily {Y : Type} [Nonempty Y] (g : n → ℤ) (F : Y → Matrix m n ℂ)
    (s : ∀ y, Function.Surjective (F y).mulVec) :
    ∃ f : m → n, (∃ y, IsUnit (F y * pluck ℂ f)) ∧
      ∀ y, ShiftGE (g ∘ f) g 0 ((F y * pluck ℂ f)⁻¹ * F y) := by
  choose B e using fun y => mulVec_surjective_iff_exists_right_inverse.mp (s y)
  let A := Matrix.of (fun i j y => F y i j)
  let ev := Pi.evalRingHom (fun _ : Y => ℂ)
  have h : A * Matrix.of (fun i j y => B y i j) = 1 := by
    ext i j y
    change (ev y).mapMatrix (A * Matrix.of (fun i j y => B y i j)) i j = (ev y).mapMatrix 1 i j
    rw [map_one, RingHom.mapMatrix_apply,Matrix.map_mul]
    exact congrArg (fun M => M i j) (e y)

  obtain ⟨f,ne,shift⟩ := weigh g A _ h
  let C := A * pluck _ f
  have eq (y) : (ev y).mapMatrix C = F y * pluck ℂ f := by
    rw [RingHom.mapMatrix_apply,Matrix.map_mul,map_pluck]
    rfl

  refine ⟨f,?_,fun y => ?_⟩
  · obtain ⟨y,hy⟩ := Function.ne_iff.mp ne
    refine ⟨y,?_⟩
    rw [← eq,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hy
  rw [Matrix.inv_def,Matrix.smul_mul,← eq,← RingHom.map_adjugate]
  apply ShiftGE.smul
  change ShiftGE _ _ _ (C.adjugate.map (ev y) * A.map (ev y))

  rw [← Matrix.map_mul]
  intro i j l
  rw [map_apply,shift l,map_zero]

lemma picked (F : Matrix m n ℂ) (s : Function.Surjective F.mulVec) :
    ∃ f : m → n, IsUnit (F * pluck ℂ f) := by
  obtain ⟨f,⟨_,u⟩,_⟩ := pivotFamily 0 (fun _ : Unit => F) (fun _ => s)
  exact ⟨f,u⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
