module

public import Mathlib.Algebra.Order.Star.Real
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.State
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

/-- Two-block tests. We allow nonsymmetric matrices (only the symmetric part
is significant). For matrix-valued tests use `open scoped Matrix.Norms.Elementwise`. -/
abbrev Test (ι : Type) := Fin 2 → Matrix ι ι ℝ

variable {ι : Type}

/-- Symmetric part. -/
def sym : Test ι →ₗ[ℝ] Test ι where
  toFun X b := (2:ℝ)⁻¹ • (X b + (X b)ᵀ)
  map_add' X Y := by ext; simp; ring
  map_smul' c X := by ext; simp; ring

lemma sym_apply (X : Test ι) (b : Fin 2) :
    sym X b = (2:ℝ)⁻¹ • (X b + (X b)ᵀ) := rfl

/-- The cone of tests with psd symmetric parts. -/
def tests (ι : Type) : Set (Test ι) := {X | ∀ b, (sym X b).PosSemidef}

/-- The elementary probe. -/
def probe (b : Fin 2) (x : ι → ℝ) : Test ι :=
  fun a => if a = b then vecMulVec x x else 0

/-- The polarization. -/
def mix (b : Fin 2) (x y : ι → ℝ) : Test ι :=
  sym fun a => if a = b then vecMulVec x y else 0

section
variable (X : Test ι) (b : Fin 2) (x y z : ι → ℝ) (r : ℝ)

@[simp] lemma transpose_sym : (sym X b)ᵀ = sym X b := by
  simp [sym_apply, add_comm]

lemma hermitian_sym : (sym X b).IsHermitian := by simp [IsHermitian]

@[simp] lemma sym_sym : sym (sym X) = sym X := by
  ext c; simp [sym_apply]; ring

@[simp] lemma sym_one [DecidableEq ι] : sym (1 : Test ι) = 1 := by
  ext c; simp [sym_apply]; ring

@[simp] lemma sym_probe : sym (probe b x) = probe b x := by
  ext c; by_cases h : c=b <;> simp [h, sym_apply, probe]; ring

@[simp] lemma sym_mix : sym (mix b x y) = mix b x y := sym_sym _

@[simp] lemma sym_mem_tests : sym X ∈ tests ι ↔ X ∈ tests ι := by simp [tests]

lemma probe_mem [Fintype ι] : probe b x ∈ tests ι := by
  intro c
  rw [sym_probe]
  by_cases h : c=b
  · simpa [probe,h] using posSemidef_vecMulVec_self_star x
  · simp [probe,h,PosSemidef.zero]

lemma probe_apply (c : Fin 2) : probe b x c = if c=b then vecMulVec x x else 0 := rfl

lemma mix_apply (c : Fin 2) : mix b x y c =
    if c=b then (2:ℝ)⁻¹ • (vecMulVec x y + vecMulVec y x) else 0 := by
  by_cases h : c=b <;> simp [mix, sym_apply,h]

@[simp] lemma mix_self : mix b x x = probe b x := sym_probe ..

lemma mix_comm : mix b x y = mix b y x := by
  funext c; simp [mix_apply, add_comm]

@[simp] lemma mix_add1 : mix b (x+y) z = mix b x z + mix b y z := by
  ext c; by_cases h : c=b <;> simp [mix_apply,h,vecMulVec_apply]; ring
@[simp] lemma mix_add2 : mix b z (x+y) = mix b z x + mix b z y := by
  rw [mix_comm, mix_add1]
  simp only [mix_comm b _ z]

@[simp] lemma mix_smul1 : mix b (r • x) z = r • mix b x z := by
  ext c; by_cases h : c=b <;> simp [mix_apply,h]; ring
@[simp] lemma mix_smul2 : mix b z (r • x) = r • mix b z x := by
  rw [mix_comm, mix_smul1]
  simp only [mix_comm b _ z]

@[simp] lemma mix_sub1 : mix b (x-y) z = mix b x z - mix b y z := by
  ext c; by_cases h : c=b <;> simp [mix_apply,h,vecMulVec_apply]; ring
@[simp] lemma mix_sub2 : mix b z (x-y) = mix b z x - mix b z y := by
  rw [mix_comm, mix_sub1]
  simp only [mix_comm b _ z]

@[simp] lemma mix_neg1 : mix b (-x) z = -mix b x z := by
  ext c; by_cases h : c=b <;> simp [mix_apply,h]; ring
@[simp] lemma mix_neg2 : mix b z (-x) = -mix b z x := by
  rw [mix_comm, mix_neg1]
  simp only [mix_comm b _ z]

@[simp] lemma mix_zero1 : mix b 0 z = 0 := by
  ext c; by_cases h : c=b <;> simp [mix_apply,h]
@[simp] lemma mix_zero2 : mix b z 0 = 0 := by
  rw [mix_comm, mix_zero1]

@[simp] lemma probe_smul : probe b (r • x) = r^2 • probe b x := by
  simp only [←mix_self, mix_smul1, mix_smul2, sq, mul_smul]

@[simp] lemma probe_zero : probe b (0 : ι → ℝ) = 0 := by rw [←mix_self, mix_zero1]
@[simp] lemma probe_neg : probe b (-x) = probe b x := by
  simp only [←mix_self, mix_neg1, mix_neg2, neg_neg]

lemma probe_add : probe b (x+y) = probe b x + probe b y + (2:ℝ) • mix b x y := by
  rw [←mix_self, mix_add1]
  simp only [mix_add2, mix_self, mix_comm b y x, two_smul ℝ]
  abel

lemma probe_sub : probe b (x-y) = probe b x + probe b y - (2:ℝ) • mix b x y := by
  simp [sub_eq_add_neg, probe_add]


lemma mix_polar : mix b x y =
    (2:ℝ)⁻¹ • (probe b (x+y) - probe b x - probe b y) := by
  rw [probe_add]; ext; simp; ring

lemma mix_sum1 {α : Type*} (s : Finset α) (x : α → ι → ℝ) :
    mix b (∑ i ∈ s, x i) y = ∑ i ∈ s, mix b (x i) y := by
  classical induction s using Finset.induction_on <;> simp_all

lemma mix_sum2 {α : Type*} (s : Finset α) (y : α → ι → ℝ) :
    mix b x (∑ i ∈ s, y i) = ∑ i ∈ s, mix b x (y i) := by
  rw [mix_comm, mix_sum1]; simp only [mix_comm b _ x]

end

section
variable {j k : Type} [Fintype j]

/-- A block-linear change of variables. -/
def substitute (C : Fin 2 → Matrix ι j ℝ) : Test j →ₗ[ℝ] Test ι where
  toFun X b := C b * X b * (C b)ᵀ
  map_add' X Y := by funext; simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by funext; simp

variable (C : Fin 2 → Matrix ι j ℝ)

lemma substitute_apply (X : Test j) (b : Fin 2) :
    substitute C X b = C b * X b * (C b)ᵀ := rfl

lemma substitute_comp [Fintype k] (D : Fin 2 → Matrix j k ℝ) (X : Test k) :
    substitute C (substitute D X) = substitute (fun b => C b * D b) X := by
  funext; simp [substitute_apply, Matrix.mul_assoc]

@[simp] lemma substitute_one [DecidableEq j] (X : Test j) : substitute 1 X = X := by
  funext; simp [substitute_apply]

lemma substitute_sym (X : Test j) :
    substitute C (sym X) = sym (substitute C X) := by
  funext; simp [substitute_apply, sym_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  ring

lemma substitute_mem [Fintype ι] {X : Test j} (h : X ∈ tests j) :
    substitute C X ∈ tests ι := by
  intro b
  rw [←substitute_sym, substitute_apply]
  simpa using (h b).mul_mul_conjTranspose_same (C b)

variable (b : Fin 2) (x y : j → ℝ)

@[simp] lemma substitute_probe :
    substitute C (probe b x) = probe b (C b *ᵥ x) := by
  funext c
  by_cases h : c=b <;> simp [substitute_apply, probe_apply, h, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

@[simp] lemma substitute_mix :
    substitute C (mix b x y) = mix b (C b *ᵥ x) (C b *ᵥ y) := by
  simp [mix_polar, mulVec_add]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
