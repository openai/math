module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Grading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.NilpotentExponential
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Snapshot local builder, native
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

@[ext]
structure PointComparison (i : Type) [Fintype i] [DecidableEq i] where
  P : GL i ℂ
  M : MHS i
  tr : GL i ℚ_[2]
  N : Matrix i i ℚ
  nil : IsNilpotent N

namespace PointComparison

variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
variable (X : PointComparison i) (Y : PointComparison j)
variable {K : Type} [Field K] [CharZero K]

def H : GL i ℂ := X.M.mu twoU

def flow (z : K) : GL i K := nilExp (z • X.N.map (algebraMap ℚ K))

def spin (z : ℂ) := X.flow z

def move (n : ℤ) := X.flow (-n : ℚ_[2]) * X.tr

def unit : PointComparison Unit where
  P := 1
  M := MHS.step _ 0
  tr := 1
  N := 0
  nil := .zero

def sum : PointComparison (i ⊕ j) where
  P := glSum (X.P,Y.P)
  M := X.M.sum Y.M
  tr := glSum (X.tr,Y.tr)
  N := fromBlocks X.N 0 0 Y.N
  nil := nil_sum X.nil Y.nil

def tensor : PointComparison (i × j) where
  P := glTens (X.P,Y.P)
  M := X.M.tens Y.M
  tr := glTens (X.tr,Y.tr)
  N := X.N ⊗ₖ 1 + 1 ⊗ₖ Y.N
  nil := (nilExp_tensor X.nil Y.nil).1

def dual : PointComparison i where
  P := glDual X.P
  M := X.M.dual
  tr := glDual X.tr
  N := -X.Nᵀ
  nil := (nil_transpose X.nil).neg

lemma H_unit : unit.H = 1 := by
  apply Units.ext
  simp [H,unit,MHS.mu_apply,MHS.step_action,hodgeChar]

lemma H_sum : (X.sum Y).H = glSum (X.H,Y.H) := X.M.sum_action Y.M _
lemma H_tensor : (X.tensor Y).H = glTens (X.H,Y.H) := X.M.tens_action Y.M _
lemma H_dual : X.dual.H = glDual X.H := X.M.dual_action _

lemma flow_zero (z : K) (h : X.N = 0) : X.flow z = 1 := by simp [flow,h]

lemma nil_K : IsNilpotent (X.N.map (algebraMap ℚ K)) :=
  X.nil.map (algebraMap ℚ K).mapMatrix

lemma flow_sum (z : K) : (X.sum Y).flow z = glSum (X.flow z,Y.flow z) := by
  unfold flow
  rw [← nilExp_sum (X.nil_K.smul _) (Y.nil_K.smul _)]
  simp [sum,fromBlocks_map,fromBlocks_smul]

lemma flow_tensor (z : K) : (X.tensor Y).flow z = glTens (X.flow z,Y.flow z) := by
  unfold flow
  rw [← (nilExp_tensor (X.nil_K.smul _) (Y.nil_K.smul _)).2]
  congr 1
  ext s t
  by_cases h : s.1 = t.1 <;> by_cases k : s.2 = t.2 <;>
    simp [tensor, Matrix.one_apply, h,k, mul_add]

lemma flow_dual (z : K) : X.dual.flow z = glDual (X.flow z) := by
  unfold flow
  rw [← nilExp_dual (X.nil_K.smul _)]
  congr 1
  ext
  simp [dual]

lemma move_unit (n) : unit.move n = 1 := by
  rw [move, flow_zero _ _ rfl]
  exact _root_.one_mul _

lemma move_sum (n) : (X.sum Y).move n = glSum (X.move n,Y.move n) := by
  simp only [move, flow_sum]
  simp only [sum, ← _root_.map_mul]
  rfl

lemma move_tensor (n) : (X.tensor Y).move n = glTens (X.move n,Y.move n) := by
  simp only [move, flow_tensor]
  simp only [tensor, ← _root_.map_mul]
  rfl

lemma move_dual (n) : X.dual.move n = glDual (X.move n) := by
  simp only [move, flow_dual, _root_.map_mul]
  rfl

lemma H_sq {b} (h : X.M.IsHom Y.M b) :
    b * X.H.val = Y.H.val * b := h.comm _

lemma flow_sq {b : Matrix j i ℚ} (h : b * X.N = Y.N * b) (z : K) :
    b.map (algebraMap ℚ K) * (X.flow z).val =
      (Y.flow z).val * b.map (algebraMap ℚ K) := by
  apply nilExp_sq (X.nil_K.smul _) (Y.nil_K.smul _)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, h, Matrix.map_mul]

lemma move_sq {b : Matrix j i ℚ} {d} (h : b * X.N = Y.N * b)
    (g : b.map (algebraMap ℚ ℚ_[2]) * X.tr.val = Y.tr.val * d) (n) :
    b.map (algebraMap ℚ ℚ_[2]) * (X.move n).val = (Y.move n).val * d := by
  unfold move
  rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, flow_sq X Y h, Matrix.mul_assoc,
    g, Matrix.mul_assoc]

lemma flow_sub (z : K) :
    ∃ B, (X.flow z).val - 1 = X.N.map (algebraMap ℚ K) * B :=
  nilExp_sub X.nil_K z

lemma move_sub (n : ℤ) :
    ∃ B, (X.move n).val - X.tr.val = X.N.map (algebraMap ℚ ℚ_[2]) * B := by
  obtain ⟨B,h⟩ := X.flow_sub (-n : ℚ_[2])
  refine ⟨B*X.tr.val,?_⟩
  rw [← Matrix.mul_assoc, ← h, Matrix.sub_mul, Matrix.one_mul]
  rfl

lemma spin_exp (z) :
    (X.spin z).val = NormedSpace.exp (z • X.N.map (algebraMap ℚ ℂ)) :=
  -- cf OAI.NumberTheory.Transcendence.IteratedPeriods.MonLog exp_eq_nil
  (nilExp_val_sum (X.nil_K.smul z)).trans
    (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp (X.nil_K.smul z))).symm

lemma move_turn (T : GL i ℚ)
    (h : NormedSpace.exp (X.N.map (algebraMap ℚ ℂ)) = T.val.map (algebraMap ℚ ℂ))
    (n : ℤ) :
    X.move n = GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) T ^ (-n) * X.tr := by
  have c : nilExp X.N = T := by
    apply Units.ext
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    have := X.spin_exp 1
    rw [spin,flow,one_smul,h,nilExp_map] at this
    exact this
  rw [move,flow, ← Int.cast_neg, nilExp_int X.nil_K, nilExp_map, c]

end PointComparison
end OAI.AlgebraicGeometry.ZilberPink.Availability
