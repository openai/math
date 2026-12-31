module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CenterPart
public import OAI.NumberTheory.Langlands.LatticeModifications.Matrix
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Weights
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic

/-!
# Realization of tensors by correspondences

Spec for cyc:tensor. `μ'` is localization in the exterior basis;
we work with the relation of a correspondence `α` being middle
and having `μ' = f`, for rational `f`. We use fixed-point
restriction coordinates (`Corr.loc`) before basis change.

We will show this relation gives (on intertwiners) a linear
tensor-preserving assignment over ℚ, whose action can be extended
linearly to complex intertwiners. No need to construct a complex
correspondence space here, since each such action is expressed
as a finite linear combination.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]

variable (p k A B) in
/-- Middle correspondences. -/
def midCorr : Submodule ℚ (Corr p k A B) :=
  centerPart (Op.graded _) ((wordDim A : ℤ) - wordDim B)

def IsMid (α : Corr p k A B) : Prop := α ∈ midCorr p k A B

lemma isMid_iff {α : Corr p k A B} :
    IsMid α ↔ α = 0 ∨ ∃ i : ℤ, 2 * i = (wordDim A : ℤ) - wordDim B ∧ α.HasDegree i :=
  mem_centerPart

theorem IsMid.of {α : Corr p k A B} {i : ℤ} (ha : α.HasDegree i)
    (hi : 2 * i = (wordDim A : ℤ) - wordDim B) : IsMid α :=
  isMid_iff.mpr (Or.inr ⟨_, hi, ha⟩)

lemma IsMid.degree {α : Corr p k A B} (h : IsMid α) :
    α.HasDegree (((wordDim A : ℤ) - wordDim B) / 2) :=
  centerPart_le h

lemma isMid_id : IsMid (Corr.id p k A) :=
  .of Corr.id_degree (by omega)

lemma isMid_zero : IsMid (0 : Corr p k A B) := Submodule.zero_mem _

lemma IsMid.add {α β : Corr p k A B} (ha : IsMid α) (hb : IsMid β) :
    IsMid (α + β) :=
  Submodule.add_mem _ ha hb

lemma IsMid.smul (c : ℚ) {α : Corr p k A B} (ha : IsMid α) :
    IsMid (c • α) :=
  Submodule.smul_mem _ _ ha

lemma IsMid.thenCorr {α : Corr p k A B} {β : Corr p k B C}
    (ha : IsMid α) (hb : IsMid β) : IsMid (Corr.thenCorr α β) := by
  rcases isMid_iff.mp ha with rfl|⟨i, hi, ha'⟩
  · simp [isMid_zero]
  rcases isMid_iff.mp hb with rfl|⟨j, hj, hb'⟩
  · simp [isMid_zero]
  exact .of (Corr.thenCorr_degree ha' hb') (by omega)

lemma IsMid.tensor {α : Corr p k A B} {β : Corr p k A' B'}
    (ha : IsMid α) (hb : IsMid β) : IsMid (Corr.tensor α β) := by
  rcases isMid_iff.mp ha with rfl|⟨i, hi, ha'⟩
  · simp [isMid_zero]
  rcases isMid_iff.mp hb with rfl|⟨j, hj, hb'⟩
  · simp [isMid_zero]
  exact .of (Corr.tensor_degree ha' hb') (by rw [wordDim_append, wordDim_append]; omega)

lemma IsMid.transpose [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [PairProper p k n E] {α : Corr p k A B}
    (ha : IsMid α) : IsMid (Corr.transpose α) := by
  rcases isMid_iff.mp ha with rfl|⟨i, hi, ha'⟩
  · simp [isMid_zero]
  exact .of (Corr.transpose_degree ha') (by omega)

variable [CorrMatrix p k n E]

structure Realizes (α : Corr p k A B) (f : Mat A B ℚ) : Prop where
  mid : IsMid α
  loc (b : Idxs B) (a : Idxs A) :
    Corr.loc α b a = (f b a : Fix.Frac n E ℚ) *
      basisFactor (Fix.z ℚ) b / basisFactor (Fix.z ℚ) a

lemma Realizes.unique [ChainOrientation p k n E] [CorrMatrixLaws p k n E]
    {α β : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) (hb : Realizes β f) : α = β :=
  CorrMatrixLaws.inj ha.mid.degree hb.mid.degree
    (Matrix.ext fun b a => by rw [ha.loc, hb.loc])

lemma realizes_zero : Realizes (0 : Corr p k A B) 0 :=
  ⟨isMid_zero, fun _ _ => by simp⟩

lemma Realizes.add {α β : Corr p k A B} {f g : Mat A B ℚ}
    (ha : Realizes α f) (hb : Realizes β g) : Realizes (α + β) (f + g) :=
  ⟨ha.mid.add hb.mid, fun b a => by simp [ha.loc, hb.loc, add_mul, add_div]⟩

lemma Realizes.smul (c : ℚ) {α : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) : Realizes (c • α) (c • f) := by
  refine ⟨ha.mid.smul c, fun b a => ?_⟩
  rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, ha.loc]
  rw [smul_eq_mul, Rat.cast_mul, Rat.smul_def, mul_div_assoc', mul_assoc]

lemma Realizes.cast {α : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) (h : A = A') (h' : B = B') :
    Realizes (Corr.cast h h' α) (Matrix.reindex (Idxs.cast h') (Idxs.cast h) f) := by
  subst A' B'
  exact ha

lemma realizes_id [ChainOrientation p k n E] [CorrMatrixLaws p k n E] :
    Realizes (Corr.id p k A) 1 := by
  refine ⟨isMid_id, fun b a => ?_⟩
  rw [Corr.loc_id, Matrix.one_apply, Matrix.one_apply]
  split
  · subst b; simp [basis_ne (Fix.z_injective _)]
  · simp

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

lemma Realizes.thenCorr {α : Corr p k A B} {β : Corr p k B C}
    {f : Mat A B ℚ} {g : Mat B C ℚ}
    (ha : Realizes α f) (hb : Realizes β g) :
    Realizes (Corr.thenCorr α β) (g * f) := by
  refine ⟨ha.mid.thenCorr hb.mid, fun c a => ?_⟩
  rw [Corr.loc_thenCorr ha.mid.degree hb.mid.degree, Matrix.mul_apply,
    Matrix.mul_apply, Rat.cast_sum, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ha.loc, hb.loc, Rat.cast_mul, ← div_eq_mul_inv]
  rw [← mul_div_assoc, mul_comm _ (basisFactor _ b), ← mul_assoc,
    div_mul_cancel₀ _ (basis_ne (Fix.z_injective _) _), mul_right_comm]

lemma Realizes.tensor {α : Corr p k A B} {β : Corr p k A' B'}
    {f : Mat A B ℚ} {g : Mat A' B' ℚ}
    (ha : Realizes α f) (hb : Realizes β g) :
    Realizes (Corr.tensor α β) (tensor f g) := by
  refine ⟨ha.mid.tensor hb.mid, fun b a => ?_⟩
  obtain ⟨b, b', rfl⟩ := split b
  obtain ⟨a, a', rfl⟩ := split a
  rw [Corr.loc_tensor ha.mid.degree hb.mid.degree, ha.loc, hb.loc,
    tensor_apply, Rat.cast_mul, basis_join, basis_join, div_mul_div_comm, mul_mul_mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
