module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Shifts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! A dual group point valued in a commutative subring of operators on
natural endomorphisms, rendering every shift as a word matrix coefficient. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E : Type} [NeZero n]
variable {F : Family n E} (K : TensorKit F) {A B : Word n E}

section Recognition

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (x : D n E R) (τ : R →ₐ[ℂ] Module.End ℂ (naturals F))

private def Matches (A : Word n E) : Prop :=
  ∀ i j, τ (rho A x i j) = shift K i j

private lemma matches_nil : Matches K x τ [] := by
  intro i j
  rw [rho_nil, Matrix.one_apply, shift_empty, Idxs.eq_empty i, Idxs.eq_empty j,
    ite_eq_left rfl, map_one]

private lemma matches_append (h : Matches K x τ A) (h' : Matches K x τ B) :
    Matches K x τ (A ++ B) := by
  intro i j
  obtain ⟨_, _, rfl⟩ := split i
  obtain ⟨_, _, rfl⟩ := split j
  rw [rho_append, tensor_apply, mul_comm, map_mul, h, h', shift_join]

private lemma matches_reflect (f : Mat A B ℂ)
    (hf : f ∈ F A B)
    (hi : Intertwines (f.map (algebraMap ℂ R)))
    (hs : ∃ g : Mat B A ℂ, g * f = 1)
    (h : Matches K x τ B) : Matches K x τ A := by
  obtain ⟨g, hg⟩ := hs
  intro i j
  have e (b : Idxs B) : (∑ a, f b a • τ (rho A x a j)) = ∑ a, f b a • shift K a j := by
    rw [← shift_natural K hf]
    unfold Matches at h
    simp only [← h, ← map_smul, ← map_sum]
    simp only [Algebra.smul_def]
    conv_rhs =>
      arg 2
      enter [2, _]
      rw [mul_comm]
    exact congrArg τ (Matrix.ext_iff.mpr (hi x).symm b j)
  have cancel (z : Idxs A → Module.End ℂ (naturals F)) :
      (∑ b, g i b • ∑ a, f b a • z a) = z i := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hg]
    simp [Matrix.one_apply]
  rw [← cancel (fun a => τ (rho A x a j))]
  simp only [e]
  exact cancel _

private lemma matches_all (h : ∀ σ d, Matches K x τ [thin n σ d])
    (W : Word n E) : Matches K x τ W := by
  have hr (σ d) (m : ℕ) : Matches K x τ (List.replicate m (thin n σ d)) := by
    induction m with
    | zero => exact matches_nil K x τ
    | succ m ih =>
      rw [List.replicate_succ]
      exact matches_append K x τ (h σ d) ih
  induction W with
  | nil => exact matches_nil K x τ
  | cons s W ih =>
    have hs : Matches K x τ [s] := matches_reflect K x τ _ (K.refineStep s)
      (by rw [map_refineStep]; exact intertwines_refineStep s)
      (refineStep_split s) (hr _ _ _)
    exact matches_append K x τ hs ih

end Recognition

private def generators : Set (Module.End ℂ (naturals F)) :=
  {z | ∃ (σ : E) (d : Bool) (i j : Idxs [thin n σ d]), shift K i j = z}

private noncomputable def operators : Subalgebra ℂ (Module.End ℂ (naturals F)) :=
  Algebra.adjoin ℂ (generators K)

private instance : IsMulCommutative (operators K) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨σ, d, i, j, rfl⟩ _ ⟨τ, e, k, l, rfl⟩ _
    exact shift_comm K (K.swap σ τ d e) i j k l)

private noncomputable def thinOps (σ : E) (d : Bool) : Sq n (operators K) :=
  Matrix.of fun i j =>
    ⟨shift K (thinIdx σ d i) (thinIdx σ d j), Algebra.subset_adjoin ⟨σ, d, _, _, rfl⟩⟩

private lemma thin_inv (σ : E) :
    thinOps K σ true * (thinOps K σ false)ᵀ = 1 := by
  ext i j : 2
  have h := shift_cup K (K.cup σ) (thinIdx σ true i) (thinIdx σ true j)
  rw [← (thinIdx σ true).sum_comp] at h
  simp only [Equiv.apply_eq_iff_eq] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [AddSubmonoidClass.coe_finsetSum]
  split_ifs at h ⊢ <;> exact h

-- Explicit instance to help unification at the Semiring/Ring diamond.
local instance : Ring (operators K) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (naturals F)) _ _ _ (operators K)

open scoped IsMulCommutative

private noncomputable def opsPoint : D n E (operators K) :=
  fun σ => ⟨thinOps K σ true, (thinOps K σ false)ᵀ, thin_inv K σ,
    mul_eq_one_comm.mp (thin_inv K σ)⟩

private lemma ops_matches : ∀ W, Matches K (opsPoint K) (operators K).val W :=
  matches_all K _ _ (by
    intro σ d i j
    obtain ⟨_, rfl⟩ := (thinIdx σ d).surjective i
    obtain ⟨_, rfl⟩ := (thinIdx σ d).surjective j
    rw [rho_thin]
    cases d <;> rfl)

/-- Points valued in a commutative algebra centralizing a family. -/
@[expose] public def Centralizes (F : Family n E) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : D n E R) : Prop :=
  ∀ {A B} (f : Mat A B ℂ), f ∈ F A B →
    rho B x * f.map (algebraMap ℂ R) = f.map (algebraMap ℂ R) * rho A x

private lemma matches_centralizes {R : Type} [CommRing R] [Algebra ℂ R] (x : D n E R)
    (τ : R →ₐ[ℂ] Module.End ℂ (naturals F)) (hτ : Function.Injective τ)
    (h : ∀ W, Matches K x τ W) :
    Centralizes F x := by
  intro A B f hf
  ext b a
  apply hτ
  have e := shift_natural K hf b a
  unfold Matches at h
  simp only [← h, ← map_smul, ← map_sum] at e
  simp only [Algebra.smul_def] at e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs =>
    arg 2
    enter [2, _]
    rw [mul_comm]
  exact e

private lemma functional_of_matches
    (Q : naturals F) {R : Type} [CommRing R] [Algebra ℂ R] (x : D n E R)
    (τ : R →ₐ[ℂ] Module.End ℂ (naturals F)) (h : ∀ W, Matches K x τ W) :
    ∃ ℓ : R →ₗ[ℂ] ℂ, ∀ A i j, Q.val A i j = ℓ (rho A x i j) := by
  refine ⟨(entry [] Idxs.empty Idxs.empty).comp
    ((LinearMap.applyₗ Q).comp τ.toLinearMap), ?_⟩
  intro A i j
  change _ = entry _ _ _ (τ (rho A x i j) Q)
  rw [h A, entry_empty_shift]

public theorem natural_universal (K : TensorKit F) (Q : naturals F) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (x : D n E R),
      Centralizes F x ∧ ∃ ℓ : R →ₗ[ℂ] ℂ, ∀ A i j, Q.val A i j = ℓ (rho A x i j) :=
  ⟨_, _, _, opsPoint K,
    matches_centralizes K _ _ Subtype.val_injective (ops_matches K),
    functional_of_matches K Q _ _ (ops_matches K)⟩

/-- Every natural endomorphism is a linear functional on the matrix coefficients. -/
public theorem natural_functional (K : TensorKit F) (O : Coordinate n E) (Q : naturals F) :
    ∃ ℓ : O →ₗ[ℂ] ℂ, ∀ A i j, Q.val A i j = ℓ (rho A O.x i j) := by
  obtain ⟨R, _, _, x, _, ℓ, h⟩ := natural_universal K Q
  refine ⟨ℓ.comp (O.eval x).toLinearMap, fun A i j => ?_⟩
  change _ = ℓ ((rho A O.x).map (O.eval x) i j)
  have e : (rho A O.x).map (O.eval x) = rho A x := by
    rw [map_rho]
    exact congrArg (rho A) (O.eval_x x)
  rw [e, h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
