module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Frame

/-! Scalar codes: align a detecting sample space to coordinate columns. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode

variable {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
open Module
open scoped Matrix

private theorem equiv_align (q : Submodule K (J → K)) (S : Finset J)
    (hd : finrank K q = S.card) :
    ∃ g : (J → K) ≃ₗ[K] (J → K),
      (∀ j ∈ S, g (Pi.single j 1) ∈ q) ∧
      (∀ x ∈ q, ∀ j ∉ S, g.symm x j = 0) := by
  let b := Pi.basisFun K J
  let r := b ∘ (fun j : S ↦ j.val)
  let p := Submodule.span K (Set.range r)
  have hp : finrank K p = finrank K q :=
    (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans
      ((Fintype.card_coe _).trans hd.symm)
  let e := LinearEquiv.ofFinrankEq p q hp
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, ?_, ?_⟩
  · intro j hj
    have hb : b j ∈ p := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    rw [← Pi.basisFun_apply]
    exact hg ⟨_, hb⟩ ▸ (e ⟨_, hb⟩).property
  · intro x hx j hj
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have h : g y = x := (hg y).symm.trans (congrArg Subtype.val hy)
    rw [← h, g.symm_apply_apply]
    have sub : p ≤ LinearMap.ker (LinearMap.proj j) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change b k.val j = 0
      simp [b, show j ≠ k.val from fun a ↦ hj (a ▸ k.property)]
    exact sub y.property

theorem matrix_align {T : Type} {d : Submodule K (T → K)} {e : J → T}
    (hinj : Function.Injective (sample d e))
    (S : Finset J) (hd : finrank K d = S.card) :
    ∃ M N : Matrix J J K, M * N = 1 ∧ N * M = 1 ∧
      (∀ j ∈ S, ∃ v ∈ d, ∀ k, v (e k) = M k j) ∧
      (∀ v ∈ d, ∀ j ∉ S, ∑ k, N j k * v (e k) = 0) := by
  obtain ⟨g, hin, hout⟩ :=
    equiv_align (sample d e).range S ((LinearMap.finrank_range_of_inj hinj).trans hd)
  refine ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap,
    ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · intro j hj
    obtain ⟨v, hv⟩ := hin j hj
    refine ⟨v.val, v.property, fun k ↦ ?_⟩
    rw [LinearMap.toMatrix'_apply]
    exact congrFun hv k
  · intro v hv j hj
    change (_ *ᵥ sample d e ⟨v, hv⟩) j = 0
    rw [LinearMap.toMatrix'_mulVec]
    exact hout _ ⟨_, rfl⟩ j hj


theorem Separates.align {W T : Type} {D : W → Submodule K (T → K)} {e : J → T}
    (h : Separates D (Set.range e)) (S : W → Finset J)
    (hd : ∀ w, finrank K (D w) = (S w).card) :
    ∃ M N : Matrix J J (W → K), M * N = 1 ∧ N * M = 1 ∧
      (∀ w, ∀ j ∈ S w, ∃ v ∈ D w, ∀ k, v (e k) = M k j w) ∧
      (∀ w, ∀ v ∈ D w, ∀ j ∉ S w, ∑ k, N j k w * v (e k) = 0) := by
  choose m n hmn hnm hi ho using fun w ↦ matrix_align (h.sample_injective w) _ (hd w)
  let lift (a : W → Matrix J J K) := Matrix.of fun i j w ↦ a w i j
  have mul (a b : W → Matrix J J K) (hab : ∀ w, a w * b w = 1) :
      lift a * lift b = 1 := by
    ext i j w
    rw [Matrix.mul_apply, Finset.sum_apply]
    change (a w * b w) i j = _
    rw [hab, Matrix.one_apply, Matrix.one_apply]
    split <;> rfl
  exact ⟨lift m, lift n, mul _ _ hmn, mul _ _ hnm, hi, ho⟩

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
