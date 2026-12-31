module

public import OAI.NumberTheory.Langlands.FRep.Contract

/-!
# Injectivity after coefficient extension
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E]
    (L : Type) [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    (X : FRep E G)

lemma baseChangeH1_representatives (z : L ⊗[E] X.H1) (r : L →ₗ[E] E) :
    ∃ (c : (X.baseChange L).Z1) (d : X.Z1),
      X.baseChangeH1 L z = (X.baseChange L).mkH1 c ∧
      contract r z = X.mkH1 d ∧ ∀ g, d g = contract r (c g) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ih' =>
    obtain ⟨c,d,hc,hd,h⟩ := ih
    obtain ⟨c',d',hc',hd',h'⟩ := ih'
    exact ⟨c+c', d+d', by simp [hc,hd,hc',hd',h,h']⟩
  | tmul a x =>
    induction x using H1.inductionOn with
    | mk c =>
      refine ⟨a • X.extendZ1 L c, r a • c, by simp, by simp, fun g => ?_⟩
      rw [Z1.smul_apply, Z1.smul_apply, extendZ1_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, contract_tmul]

lemma injective_baseChangeH1 : Function.Injective (X.baseChangeH1 L) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply eq_zero_of_contract
  intro r
  obtain ⟨c,d,hc,hd,h⟩ := baseChangeH1_representatives L X z r
  obtain ⟨x,hx⟩ := (mkH1_eq_zero c).mp (hc.symm.trans hz)
  rw [hd, mkH1_eq_zero]
  exact ⟨contract r x, fun g => by rw [h, hx, map_sub, X.contract_intertwines]⟩

lemma injective_extendH1 : Function.Injective (X.extendH1 L) := by
  intro x y h
  have e : (1 : L) ⊗ₜ[E] x = (1 : L) ⊗ₜ[E] y :=
    X.injective_baseChangeH1 L (by simp [h])
  obtain ⟨r, hr⟩ := (Algebra.linearMap E L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E L).injective)
  have h1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  simpa [h1] using congrArg (contract r) e

end OAI.NumberTheory.Langlands.FRep
