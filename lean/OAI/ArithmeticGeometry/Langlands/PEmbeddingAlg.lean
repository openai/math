module

public import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Embeddings of p-adic fields
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
variable {p : ℕ} [Fact p.Prime]

namespace PEmbedding

lemma comp_apply (i : K →+* L) (hi : Isometry i) (τ : PEmbedding p L) (x) :
    (comp τ i hi).1 x = τ.1 (i x) := rfl

/-- Postcomposition by Galois. -/
def act (g : Gp p) : Equiv.Perm (PEmbedding p K) where
  toFun := map g
  invFun := map g.symm
  left_inv _ := Subtype.ext (RingHom.ext fun _ ↦ g.symm_apply_apply _)
  right_inv _ := Subtype.ext (RingHom.ext fun _ ↦ g.apply_symm_apply _)

lemma act_apply (g : Gp p) (τ : PEmbedding p K) (x) :
    (act g τ).1 x = g (τ.1 x) := rfl

lemma restrict_act (i : K →+* L) (hi : Isometry i) (g : Gp p) (τ : PEmbedding p L) :
    comp (act g τ) i hi = act g (comp τ i hi) := rfl

end PEmbedding

variable [LocalFld K]


variable [IsUltrametricDist K]

lemma card_pEmbedding (h : (resChar K).val = p) :
    Nat.card (PEmbedding p K) = absDegree K := by
  let := padicAlgebra p K (h ▸ norm_resChar K)
  have := LocalFld.finiteDimensional ℚ_[p] K
  rw [Nat.card_congr (PEmbedding.algHomEquiv (p := p) (K := K)), Nat.card_eq_fintype_card,
    absDegree_eq_padic_finrank p, AlgHom.card]

abbrev PEmbedding.fintype : Fintype (PEmbedding p K) := Fintype.ofFinite _
attribute [local instance] PEmbedding.fintype

variable [LocalFld L] [IsUltrametricDist L]
open scoped BigOperators

section

variable {A B : Type*} [Fintype A] [Fintype B] (f : A → B)

lemma expect_comp_of_uniformFibers
    (hf : Function.Surjective f)
    (h : ∀ b b', Nonempty ({a // f a = b} ≃ {a // f a = b'}))
    (g : B → ℝ) :
    𝔼 a, g (f a) = 𝔼 b, g b := by
  classical
  rcases isEmpty_or_nonempty B with hb | ⟨⟨b⟩⟩
  · have : IsEmpty A := Function.isEmpty f
    simp
  let C := {a // f a = b}
  obtain ⟨a, ha⟩ := hf b
  have : Nonempty C := ⟨a, ha⟩
  let e : A ≃ B × C := (Equiv.sigmaFiberEquiv f).symm.trans <|
    (Equiv.sigmaCongrRight (fun x ↦ (h x b).some)).trans <| Equiv.sigmaEquivProd ..
  rw [Fintype.expect_equiv e (fun a ↦ g (f a)) (fun x ↦ g x.1) (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun x _ ↦ Fintype.expect_const (ι := C) (g x)

end

lemma PEmbedding.expect_restrict (i : K →+* L) (hi : Isometry i) (f : PEmbedding p K → ℝ) :
    𝔼 τ : PEmbedding p L, f (comp τ i hi) = 𝔼 σ, f σ := by
  apply expect_comp_of_uniformFibers _ (surjective_comp i hi)
  intro σ σ'
  obtain ⟨g, rfl⟩ := exists_map_eq σ σ'
  change Nonempty (_ ≃ {τ : PEmbedding p L // comp τ i hi = act g σ})
  exact ⟨(act g).subtypeEquiv (fun τ ↦ by rw [restrict_act, Equiv.apply_eq_iff_eq])⟩

end OAI.ArithmeticGeometry.Langlands
