module

public import OAI.NumberTheory.Langlands.BZ.Lower

/-!
# Associator for lower parabolic products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open scoped TensorProduct

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n a b c d e : ℕ}
variable (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
  (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K))

/-- Evaluation compatibility for lower associator. -/
def IsLowerAssoc (f :
    (lowerProdAt hdc (lowerProdAt hab π τ) σ).Iso (lowerProdAt hae π (lowerProdAt hbc τ σ))) :
    Prop :=
  ∀ g v,
    TensorProduct.assoc ℂ π.V τ.V σ.V
      (TensorProduct.map (lowerEval hab π τ 1) LinearMap.id (lowerEval hdc _ σ g v)) =
    TensorProduct.map LinearMap.id (lowerEval hbc τ σ 1) (lowerEval hae π _ g (f v))

end

class LowerAssociation (K : Type) [NontriviallyNormedField K] : Prop where
  exists_isLowerAssoc [LocalFld K] [IsUltrametricDist K] {n a b c d e : ℕ}
      (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
      (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K)) :
    ∃ f, IsLowerAssoc hab hdc hbc hae π τ σ f

abbrev AllLowerAssociation : Prop := ∀ (K : Type) [NontriviallyNormedField K], LowerAssociation K

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [LowerAssociation K] {n a b c d e : ℕ}
variable (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
  (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K))

/-- Associator. -/
@[no_expose]
def lowerAssoc :
    (lowerProdAt hdc (lowerProdAt hab π τ) σ).Iso (lowerProdAt hae π (lowerProdAt hbc τ σ)) :=
  (LowerAssociation.exists_isLowerAssoc hab hdc hbc hae π τ σ).choose

lemma isLowerAssoc_lowerAssoc :
    IsLowerAssoc hab hdc hbc hae π τ σ (lowerAssoc hab hdc hbc hae π τ σ) :=
  (LowerAssociation.exists_isLowerAssoc hab hdc hbc hae π τ σ).choose_spec

lemma lowerAssoc_eval (g : MGL n K) (v : lowerProdAt hdc (lowerProdAt hab π τ) σ) :
    TensorProduct.assoc ℂ π.V τ.V σ.V
      (TensorProduct.map (lowerEval hab π τ 1) LinearMap.id (lowerEval hdc _ σ g v)) =
    TensorProduct.map LinearMap.id (lowerEval hbc τ σ 1)
      (lowerEval hae π _ g (lowerAssoc hab hdc hbc hae π τ σ v)) :=
  isLowerAssoc_lowerAssoc hab hdc hbc hae π τ σ g v

end OAI.NumberTheory.Langlands.BZ
