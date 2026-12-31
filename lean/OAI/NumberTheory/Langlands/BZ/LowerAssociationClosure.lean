module

public import OAI.NumberTheory.Langlands.BZ.LowerAssociation
import OAI.NumberTheory.Langlands.BZ.Triple

/-!
# Closure for LowerAssociation

Combine induction in stages with compatibility of induction and
external tensor product, in the language of induction rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open LowerTriple TensorProduct

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b c d e n : ℕ}
variable (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
variable (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K))

local notation "L" => lowerProdAt hab π τ
local notation "R" => lowerProdAt hbc τ σ

private lemma left_model :
    (ruleLeft hab hdc).Induces (lowerProdAt hdc L σ) ((π.outer τ).outer σ)
      (fun g => map (lowerEval hab π τ 1) LinearMap.id ∘ₗ lowerEval hdc L σ g) := by
  have h := (induces_lowerProdAt hdc L σ).chain
    ((induces_lowerProdAt hab π τ).prod (IndRule.induces_id σ)
      (cocompact_lowerRule hab) (IndRule.cocompact_id _))
    (lifts_lowerRule hdc)
  simpa only [Prod.snd_one, map_one, Module.End.one_eq_id] using! h

private lemma right_model :
    (ruleRight hbc hae).Induces (lowerProdAt hae π R) (π.outer (τ.outer σ))
      (fun g => map LinearMap.id (lowerEval hbc τ σ 1) ∘ₗ lowerEval hae π R g) := by
  have h := (induces_lowerProdAt hae π R).chain
    ((IndRule.induces_id π).prod (induces_lowerProdAt hbc τ σ)
      (IndRule.cocompact_id _) (cocompact_lowerRule hbc))
    (lifts_lowerRule hae)
  simpa only [Prod.fst_one, map_one, Module.End.one_eq_id] using! h

private lemma left_right_model :
    (ruleRight hbc hae).Induces (lowerProdAt hdc L σ) (π.outer (τ.outer σ))
      (fun g => (TensorProduct.assoc ℂ π.V τ.V σ.V).toLinearMap ∘ₗ
        map (lowerEval hab π τ 1) LinearMap.id ∘ₗ lowerEval hdc L σ g) := by
  let e := Equiv.prodAssoc (MGL a K) (MGL b K) (MGL c K)
  refine (left_model hab hdc π τ σ).congr_target (τ := π.outer (τ.outer σ))
    e e.surjective ?_ (TensorProduct.assoc ℂ π.V τ.V σ.V) ?_
  · rintro g ⟨⟨x, y⟩, z⟩ w
    exact (rule_iff hab hdc hbc hae g x y z w).symm
  · rintro ⟨⟨x, y⟩, z⟩ v
    exact (map_map_assoc (π.ρ x) (τ.ρ y) (σ.ρ z) v).symm

private lemma mk_assoc :
    ∃ f, IsLowerAssoc hab hdc hbc hae π τ σ f := by
  obtain ⟨f, hf⟩ := (left_right_model hab hdc hbc hae π τ σ).unique
    (right_model hbc hae π τ σ)
  exact ⟨f, fun g v => (hf g v).symm⟩

end

theorem lowerAssociation : AllLowerAssociation :=
  fun _ _ => ⟨mk_assoc⟩

end OAI.NumberTheory.Langlands.BZ
