module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Multiplicative induction. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]

lemma fractional {x z : L} (P : L → Prop)
    (base : ∀ a, P (algebraMap K L a)) (shift : ∀ a, P (x - algebraMap K L a))
    (mul : ∀ r s, P r → P s → P (r * s)) (inv : ∀ r, P r → P r⁻¹)
    (hz : z ∈ K⟮x⟯) : P z := by
  have poly (f : K[X]) : P (aeval x f) := by
    rw [(IsAlgClosed.splits f).eq_prod_roots,map_mul,aeval_C]
    apply mul _ _ (base _)
    induction f.roots using Multiset.induction with
    | empty => simpa using base 1
    | cons a s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C]
      exact mul _ _ (shift _) ih
  obtain ⟨f,g,rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  rw [div_eq_mul_inv]
  exact mul _ _ (poly _) (inv _ (poly _))


end OAI.AlgebraicGeometry.Langlands.Stability
