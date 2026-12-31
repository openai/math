module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo

/-!
# Prisms: deterministic URI reflection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open scoped Ac

variable {C C' : Ac} [Abel C] [Abel C'] [Measured C] [Measured C']

/-- Echo of a URI through a comparison preserving price ratios
and finite meets. -/
structure Prism (X : C) (X' : C') where
  sees : Sb X → Sb X' → Prop
  top : sees ⊤ ⊤
  inf {a a' b b'} : sees a a' → sees b b' → sees (a ⊓ b) (a' ⊓ b')
  order {a a' b b'} : sees a a' → sees b b' → (a ≤ b ↔ a' ≤ b')
  factor : ℝ
  pos : 0 < factor
  col {a a'} : sees a a' → factor * len C a.quot = len C' a'.quot

namespace Prism

variable {X : C} {X' : C'} (k : Prism X X')

theorem eq_iff {a a' b b'} (ha : k.sees a a') (hb : k.sees b b') :
    a = b ↔ a' = b' := by
  rw [le_antisymm_iff, k.order ha hb, k.order hb ha, ← le_antisymm_iff]

theorem infs {ι : Type*} (s : Finset ι) (f : ι → Sb X) (g : ι → Sb X')
    (h : ∀ i ∈ s, k.sees (f i) (g i)) : k.sees (s.inf f) (s.inf g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty]
    exact k.top
  | insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact k.inf (h _ (Finset.mem_insert_self ..)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem price {Z : Type*} [GeneralizedBooleanAlgebra Z]
    {a : Z → Sb X} {a' : Z → Sb X'} {μ μ'}
    (g : Revenue a μ) (g' : Revenue a' μ')
    (h : ∀ z, k.sees (a z) (a' z))
    (z : Z) :
    k.factor * μ z = μ' z := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p,hp⟩ := g.attain z (ε/k.factor) (div_pos hε k.pos)
    rw [← g'.mass.sum_parts p, ← sub_le_iff_le_add,
      show k.factor * μ z - ε = k.factor * (μ z - ε/k.factor) by
        rw [mul_sub, mul_div_cancel₀ _ k.pos.ne']]
    refine (mul_le_mul_of_nonneg_left hp k.pos.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (k.col (h i)).le.trans (g'.bound i)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p,hp⟩ := g'.attain z ε hε
    rw [← g.mass.sum_parts p, Finset.mul_sum, ← sub_le_iff_le_add]
    exact hp.trans (Finset.sum_le_sum fun i _ =>
      (k.col (h i)).ge.trans (mul_le_mul_of_nonneg_left (g.bound i) k.pos.le))

end Prism

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
