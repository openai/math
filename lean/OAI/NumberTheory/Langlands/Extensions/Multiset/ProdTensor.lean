module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Product of tensor of multisets
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

theorem prod_tensor {α : Type*} [CommMonoid α] (s t : Multiset α) :
    (s.tensor t).prod = s.prod ^ t.card * t.prod ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [cons_tensor, prod_add, ih, prod_cons, mul_pow, card_cons, pow_succ]
    rw [prod_map_mul, map_id', map_const', prod_replicate]
    ac_rfl

end OAI.NumberTheory.Langlands.Extensions.Multiset
