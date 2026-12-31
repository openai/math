module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Tint

/-!
# Dealer on masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory

variable {M C : Type*} [GeneralizedBooleanAlgebra M] [Category* C] [Preadditive C]

/-- Dealer's criteria with common source. -/
structure Rich (P : M → Prop) (src : C) (tgt : M → C) (cash : ∀ m, M → (src ⟶ tgt m)) : Prop where
  add {m} : P m → Mask.Add (cash m)
  cut {m} : P m → ∀ c, cash m (c ⊓ m) = cash m c
  null {m} : P m → ∀ d ≤ m, ¬ P d → ∀ c ≤ d, cash m c = 0
  epi {m n} : P m → P n → ∀ f g : tgt m ⟶ tgt n, (∀ c, cash m c ≫ f = cash m c ≫ g) → f = g
  send {m n} : P m → P n → ∃ f : tgt m ⟶ tgt n, ∀ c, cash m c ≫ f = cash n (c ⊓ m)

lemma Rich.tint {P : M → Prop} {src : C} {tgt : M → C}
    {cash : ∀ m, M → (src ⟶ tgt m)} (h : Rich P src tgt cash)
    {m} (hm : P m) :
    Tint P tgt m (cash m) where
  add := h.add hm
  cut := h.cut hm
  null := h.null hm
  epi := h.epi hm hm
  part d le pos := by
    obtain ⟨q,w⟩ := h.send hm pos
    obtain ⟨j,e⟩ := h.send pos hm
    have pull (c : M) : cash m c ≫ q = cash d c := by
      rw [w, ← h.cut pos (c ⊓ m), inf_assoc, inf_of_le_right le, h.cut pos]
    exact ⟨q,j,h.epi pos pos _ _ (fun c => by
      rw [← Category.assoc,e,pull,h.cut pos,Category.comp_id]),
      fun c => by rw [← Category.assoc,pull,e]⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
