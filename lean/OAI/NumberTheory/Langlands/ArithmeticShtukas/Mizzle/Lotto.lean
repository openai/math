module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Rich.Deal

/-!
# Folding riches

Observation of a common rich frame allows notes through a single
arrow on sources. This certifies their upper budgets, cut laws,
and recoverability from a larger mask. Joint epicity need not be
preserved or reflected by such a display.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
open CategoryTheory

variable {C D M : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
 [GeneralizedBooleanAlgebra M]

structure Lotto (P : M → Prop) (s : C) (t : M → C) (cash : ∀ m, M → (s ⟶ t m)) : Prop where
  add {m} : P m → Mask.Add (cash m)
  cut {m} : P m → ∀ c, cash m (c ⊓ m) = cash m c
  null {m} : P m → ∀ d ≤ m, ¬ P d → ∀ c ≤ d, cash m c = 0
  send {m n} : P m → P n → ∃ f : t m ⟶ t n, ∀ c, cash m c ≫ f = cash n (c ⊓ m)

variable {P : M → Prop} {s : C} {t : M → C} {cash : ∀ m, M → (s ⟶ t m)}

lemma Rich.lotto (h : Rich P s t cash) : Lotto P s t cash :=
  ⟨h.add,h.cut,h.null,h.send⟩

namespace Lotto

lemma map (h : Lotto P s t cash) (F : C ⥤ D) [F.Additive] :
    Lotto P (F.obj s) (fun m => F.obj (t m)) (fun m c => F.map (cash m c)) where
  add p := ⟨by rw [(h.add p).bot, F.map_zero],fun _ _ d => by rw [(h.add p).add d,F.map_add]⟩
  cut p c := congrArg _ (h.cut p c)
  null p d l n c l2 := by rw [h.null p d l n c l2,F.map_zero]
  send p q := by
    obtain ⟨f,w⟩ := h.send p q
    exact ⟨F.map f, fun c => (F.map_comp _ _).symm.trans (congrArg _ (w c))⟩

lemma fold (h : Lotto P s t cash)
    {a : C} {b : M → C} {d : ∀ m, M → (a ⟶ b m)}
    (α : a ⟶ s)
    (link : ∀ m, P m → ∃ e : b m ≅ t m, ∀ c, d m c ≫ e.hom = α ≫ cash m c) :
    Lotto P a b d where
  add p := by
    obtain ⟨e,r⟩ := link _ p
    refine ⟨?_,fun _ _ ds => ?_⟩
    · rw [← cancel_mono e.hom,r,(h.add p).bot,Limits.comp_zero, Limits.zero_comp]
    · rw [← cancel_mono e.hom,r,Preadditive.add_comp,r,r,(h.add p).add ds,Preadditive.comp_add]
  cut p c := by
    obtain ⟨e,r⟩ := link _ p
    rw [← cancel_mono e.hom,r,r,h.cut p]
  null p d l n c l2 := by
    obtain ⟨e,r⟩ := link _ p
    rw [← cancel_mono e.hom, r, h.null p d l n c l2, Limits.comp_zero, Limits.zero_comp]
  send p q := by
    obtain ⟨e,r⟩ := link _ p
    obtain ⟨i,k⟩ := link _ q
    obtain ⟨f,w⟩ := h.send p q
    refine ⟨e.hom ≫ f ≫ i.inv, fun c => ?_⟩
    rw [← Category.assoc, r, Category.assoc, ← Category.assoc _ f, w,
      ← Category.assoc, ← k, Category.assoc, i.hom_inv_id, Category.comp_id]

end Lotto

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
