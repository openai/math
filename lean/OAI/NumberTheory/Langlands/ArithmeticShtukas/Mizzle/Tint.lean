module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.Mask.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-!
# Target decomposition with canonical selectors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory

variable {M C D : Type*} [GeneralizedBooleanAlgebra M]
 [Category* C] [Preadditive C] [Category* D] [Preadditive D]

/-- A decomposition stencil at one mask. For each submask d in P
we can split off `t d`, with marked projector acting on all cash
arrows as intersection with d. Projectors are unique and respect
all decompositions. -/
structure Tint (P : M → Prop) (t : M → C) (m : M)
    {s : C} (cash : M → (s ⟶ t m)) : Prop where
  add : Mask.Add cash
  cut (c) : cash (c ⊓ m) = cash c
  null (d) : d ≤ m → ¬ P d → ∀ c ≤ d, cash c = 0
  epi : ∀ f g : t m ⟶ t m, (∀ c, cash c ≫ f = cash c ≫ g) → f = g
  part (d) : d ≤ m → P d → ∃ (q : t m ⟶ t d) (j : t d ⟶ t m),
    j ≫ q = 𝟙 _ ∧ ∀ c, cash c ≫ q ≫ j = cash (c ⊓ d)

namespace Tint

variable {P : M → Prop} {t : M → C} {m : M} {s : C} {cash : M → (s ⟶ t m)}


lemma reflect (F : C ⥤ D) [F.Additive]
    (pm : P m)
    (ff : ∀ i k, P i → P k → Function.Bijective (F.map (X := t i) (Y := t k)))
    (faith : Function.Injective (F.map (X := s) (Y := t m)))
    (h : Tint P (fun i => F.obj (t i)) m (fun c => F.map (cash c))) :
    Tint P t m cash where
  add := ⟨faith (by rw [F.map_zero]; exact h.add.bot),
    fun _ _ d => faith (by rw [F.map_add]; exact h.add.add d)⟩
  cut c := faith (h.cut c)
  null d l n c le := faith (by rw [F.map_zero]; exact h.null d l n c le)
  epi f g w := (ff _ _ pm pm).1 (h.epi _ _ (fun c => by rw [← F.map_comp, ← F.map_comp, w]))
  part d l p := by
    obtain ⟨q, j, u, w⟩ := h.part d l p
    obtain ⟨q, rfl⟩ := (ff _ _ pm p).2 q
    obtain ⟨j, rfl⟩ := (ff _ _ p pm).2 j
    exact ⟨q, j, (ff _ _ p p).1 (by rw [F.map_comp, u, F.map_id]),
      fun c => faith (by rw [F.map_comp, F.map_comp]; exact w c)⟩


end Tint

open LatticeModifications.Cache

/-- A row family with tints. -/
structure Tinted (P : M → Prop) (r : M → Row M C) : Prop where
  tint m : P m → Tint P (fun d => (r d).tgt) m (r m).cash

namespace Tinted

variable {P : M → Prop} {r : M → Row M C}

lemma reflect (F : C ⥤ D) [F.Additive]
    (ff : ∀ i k, P i → P k → Function.Bijective
      (F.map (X := (r i).tgt) (Y := (r k).tgt)))
    (faith : ∀ i, P i → Function.Injective
      (F.map (X := (r i).src) (Y := (r i).tgt)))
    (h : Tinted P (fun m => (r m).map F)) :
    Tinted P r where
  tint m p := Tint.reflect F p ff (faith m p) (h.tint m p)

end Tinted

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
