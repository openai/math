module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Dealt.Deck
public import Mathlib.Order.Partition.Finpartition

/-!
# A family admitting all cuts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory

variable {M C D : Type*} [GeneralizedBooleanAlgebra M]
 [Category* C] [Preadditive C] [Category* D] [Preadditive D]

structure Cuts (P : M → Prop) (x : M → C) : Prop where
  deal : ∀ [DecidablePred P] {m}, P m → ∀ p : Finpartition m,
    Dealt (x m) (fun i : p.parts.filter P => x i)

namespace Cuts

variable {P : M → Prop} {x : M → C} (F : C ⥤ D) [F.Additive]

lemma map (h : Cuts P x) : Cuts P (fun m => F.obj (x m)) := by
  constructor
  intro _ m hm p
  exact (h.deal hm p).map F

lemma reflect
    (ff : ∀ {m n}, P m → P n → Function.Bijective (F.map (X := x m) (Y := x n)))
    (h : Cuts P (fun m => F.obj (x m))) :
    Cuts P x := by
  constructor
  intro _ m hm p
  exact Dealt.reflect F (P := fun v => ∃ n, P n ∧ x n = v) ⟨_,hm,rfl⟩
    (fun i => ⟨_,(Finset.mem_filter.mp i.prop).2,rfl⟩)
    (by rintro _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩; exact ff a b)
    (h.deal hm p)

lemma iso (h : Cuts P x) {y : M → C}
    (i : ∀ m, P m → Nonempty (x m ≅ y m)) : Cuts P y := by
  constructor
  intro _ m hm p
  exact (h.deal hm p).iso (i m hm).some
    (fun j => (i _ (Finset.mem_filter.mp j.prop).2).some)

end Cuts

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
