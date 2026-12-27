module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.RegularModel

universe u v w

structure Language (C : Type u) [Category.{v} C] where
  pred : C → Type w
  rel {X} : pred X → pred X → Prop
  top (X) : pred X
  meet {X} : pred X → pred X → pred X
  pull {X Y} : (X ⟶ Y) → pred Y → pred X
  push {X Y} : (X ⟶ Y) → pred X → pred Y

variable {C : Type u} [Category.{v} C] [Preadditive C]

structure Language.Model (L : Language.{u,v,w} C) where
  El : C → Type (max u v w)
  [group : ∀ X, AddCommGroup (El X)]
  Op : Type (max u v w)
  [monoid : Monoid Op]
  [action : ∀ X, DistribMulAction Op (El X)]
  ap {X Y} : (X ⟶ Y) → El X →+ El Y
  holds {X} : L.pred X → Set (El X)
  ap_id {X} (x : El X) : ap (𝟙 X) x = x
  ap_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) x : ap (f ≫ g) x = ap g (ap f x)
  ap_zero {X Y} x : ap (0 : X ⟶ Y) x = 0
  ap_add {X Y} (f g : X ⟶ Y) x : ap (f+g) x = ap f x + ap g x
  ap_smul {X Y} (f : X ⟶ Y) (a : Op) x : ap f (a • x) = a • ap f x
  rel_iff {X} (p q : L.pred X) : L.rel p q ↔ holds p ⊆ holds q
  mem_top {X} x : x ∈ holds (L.top X)
  mem_meet {X} (p q : L.pred X) x : x ∈ holds (L.meet p q) ↔ x ∈ holds p ∧ x ∈ holds q
  mem_pull {X Y} (f : X ⟶ Y) p x : x ∈ holds (L.pull f p) ↔ ap f x ∈ holds p
  mem_push {X Y} (f : X ⟶ Y) p y : y ∈ holds (L.push f p) ↔ ∃ x ∈ holds p, ap f x = y
  generic_pred {X} (p : L.pred X) : ∃ x : El X, ∀ y, y ∈ holds p ↔ ∃ a : Op, a • x = y
  pred_generic {X} (x : El X) : ∃ p : L.pred X, ∀ y, y ∈ holds p ↔ ∃ a : Op, a • x = y

end BSD.RegularModel

end OAI.NumberTheory.BirchSwinnertonDyer
