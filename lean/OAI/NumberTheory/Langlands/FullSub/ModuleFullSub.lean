module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub

/-!
# Restriction of actions to full subcategories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FullSub

variable {C A : Ac} [Tensor A] (P : FullSub C) (S : ActionA C A)

/-- Restrict an action along the full inclusion when closed for the action. -/
def action (h : ∀ {X}, P.mem X → ∀ a, P.mem (S X a)) : ActionA P.cat A where
  obj X a := ⟨S X.1 a, h X.2 a⟩
  map f g := S.map (P.incl.map f) g
  map_aid X := S.map_aid X.1
  map_seq f f' := S.map_seq (P.incl.map f) (P.incl.map f')
  add_map f f' := S.add_map (P.incl.map f) (P.incl.map f')
  map_add f := S.map_add (P.incl.map f)
  assoc X a b := P.liftIso (S.assoc X.1 a b)
  assoc_nat f := S.assoc_nat (P.incl.map f)
  unit X := P.liftIso (S.unit X.1)
  unit_nat f := S.unit_nat (P.incl.map f)

variable {S} (h : ∀ {X}, P.mem X → ∀ a, P.mem (S X a))

theorem action_coherent (hS : S.Coherent) : (P.action S h).Coherent where
  pentagon X := hS.pentagon X.1
  triangle X := hS.triangle X.1

variable [Abel C] [P.Stable]

theorem action_rightExact_left [Abel A] (X : P.cat)
    (hS : (S.left (P.incl X)).RightExact) : ((P.action S h).left X).RightExact :=
  @hS

theorem action_rightExact_right (a : A)
    (hS : (S.right a).RightExact) : ((P.action S h).right a).RightExact :=
  fun _ _ _ f g => @hS _ _ _ (P.incl.map f) (P.incl.map g)

theorem action_exact_right (a : A)
    (hS : (S.right a).Exact) : ((P.action S h).right a).Exact := by
  intro X Y Z f g hf
  obtain ⟨a,b,c⟩ := hS (P.incl_exact hf)
  exact ⟨a,b,c⟩

end OAI.NumberTheory.Langlands.FullSub
