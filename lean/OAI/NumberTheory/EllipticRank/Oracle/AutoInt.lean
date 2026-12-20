module
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

/-!
## A tiny tactic for IsInternal

On transfer-friendly expressions.
-/

namespace AutoInt

variable {I J : Obj}

theorem of_spec {f : I → J} (h : ∃ g : I ⟶ᵢ J, ∀ i, f i = g i) :
    IsInternal f :=
  let ⟨g,h⟩ := h; ⟨g, funext h⟩

theorem solve {α β : Type*} (f : α → β) : ∃ g : α → β, ∀ i, f i = g i :=
  ⟨f, fun _ => rfl⟩

theorem of_pred {p : I → Prop} (h : IsInternal (fun i => truthData (p i))) :
    IsPredicate p :=
  (predicate_iff p).mpr h

end AutoInt

/-- Prove `IsInternal` or `IsPredicate` when the pointwise expression is
recognized by `standardize`. -/
scoped macro &"is_internal" : tactic =>
  `(tactic|
    (try with_reducible apply AutoInt.of_pred
     apply AutoInt.of_spec
     standardize
     exact AutoInt.solve _))

end OAI.NumberTheory.RankCircuits.NSA
