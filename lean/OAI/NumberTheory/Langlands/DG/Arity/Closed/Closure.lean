module

public import OAI.NumberTheory.Langlands.DG.Arity.Generators

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C]

/-- Closure used in cellular induction. -/
structure Closed (P : C.Obj → Prop) : Prop where
  sums {I : Type} {x : I → C.Obj} {y} {j : ∀ i, x i ⟶ y} :
    Sums j → (∀ i, P (x i)) → P y
  cone {X Y Z} : C.triCat.ext X Y Z → P X → P Y → P Z

namespace Closed

open scoped ZeroObject

theorem top : Closed (fun _ : C.Obj => True) := ⟨fun _ _ => trivial,fun _ _ _ => trivial⟩

variable {P : C.Obj → Prop} (c : Closed P)
include c

theorem sigma [HasCoproducts.{0} C.Obj] (x : I → C.Obj) (p : ∀ i, P (x i)) : P (∐ x) :=
  c.sums (sigma_sums _) p

theorem zero : P 0 := by
  let k : ∀ _ : Empty, (0 : C.Obj) ⟶ 0 := fun _ => 𝟙 _
  exact c.sums (j := k) (fun _ =>
    ⟨fun _ _ _ => (isZero_zero _).eq_of_src ..,fun _ => ⟨0,funext (fun i => i.elim)⟩⟩) (fun i => i.elim)

theorem iso {X Y} (e : X ≅ Y) (p : P X) : P Y :=
  c.cone ((C.triCat.id₂ X).ext.of_iso (.refl _) (.refl _) e) c.zero p

end Closed

end Arity
end OAI.NumberTheory.Langlands.DG
