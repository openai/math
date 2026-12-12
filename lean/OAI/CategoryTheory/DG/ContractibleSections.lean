import OAI.CategoryTheory.DG.AsphericCovers
import OAI.CategoryTheory.DG.ChangeOfIndex

/-!
A diagram has contractible sections when the terminal object represents its homotopy limit.
-/

/-! Vanishing tests with incoming slices. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor Limits

set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {u : I ⥤ J} {Y : J ⥤ SmallSSet}

lemma PreservesHolim.of_unique
    (h : ContractibleSections Y) (k : ContractibleSections (u ⋙ Y)) :
    PreservesHolim u Y := by
  intro A
  exact ⟨fun _ _ _ => h.eq _ _, fun _ =>
    ⟨hoConst _ (ho (terminal.from A)) ≫ h.choose, k.eq _ _⟩⟩

lemma ContractibleSections.of_terminal
    (h : ∀ j, WeakEq (terminal.from (Y.obj j))) : ContractibleSections Y := by
  let f : Y ⟶ (const J).obj (⊤_ SmallSSet) :=
    ⟨fun _ => terminal.from _, fun _ _ _ => terminal.hom_ext ..⟩
  have : IsIso (ho f) := WeakEq.isIso h
  apply (ContractibleSections.iso_iff (ho f)).mpr
  exact of_eq (𝟙 _) (fun _ _ => (terminalHo constantTerminal).hom_ext ..)

theorem ContractibleSections.viaIncoming (p : J ⥤ I)
    (h : ∀ i, ContractibleSections (CostructuredArrow.proj p i ⋙ Y)) :
    ContractibleSections Y := by
  let v : Discrete Empty ⥤ J := Discrete.functor Empty.elim
  have w : PreservesHolim v Y :=
    PreservesHolim.viaIncoming v Y p fun i => .of_unique (h i)
      (.of_terminal (fun k => k.left.as.elim))
  exact w.unique_iff.mp (.of_terminal (fun k => k.as.elim))

end

end OAI.CategoryTheory.DG
