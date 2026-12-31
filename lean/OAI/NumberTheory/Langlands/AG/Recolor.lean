module

public import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# Recoloring palettes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}
variable {β : Type}

/-- Recoloring, potentially dropping selections. -/
lemma exists_recolor (cf : Colorable f) (c : β → Option α) :
    ∃ a : palette f β ⟶ palette f α, a ≫ proj f α = proj f β ∧
    ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (x : palette f β A) z i,
      Picked (a.app x) z i ↔ ∃ j, Picked x z j ∧ c j = some i := by
  refine Exists.elim (exists_paint cf (proj f β) (fun x z e p => (tint x z e p).bind c)
    ?_ ?_ ?_) ?_
  · exact fun _ _ _ => (lc_tint _ _ _).comp (·.bind c)
  · exact fun _ _ _ _ _ _ => congrArg (·.bind c) (tint_map ..)
  · intro A hA p x z w e e' i i' h h'
    obtain ⟨j,hj,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j',hj',_⟩ := Option.bind_eq_some_iff.mp h'
    exact (((picked_tint hA p e).mpr hj).unique hA ((picked_tint hA p e').mpr hj')).1
  · rintro a ⟨ha,t⟩
    refine ⟨a,ha,?_⟩
    intro A hA x z i
    let := hA.toField
    by_cases e : (proj f β).app x = f.app z
    · simp only [t hA ⊥ x z e i,Option.bind_eq_some_iff,picked_tint hA ⊥ e]
    · exact iff_of_false (fun h => e (by rw [←ha]; exact h.over)) (by
        rintro ⟨_,h,_⟩; exact e h.over)

variable (cf : Colorable f) (c : β → Option α)

def recolor : palette f β ⟶ palette f α :=
  (exists_recolor cf c).choose

lemma recolor_proj : recolor cf c ≫ proj f α = proj f β :=
  (exists_recolor cf c).choose_spec.1

lemma picked_recolor (hA : IsField A) (x : palette f β A) z i :
    Picked ((recolor cf c).app x) z i ↔ ∃ j, Picked x z j ∧ c j = some i :=
  (exists_recolor cf c).choose_spec.2 hA x z i

lemma cap_recolor : ptMap (recolor cf c) ⁻¹' cap f α ⊆ cap f β := by
  refine preimage_cap_subset _ fun _ hA x z i hx => ?_
  obtain ⟨_,h,_⟩ := (picked_recolor cf c hA ..).mp hx
  exact h.cap

lemma recolor_equivariant {G : GD X} (P : G.Action f) :
    (action P β).Equivariant (action P α) G.refl (recolor cf c) := by
  apply equivariant_of_picked
  · intro A x
    rw [←comp_app,recolor_proj]
    rfl
  · intro A hA m x z i e e' hx
    obtain ⟨j,h,t⟩ := (picked_recolor cf c hA ..).mp hx
    exact (picked_recolor cf c hA ..).mpr ⟨j,h.act P m e e',t⟩

end OAI.NumberTheory.Langlands.AG.palette
