module

public import OAI.NumberTheory.Langlands.Ac
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Full faithfulness on natural transformations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D E : Ac} {i : AF C D}

/-- Restriction along `i` is fully faithful among the functors satisfying `P`. -/
structure ExtendsNaturals (i : AF C D) (P : AF D E → Prop) : Prop where
  ext ⦃F G : AF D E⦄ : P F → P G → ∀ α β : AT F G,
    (∀ X, α.app (i X) = β.app (i X)) → α = β
  lift ⦃F G : AF D E⦄ : P F → P G → ∀ α : AT (i.seq F) (i.seq G),
    ∃ β : AT F G, ∀ X, β.app (i X) = α.app X

namespace ExtendsNaturals

variable {P Q : AF D E → Prop}
variable (h : i.ExtendsNaturals P) {F G : AF D E}

include h

theorem mono (hq : ∀ F, Q F → P F) : i.ExtendsNaturals Q where
  ext _ _ hf hg := h.ext (hq _ hf) (hq _ hg)
  lift _ _ hf hg := h.lift (hq _ hf) (hq _ hg)

/-- A natural identity propagates from the image. -/
theorem eq (hf : P F) (hg : P G) (α β : AT F G) (ha : ∀ X, α.app (i X) = β.app (i X)) :
    ∀ Y, α.app Y = β.app Y := by
  intro Y
  rw [h.ext hf hg α β ha]

theorem lift_iso (hf : P F) (hg : P G) (a : AI (i.seq F) (i.seq G)) :
    ∃ b : AI F G, ∀ X, b.app (i X) = a.app X := by
  obtain ⟨α, hu⟩ := h.lift hf hg a.hom
  obtain ⟨β, hv⟩ := h.lift hg hf a.inv
  have huv := h.eq hf hf (α.seq β) (.id _) (by intro X; rw [AT.seq_app, hu, hv]; exact (a.app X).hom_inv)
  have hvu := h.eq hg hg (β.seq α) (.id _) (by intro X; rw [AT.seq_app, hv, hu]; exact (a.app X).inv_hom)
  exact ⟨⟨fun Y => ⟨_, _, huv Y, hvu Y⟩, α.natural⟩, fun X => IsoA.ext (hu X)⟩

end ExtendsNaturals
end OAI.NumberTheory.Langlands.AF
