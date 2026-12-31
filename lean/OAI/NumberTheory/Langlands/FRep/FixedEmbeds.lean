module

public import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Embeddings and fixed spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H] {X Y : FRep k G}
  (S : Subgroup G)

theorem Embeds.fixedDim_le (h : X.Embeds Y) : X.fixedDim S ≤ Y.fixedDim S := by
  obtain ⟨f, hf⟩ := h
  exact LinearMap.finrank_le_finrank_of_injective (f := Hom.fixedSubmodule f S)
    (fun _ _ e => Subtype.ext (hf (congr_arg Subtype.val e)))

variable [S.Normal]

theorem Embeds.fixed (h : X.Embeds Y) : (X.fixed S).Embeds (Y.fixed S) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.fixed S, fun _ _ e => Subtype.ext (hf (congr_arg Subtype.val e))⟩

theorem Embeds.into_fixed (h : X.Embeds Y) (hs : S ≤ X.ρ.ker) :
    X.Embeds (Y.fixed S) :=
  (X.fixed_iso_of_le S hs).symm.embeds.trans (h.fixed S)

theorem fixed_iso (h : X.Embeds Y) (hs : S ≤ X.ρ.ker) (hd : X.dim = Y.fixedDim S) :
    (Y.fixed S).Iso X :=
  ((h.into_fixed S hs).iso_of_dim hd).symm

theorem fixed_comp (X : FRep k G) (f : H →* G) (T : Subgroup H) [T.Normal] (h : T.map f = S) :
    ((X.comp f).fixed T).Iso ((X.fixed S).comp f) := by
  refine fixed_iso T ((X.embeds_fixed S).comp f) ?_ ?_
  · intro a ha
    exact X.le_ker_fixed S (h ▸ Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
  · rw [fixedDim_comp, h, dim_comp, dim_fixed]

end OAI.NumberTheory.Langlands.FRep
