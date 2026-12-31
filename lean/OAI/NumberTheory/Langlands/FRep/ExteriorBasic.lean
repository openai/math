module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

/-!
# Functoriality of exterior powers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

noncomputable section

open Function

variable {k : Type} [Field k] {G : Type*} [Group G]
  {X Y Z : FRep k G} (n : ℕ)

/-- Exterior power of an intertwiner. -/
def Hom.exterior (f : X.Hom Y) : (X.exterior n).Hom (Y.exterior n) where
  toLinearMap := exteriorPower.map n f.toLinearMap
  isIntertwining' g := by
    rw [exterior_ρ, exterior_ρ, ← exteriorPower.map_comp, ← exteriorPower.map_comp,
      f.isIntertwining']

lemma Hom.exterior_injective {f : X.Hom Y} (hf : Injective f) :
    Injective (f.exterior n) :=
  exteriorPower.map_injective_field (f := f.toLinearMap) hf

lemma Hom.exterior_surjective {f : X.Hom Y} (hf : Surjective f) :
    Surjective (f.exterior n) :=
  exteriorPower.map_surjective (f := f.toLinearMap) hf

/-- Exterior power of an intertwining equivalence. -/
def Equiv.exterior (e : X.Equiv Y) : (X.exterior n).Equiv (Y.exterior n) :=
  (Hom.exterior n e.toIntertwiningMap).ofBijective
    ⟨Hom.exterior_injective _ e.toLinearEquiv.injective,
      Hom.exterior_surjective _ e.toLinearEquiv.surjective⟩

lemma Iso.exterior (h : X.Iso Y) : (X.exterior n).Iso (Y.exterior n) := by
  obtain ⟨e⟩ := h
  exact ⟨e.exterior n⟩

lemma Embeds.exterior (h : X.Embeds Y) : (X.exterior n).Embeds (Y.exterior n) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.exterior n, Hom.exterior_injective n hf⟩

lemma exterior_zero (X : FRep k G) : (X.exterior 0).Iso 1 :=
  ⟨.mk (exteriorPower.zeroEquiv k X) fun g ↦ exteriorPower.zeroEquiv_naturality (X.ρ g)⟩

lemma exterior_one (X : FRep k G) : (X.exterior 1).Iso X :=
  ⟨.mk (exteriorPower.oneEquiv k X) fun g ↦ exteriorPower.oneEquiv_naturality (X.ρ g)⟩

lemma exterior_comp {H : Type*} [Group H] (X : FRep k G) (f : H →* G) :
    (X.comp f).exterior n = (X.exterior n).comp f := rfl
