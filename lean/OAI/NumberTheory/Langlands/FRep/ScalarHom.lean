module

public import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.RepresentationTheory.Langlands.LinearBC.Intertwine
import Mathlib.RingTheory.Flat.Basic

/-!
# Hom and scalar extension

Scalar extension induces base change on Hom spaces and, over
infinite fields, reflects isomorphisms and embeddings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

open scoped TensorProduct

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  (X Y Z : FRep k G)

section Algebra

variable (l) [Algebra k l]

theorem embeds_baseChange_iff [Infinite k] :
    (X.baseChange l).Embeds (Y.baseChange l) ↔ X.Embeds Y := by
  refine ⟨?_, Embeds.baseChange l⟩
  rintro ⟨f, hf⟩
  obtain ⟨u, hu, hi⟩ := LinearBC.exists_injective_of_baseChange X.ρ Y.ρ
    f.toLinearMap f.isIntertwining' hf
  exact ⟨⟨u, hu⟩, hi⟩

theorem iso_baseChange_iff [Infinite k] :
    (X.baseChange l).Iso (Y.baseChange l) ↔ X.Iso Y := by
  refine ⟨?_, Iso.baseChange l⟩
  rintro ⟨e⟩
  obtain ⟨u, hu⟩ := LinearBC.exists_equiv_of_baseChange X.ρ Y.ρ
    e.toLinearEquiv e.isIntertwining'
  exact ⟨.mk u hu⟩

variable {X Y}

variable {l} in
theorem Iso.of_baseChange [Infinite k]
    (h : (X.baseChange l).Iso (Y.baseChange l)) : X.Iso Y :=
  (iso_baseChange_iff ..).mp h

open Representation.IntertwiningMap

theorem Hom.baseChange_add (f g : X.Hom Y) :
    (f + g).baseChange l = f.baseChange l + g.baseChange l :=
  Representation.IntertwiningMap.ext (LinearMap.baseChange_add f.toLinearMap g.toLinearMap)

theorem Hom.baseChange_smul (c : k) (f : X.Hom Y) :
    (c • f).baseChange l = algebraMap k l c • f.baseChange l := by
  apply Representation.IntertwiningMap.ext
  change (c • f.toLinearMap).baseChange l = _ • f.toLinearMap.baseChange l
  rw [LinearMap.baseChange_smul, algebraMap_smul]

variable (X Y)

/-- Extension on intertwiners as a semilinear map. -/
def baseChangeHom : X.Hom Y →ₛₗ[algebraMap k l] (X.baseChange l).Hom (Y.baseChange l) where
  toFun := Hom.baseChange l
  map_add' := Hom.baseChange_add l
  map_smul' := Hom.baseChange_smul l

variable {X Y} in
@[simp] theorem baseChangeHom_apply (f : X.Hom Y) :
    X.baseChangeHom l Y f = f.baseChange l := rfl

theorem isBC_baseChangeHom : IsBC (X.baseChangeHom l Y) := by
  let h := isBC_extendSL k l (X.Hom Y)
  let L := h.lift (X.baseChangeHom l Y)
  have e : toLinearMapl _ _ ∘ₗ L =
      LinearBC.homEquiv k l X Y ∘ₗ (toLinearMapl X.ρ Y.ρ).baseChange l := by
    apply h.ext
    intro x
    change (L (extendSL k l _ x)).toLinearMap =
      LinearBC.homEquiv k l X Y (1 ⊗ₜ[k] x.toLinearMap)
    rw [show L _ = x.baseChange l from h.lift_apply _ _, LinearBC.homEquiv_tmul, one_smul]
    rfl
  refine h.iff_bijective_lift.mpr ⟨?_, ?_⟩
  · apply Function.Injective.of_comp (f := toLinearMapl _ _)
    change Function.Injective ⇑(toLinearMapl _ _ ∘ₗ L)
    rw [e]
    exact (LinearBC.homEquiv k l X Y).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (toLinearMapl _ _)
        (toLinearMap_injective X.ρ Y.ρ))
  · intro f
    obtain ⟨J, s, b, g, hg, hf⟩ := LinearBC.exists_sum_intertwining X.ρ Y.ρ
      f.toLinearMap f.isIntertwining'
    let φ : J → X.Hom Y := fun j => ⟨g j, hg j⟩
    refine ⟨∑ j ∈ s, b j ⊗ₜ[k] φ j, Representation.IntertwiningMap.ext ?_⟩
    change (toLinearMapl _ _ ∘ₗ L) _ = _
    rw [e, hf, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact LinearBC.homEquiv_tmul l (b j) (g j)

/-- Hom commutes with scalar extension. -/
def baseChangeHomEquiv :
    l ⊗[k] X.Hom Y ≃ₗ[l] (X.baseChange l).Hom (Y.baseChange l) :=
  (X.isBC_baseChangeHom l Y).fromTensor

variable {X Y} in
theorem baseChangeHomEquiv_tmul (c : l) (f : X.Hom Y) :
    X.baseChangeHomEquiv l Y (c ⊗ₜ[k] f) = c • f.baseChange l :=
  (X.isBC_baseChangeHom l Y).fromTensor_tmul c f

@[simp] theorem homDim_baseChange :
    (X.baseChange l).homDim (Y.baseChange l) = X.homDim Y :=
  (X.baseChangeHomEquiv l Y).finrank_eq.symm.trans Module.finrank_baseChange

end Algebra

variable (σ : k →+* l)

theorem embeds_map_iff [Infinite k] :
    (X.map σ).Embeds (Y.map σ) ↔ X.Embeds Y :=
  letI := σ.toAlgebra
  X.embeds_baseChange_iff l Y

theorem iso_map_iff [Infinite k] :
    (X.map σ).Iso (Y.map σ) ↔ X.Iso Y :=
  letI := σ.toAlgebra
  X.iso_baseChange_iff l Y

variable {X Y σ} in
theorem Iso.of_map [Infinite k]
    (h : (X.map σ).Iso (Y.map σ)) : X.Iso Y :=
  (iso_map_iff ..).mp h

/-- Extension on intertwiners as a semilinear map. -/
def mapHom : X.Hom Y →ₛₗ[σ] (X.map σ).Hom (Y.map σ) :=
  letI := σ.toAlgebra
  X.baseChangeHom l Y

variable {X Y} in
@[simp] theorem mapHom_apply (f : X.Hom Y) :
    X.mapHom Y σ f = f.map σ := rfl

theorem isBC_mapHom : IsBC (X.mapHom Y σ) :=
  letI := σ.toAlgebra
  X.isBC_baseChangeHom l Y

@[simp] theorem homDim_map :
    (X.map σ).homDim (Y.map σ) = X.homDim Y :=
  letI := σ.toAlgebra
  X.homDim_baseChange l Y

end OAI.NumberTheory.Langlands.FRep
