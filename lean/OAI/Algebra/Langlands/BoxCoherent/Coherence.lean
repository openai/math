module

public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Some elementary coherent-module arguments

Auxiliary to the box-small category.
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands

open Function Submodule

/-- Property that all finitely generated submodules are finitely presented.
This variant doesn't require the ambient module to be finite itself. -/
def BoxCoherent (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ X : Submodule R M, X.FG → Module.FinitePresentation R X

namespace BoxCoherent

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {P : Type*} [AddCommGroup P] [Module R P]
  {Q : Type*} [AddCommGroup Q] [Module R Q]

theorem fp_range (h : BoxCoherent R N) [Module.Finite R M] (f : M →ₗ[R] N) :
    Module.FinitePresentation R f.range :=
  h _ (Module.Finite.iff_fg.mp (Module.Finite.range f))

theorem fg_ker (h : BoxCoherent R N) [Module.Finite R M] (f : M →ₗ[R] N) :
    f.ker.FG := by
  have := h.fp_range f
  rw [← LinearMap.ker_rangeRestrict]
  exact Module.FinitePresentation.fg_ker _ f.surjective_rangeRestrict

theorem fp_of_injective (h : BoxCoherent R N) [Module.Finite R M]
    (f : M →ₗ[R] N) (hf : Injective f) : Module.FinitePresentation R M :=
  (LinearEquiv.ofInjective f hf).finitePresentation_iff.mpr (h.fp_range f)

theorem fp (h : BoxCoherent R M) [Module.Finite R M] : Module.FinitePresentation R M :=
  h.fp_of_injective .id injective_id

theorem of_injective (h : BoxCoherent R N) (f : M →ₗ[R] N) (hf : Injective f) :
    BoxCoherent R M := by
  intro X hX
  have := Module.Finite.of_fg hX
  exact h.fp_of_injective (f.comp X.subtype) (hf.comp X.subtype_injective)

theorem subsingleton (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Subsingleton M] : BoxCoherent R M := by
  intro X _
  infer_instance

private theorem extension_kernel (f : M →ₗ[R] N) (hf : BoxCoherent R f.ker)
    (hn : BoxCoherent R N) [Module.Finite R Q] (g : Q →ₗ[R] M) :
    g.ker.FG := by
  let X := (f.comp g).ker
  have : Module.Finite R X := Module.Finite.of_fg (hn.fg_ker (f.comp g))
  let k : X →ₗ[R] f.ker := (g.comp X.subtype).codRestrict _ (fun x ↦ x.2)
  have e : k.ker.map X.subtype = g.ker := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    · intro ha
      have hax : a ∈ X := LinearMap.mem_ker.mpr (by
        rw [LinearMap.comp_apply, LinearMap.mem_ker.mp ha, map_zero])
      exact ⟨⟨a,hax⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp ha)), rfl⟩
  rw [← e]
  exact (hf.fg_ker k).map _

theorem extension (f : M →ₗ[R] N) (hf : BoxCoherent R f.ker)
    (hn : BoxCoherent R N) : BoxCoherent R M := by
  intro Y hY
  have := Module.Finite.of_fg hY
  obtain ⟨n,h,hh⟩ := Module.Finite.exists_fin' R Y
  apply Module.finitePresentation_of_surjective h hh
  rw [← LinearMap.ker_comp_of_ker_eq_bot h (ker_subtype Y)]
  exact extension_kernel f hf hn _

theorem equiv (h : BoxCoherent R M) (e : M ≃ₗ[R] N) : BoxCoherent R N :=
  h.of_injective e.symm.toLinearMap e.symm.injective

theorem of_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Injective f) (he : Exact f g)
    (hm : BoxCoherent R M) (hp : BoxCoherent R P) :
    BoxCoherent R N :=
  extension g (he.linearMap_ker_eq ▸ hm.equiv (LinearEquiv.ofInjective f hf)) hp

theorem comap_fg (f : M →ₗ[R] N) (hf : Surjective f) (hk : f.ker.FG)
    (Y : Submodule R N) (hy : Y.FG) : (Y.comap f).FG := by
  apply fg_of_fg_map_of_fg_inf_ker f
  · rwa [map_comap_eq, LinearMap.range_eq_top.mpr hf, top_inf_eq]
  · rwa [inf_eq_right.mpr (LinearMap.ker_le_comap _)]

theorem of_surjective (h : BoxCoherent R M) (f : M →ₗ[R] N) (hf : Surjective f)
    (hk : f.ker.FG) : BoxCoherent R N := by
  intro Y hy
  let X := Y.comap f
  have : Module.FinitePresentation R X := h _ (comap_fg f hf hk _ hy)
  let k : X →ₗ[R] Y := (f.comp X.subtype).codRestrict _ (fun x ↦ x.2)
  apply Module.finitePresentation_of_surjective k
  · rintro ⟨y, hy⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨⟨x,hy⟩, rfl⟩
  · apply (fg_map_iff _ X.subtype_injective).mp
    erw [LinearMap.ker_codRestrict, LinearMap.ker_comp, map_comap_subtype,
      inf_eq_right.mpr (LinearMap.ker_le_comap _)]
    exact hk

theorem prod (hm : BoxCoherent R M) (hn : BoxCoherent R N) :
    BoxCoherent R (M × N) := by
  apply extension (LinearMap.snd R M N) _ hn
  rw [LinearMap.ker_snd]
  exact hm.equiv (LinearEquiv.ofInjective _ LinearMap.inl_injective)

theorem pi_const (hm : BoxCoherent R M) (ι : Type*) [Finite ι] :
    BoxCoherent R (ι → M) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact ih.equiv (LinearEquiv.piCongrLeft R (fun _ ↦ M) e)
  | h_empty => exact subsingleton _ _
  | h_option ih => exact (hm.prod ih).equiv (LinearEquiv.piOptionEquivProd R (M := fun _ ↦ M)).symm

end BoxCoherent
end OAI.Algebra.Langlands
