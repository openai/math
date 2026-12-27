module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact

/-!
# Comparing the epsilon choice of neutral component with the explicit open subgroup

Auxiliary theorems also show the epsilon choice gives an open immersion
with the expected image. For these, import this file in addition to
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {K L R : Type} [Field K] [Field L] [CommRing R]
    (G : GS K) [G.FiniteType] [G.IsSmooth]

namespace GS

lemma component_isNeutral : IsNeutral G.component.ι where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  ump _ _ _ _ := G.component_ump

namespace IsNeutral

variable {G} {H : GS K} {i : H ⟶ G} (hi : IsNeutral i)
include hi

lemma isoComponent : ∃ e : H ≅ G.component.obj, e.hom ≫ G.component.ι = i := by
  have h₁ := G.component_isNeutral
  have a := h₁.ump H hi.smooth hi.finiteType hi.geomConnected
  have b := hi.ump _ h₁.smooth h₁.finiteType h₁.geomConnected
  obtain ⟨u,hu⟩ := a.2 i
  obtain ⟨v,hv⟩ := b.2 G.component.ι
  dsimp only at hu hv
  refine ⟨⟨u,v, (hi.ump H hi.smooth hi.finiteType hi.geomConnected).1 ?_,
    (cancel_mono G.component.ι).mp ?_⟩,hu⟩
  · dsimp only
    rw [Category.assoc, hv, hu, Category.id_comp]
  · rw [Category.assoc, hu, hv, Category.id_comp]

lemma isOpenImmersion : IsOpenImmersion i.scheme.left := by
  obtain ⟨e,he⟩ := hi.isoComponent
  rw [← he, scheme_comp, Over.comp_left]
  have := (isIso_scheme_iff e.hom).mpr inferInstance
  infer_instance

lemma range_app {f : K →+* R} (x : G.pt f) :
    x ∈ (i.app f).range ↔ G.originComp.contains x := by
  obtain ⟨e,he⟩ := hi.isoComponent
  constructor
  · rintro ⟨y,rfl⟩
    rw [← he]
    exact (e.hom.app f y).property
  · intro hx
    have : e.inv ≫ i = G.component.ι := by rw [← he, e.inv_hom_id_assoc]
    exact ⟨e.inv.app f ⟨x,hx⟩, congr($(this).app f ⟨x,hx⟩)⟩

end IsNeutral
end GS

namespace Neron.Impl

lemma isNeutral : GS.IsNeutral G.neutralι :=
  Classical.epsilon_spec (p := fun x : (Σ H : GS K, H ⟶ G) => GS.IsNeutral x.2)
    ⟨⟨_,_⟩, G.component_isNeutral⟩

lemma neutralι_injective (f : K →+* R) :
    Function.Injective (G.neutralι.app f) := by
  have := (isNeutral G).isOpenImmersion
  exact (GS.mono_iff_app _).mp ((GS.mono_scheme_iff _).mp inferInstance) f

lemma neutralι_finite_quotient (f : K →+* L) :
    Finite (G.pt f ⧸ (G.neutralι.app f).range) :=
  G.finite_quotient_component f _ (fun x => ((isNeutral G).range_app x).mpr)

lemma neutralι_lie : Function.Bijective G.neutralι.lie := by
  have := (isNeutral G).isOpenImmersion
  exact GS.bijective_lie_open _

end Neron.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
