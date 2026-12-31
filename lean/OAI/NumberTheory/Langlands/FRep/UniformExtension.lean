module

public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Langlands.FRep.CoeffUnique.Descend
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Uniformity over extensions

If a conclusion about tensor-generated labels ascends along extensions,
uniformity over all finite extensions follows from the pointwise result.
The proof is the manuscript reduction to finitely many fields; we use
unique continuation instead of component groups of monodromy.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Filter

variable {k F : Type} [Field k] [Field F] [NumberField F]

public theorem eventually_all_extensions
    {ι : Type*} {l : Filter ι} (X : FRep k (AbsGal F))
    (P : ι → {K : Type} → [Field K] → [NumberField K] → ClosureHom F K →
      FRep k (AbsGal K) → Prop)
    (hp : ∀ (K : Type) [Field K] [NumberField K] (f : ClosureHom F K),
      ∀ᶠ i in l, ∀ Y, (X.galRes f).TensorGenerated Y → P i f Y)
    (he : ∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
      (f : ClosureHom F K) (g : ClosureHom K L) Y Z, (X.galRes f).TensorGenerated Y →
      Z.Iso (Y.galRes g) → ∀ i, P i f Y → P i (g.comp f) Z) :
    ∀ᶠ i in l, ∀ (K : Type) [Field K] [NumberField K] (f : ClosureHom F K) Y,
      (X.galRes f).TensorGenerated Y → P i f Y := by
  obtain ⟨U, hu⟩ := X.exists_openNormal_coeffUnique
  let q := QuotientGroup.mk' U.toSubgroup
  suffices ∀ᶠ i in l, ∀ D, ∀ (L : Type) [Field L] [NumberField L]
      (j : ClosureHom F L), j.range.map q = D →
      ∀ Z, (X.galRes j).TensorGenerated Z → P i j Z by
    exact this.mono (fun i hi K _ _ f => hi _ K f rfl)
  have : Finite (AbsGal F ⧸ U.toSubgroup) := by infer_instance
  have : Finite (Subgroup (AbsGal F ⧸ U.toSubgroup)) :=
    Finite.of_injective _ SetLike.coe_injective
  refine eventually_all.mpr fun D => ?_
  have sub : U.toSubgroup ≤ D.comap q :=
    fun x hx => by
      have h : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      exact show q x ∈ D from h.symm ▸ D.one_mem
  obtain ⟨K, _, f, hf, hr⟩ :=
    ClosureHom.exists_range ⟨_, Subgroup.isOpen_mono sub U.isOpen⟩
  have : NumberField K :=
    letI := f.base.toAlgebra
    have : Module.Finite F K := hf
    NumberField.of_module_finite F K
  filter_upwards [hp K f] with i hi L _ _ j hj Z hz
  have hjf : j.range ≤ f.range := fun x hx => hr.ge (hj.le ⟨x, hx, rfl⟩)
  obtain ⟨g, rfl⟩ := f.exists_factor hf j hjf
  have eq : X.galRes (g.comp f) = (X.galRes f).galRes g := by
    have em : (g.comp f).galMap.toMonoidHom = f.galMap.toMonoidHom.comp g.galMap.toMonoidHom :=
      MonoidHom.ext (g.comp_galMap_apply f)
    rw [galRes, em]
    rfl
  rw [eq] at hz
  have emb : Topology.IsOpenEmbedding f.galMap :=
    ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap hf)).isEmbedding,
      f.isOpen_range hf⟩
  have hc : (X.galRes f).CoeffUnique (f.galMap ⁻¹' ↑U) :=
    hu.comp f.galMap.toMonoidHom emb.isOpenMap
  have ha : ∀ x, ∃ y, f.galMap ((g.galMap y)⁻¹ * x) ∈ U := by
    intro x
    have hx : q (f.galMap x) ∈ D := hr.le ⟨x, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hj.ge hx
    refine ⟨y, ?_⟩
    rw [map_mul, map_inv, ← g.comp_galMap_apply f]
    exact QuotientGroup.eq.mp hy
  obtain ⟨Y, hy, e⟩ := hc.descend g.galMap.toMonoidHom (g.isOpen_range g.finite) ha hz
  exact he f g Y Z hy e i (hi _ hy)

end OAI.NumberTheory.Langlands.FRep
