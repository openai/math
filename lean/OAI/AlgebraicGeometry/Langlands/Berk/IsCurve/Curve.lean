module

public import OAI.AlgebraicGeometry.Langlands.CurveCriteria
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.AnalyticLocalization

import OAI.AlgebraicGeometry.Langlands.Berk.Connected
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.Affinoid.DomainFlat
import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.DomainTopology
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateFactorial
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Affinoid curves
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Berk.IsCurve

open Affinoid IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {R : Type} [CommRing R] [Algebra K R]

lemma of_loc (hc : IsCurve R) {f : R →ₐ[K] B} (hf : IsAnalyticLocalization f)
    (hb : ConnectedSpace (Berk B)) : IsCurve B := by
  have := hc.1
  have := isNoetherianRing K B
  have : Nontrivial B := ⟨0,1,fun he => by simpa using congrArg (Classical.arbitrary (Berk B)) he⟩
  have hd : PureDim B 1 := fun m hm =>
    (hf.height m hm).trans (hc.pure _ (isMaximal_comap f m hm))
  refine of_local hd ((preconnectedSpace_iff K).mp inferInstance) (fun m hm => ?_)
  let p := m.comap f
  let g := Localization.localRingHom p m f.toRingHom rfl
  have he : g.comp (algebraMap R _) = (algebraMap B _).comp f.toRingHom :=
    RingHom.ext (Localization.localRingHom_to_map p m _ rfl)
  have he' : (maximalIdeal (Localization.AtPrime p)).map g =
      maximalIdeal (Localization.AtPrime m) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, he, ← Ideal.map_map,
      show p.map f.toRingHom = m from hf.map_comap m hm, Localization.AtPrime.map_eq_maximalIdeal]
  obtain ⟨⟨a,ha⟩⟩ := hc.principal p
  refine ⟨⟨g a, ?_⟩⟩
  rw [←he',ha, Ideal.map_span, Set.image_singleton]

lemma dom (hc : IsCurve A) {U} {f : A →ₐ[K] B} (hf : IsDom U f)
    (hu : IsConnected U) : IsCurve B := by
  have := isConnected_iff_connectedSpace.mp hu
  exact hc.of_loc hf.isAnalyticLocalization
    (hf.homeomorph.symm.surjective.connectedSpace hf.homeomorph.symm.continuous)

variable (K) in
lemma exists_region (hc : IsCurve A) {x : Berk A} {U} (hu : U ∈ nhds x) :
    ∃ V ∈ nhds x, V ⊆ U ∧
      ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), IsDom V f ∧ IsCurve B := by
  obtain ⟨V,hv,⟨B,f,h⟩,hw,hvu⟩ := exists_connected_region K hu
  exact ⟨V,hv,hvu,B,f,h,hc.dom h hw⟩

variable (K) in
lemma disk : IsCurve (TateAlg Unit K) := by
  exact of_normal (by simpa using pureDim_tate K Unit)

end OAI.AlgebraicGeometry.Langlands.Berk.IsCurve
