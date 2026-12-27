module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV

/-!
# Properties stable under products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace GS

lemma geomConn_comp_split {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyConnected f] [GeometricallyConnected g] (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    GeometricallyConnected (f ≫ g) := by
  constructor
  refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr (fun K _ x => ?_)
  rw [← (pullbackRightPullbackFstIso g x f).hom.homeomorph.connectedSpace_iff,
    connectedSpace_iff_univ]
  have : ConnectedSpace ↥(pullback g x) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback g x)
  let t : pullback g x ⟶ pullback f (pullback.fst g x) :=
    pullback.lift (pullback.fst _ _ ≫ s) (𝟙 _) (by simp [hs])
  have h := Topology.IsQuotientMap.of_inverse t.continuous
    (pullback.snd f (pullback.fst g x)).continuous (by
      intro y; rw [← Scheme.Hom.comp_apply]; unfold t; rw [pullback.lift_snd]; rfl)
  exact Topology.IsCoinducing.isConnected_preimage_of_isClosed
    (Scheme.Hom.isConnected_preimage_singleton (pullback.snd _ _)) h.isCoinducing
    isClosed_univ isConnected_univ

lemma has_section (G : GS R) :
    ∃ s, s ≫ G.scheme.hom = 𝟙 _ :=
  ⟨_, (Over.w (G.model.equiv (.id R) (0 : G.pt _))).trans spMap_id⟩


variable {ι : Type} [Finite ι] {G H : GS R}


lemma LocallyFiniteType.of_iso (e : G ≅ H) [h : H.LocallyFiniteType] : G.LocallyFiniteType := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

instance : (trivial R).LocallyFiniteType where
  exists_model := by
    refine ⟨Sch.trivialModel R, ?_⟩
    change LocallyOfFiniteType (𝟙 (Spec (.of R)))
    infer_instance

instance [G.LocallyFiniteType] [H.LocallyFiniteType] : (G.prod H).LocallyFiniteType where
  exists_model := by
    refine ⟨Sch.prodModel G.model H.model, ?_⟩
    change LocallyOfFiniteType (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    infer_instance

instance (J : ι → GS R) [h : ∀ i, (J i).LocallyFiniteType] : (pi J).LocallyFiniteType :=
  pi_property LocallyFiniteType (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h

lemma FiniteType.of_iso (e : G ≅ H) [h : H.FiniteType] : G.FiniteType := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

instance : (trivial R).FiniteType where
  exists_model := by
    refine ⟨Sch.trivialModel R, ?_⟩
    change LocallyOfFiniteType (𝟙 (Spec (.of R))) ∧ QuasiCompact (𝟙 (Spec (.of R)))
    exact ⟨inferInstance, inferInstance⟩

instance [G.FiniteType] [H.FiniteType] : (G.prod H).FiniteType where
  exists_model := by
    refine ⟨Sch.prodModel G.model H.model, ?_⟩
    change LocallyOfFiniteType (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom) ∧
      QuasiCompact (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    exact ⟨inferInstance, inferInstance⟩

instance (J : ι → GS R) [h : ∀ i, (J i).FiniteType] : (pi J).FiniteType :=
  pi_property FiniteType (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h

lemma IsSmooth.of_iso (e : G ≅ H) [h : H.IsSmooth] : G.IsSmooth := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

instance : (trivial R).IsSmooth where
  exists_model := by
    refine ⟨Sch.trivialModel R, ?_⟩
    change Smooth (𝟙 (Spec (.of R)))
    infer_instance

instance [G.IsSmooth] [H.IsSmooth] : (G.prod H).IsSmooth where
  exists_model := by
    refine ⟨Sch.prodModel G.model H.model, ?_⟩
    change Smooth (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    infer_instance

instance (J : ι → GS R) [h : ∀ i, (J i).IsSmooth] : (pi J).IsSmooth :=
  pi_property IsSmooth (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h

lemma GeomConnected.of_iso (e : G ≅ H) [h : H.GeomConnected] : G.GeomConnected := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

instance : (trivial R).GeomConnected where
  exists_model := by
    refine ⟨Sch.trivialModel R, ?_⟩
    change GeometricallyConnected (𝟙 (Spec (.of R)))
    let := geomInt_iso (𝟙 (Spec (.of R)))
    exact geomConn_of_geomInt _

instance [G.GeomConnected] [H.GeomConnected] : (G.prod H).GeomConnected where
  exists_model := by
    refine ⟨Sch.prodModel G.model H.model, ?_⟩
    change GeometricallyConnected (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    obtain ⟨s,h⟩ := H.has_section
    exact geomConn_comp_split _ _ (pullback.lift (𝟙 _) (G.scheme.hom ≫ s) (by simp [h]))
      (pullback.lift_fst _ _ _)

instance (J : ι → GS R) [h : ∀ i, (J i).GeomConnected] : (pi J).GeomConnected :=
  pi_property GeomConnected (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h

lemma Separated.of_iso (e : G ≅ H) [h : H.Separated] : G.Separated := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

instance : (trivial R).Separated where
  exists_model := by
    refine ⟨Sch.trivialModel R, ?_⟩
    change IsSeparated (𝟙 (Spec (.of R)))
    infer_instance

instance [G.Separated] [H.Separated] : (G.prod H).Separated where
  exists_model := by
    refine ⟨Sch.prodModel G.model H.model, ?_⟩
    change IsSeparated (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    infer_instance

instance (J : ι → GS R) [h : ∀ i, (J i).Separated] : (pi J).Separated :=
  pi_property Separated (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h


end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
