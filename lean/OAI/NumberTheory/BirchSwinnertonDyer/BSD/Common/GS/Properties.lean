module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Properties of group schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace GS

variable (G : GS R)

class LocallyFiniteType : Prop where
  exists_model : ∃ m : G.Model, LocallyOfFiniteType m.obj.hom

instance [h : G.LocallyFiniteType] (a : R →+* S) : (G.bc a).LocallyFiniteType where
  exists_model := by
    obtain ⟨m, h₁⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change LocallyOfFiniteType (pullback.snd m.obj.hom (spMap a))
    infer_instance

class FiniteType : Prop where
  exists_model : ∃ m : G.Model, LocallyOfFiniteType m.obj.hom ∧ QuasiCompact m.obj.hom

instance [h : G.FiniteType] (a : R →+* S) : (G.bc a).FiniteType where
  exists_model := by
    obtain ⟨m, h₁, h₂⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change LocallyOfFiniteType (pullback.snd m.obj.hom (spMap a)) ∧
      QuasiCompact (pullback.snd m.obj.hom (spMap a))
    exact ⟨by infer_instance, by infer_instance⟩

class IsSmooth : Prop where
  exists_model : ∃ m : G.Model, Smooth m.obj.hom

instance [h : G.IsSmooth] (a : R →+* S) : (G.bc a).IsSmooth where
  exists_model := by
    obtain ⟨m, h₁⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change Smooth (pullback.snd m.obj.hom (spMap a))
    infer_instance

class GeomConnected : Prop where
  exists_model : ∃ m : G.Model, GeometricallyConnected m.obj.hom

instance [h : G.GeomConnected] (a : R →+* S) : (G.bc a).GeomConnected where
  exists_model := by
    obtain ⟨m, h₁⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change GeometricallyConnected (pullback.snd m.obj.hom (spMap a))
    infer_instance

class Separated : Prop where
  exists_model : ∃ m : G.Model, IsSeparated m.obj.hom

instance [h : G.Separated] (a : R →+* S) : (G.bc a).Separated where
  exists_model := by
    obtain ⟨m, h₁⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change IsSeparated (pullback.snd m.obj.hom (spMap a))
    infer_instance


instance (priority := low) [h : G.FiniteType] : G.LocallyFiniteType where
  exists_model := by obtain ⟨m, h₁, _⟩ := h.exists_model; exact ⟨m, h₁⟩

instance (priority := low) [h : G.IsSmooth] : G.LocallyFiniteType where
  exists_model := by obtain ⟨m, h₁⟩ := h.exists_model; exact ⟨m, inferInstance⟩

lemma geomConn_of_geomInt {X Y : Scheme.{0}} (f : X ⟶ Y)
    [GeometricallyIntegral f] : GeometricallyConnected f := by
  constructor
  intro K _ i Z g h hpb
  have := GeometricallyIntegral.geometrically_isIntegral (f := f) _ _ _ hpb
  infer_instance

variable {K : Type} [Field K] (A : GS K) [hA : A.IsAV]

instance (priority := low) : A.FiniteType where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := hA.exists_model
    exact ⟨m, inferInstance, inferInstance⟩

instance (priority := low) : A.IsSmooth where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := hA.exists_model
    exact ⟨m, inferInstance⟩

instance (priority := low) : A.GeomConnected where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := hA.exists_model
    exact ⟨m, geomConn_of_geomInt _⟩

instance (priority := low) : A.Separated where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := hA.exists_model
    exact ⟨m, inferInstance⟩


end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
