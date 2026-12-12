module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-! # Points lifting over an open in the isomorphism locus -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

public theorem existsUnique_lift {X Y : Scheme.{0}} {f : Y ⟶ X} {U : X.Opens}
    (h : IsIso (f ∣_ U)) {R : Type} [CommRing R] [IsLocalRing R]
    (x : X.pt R) (hx : x.support ∈ U) :
    ∃! y : Y.pt R, f.pt y = x := by
  have hs : Set.range x.hom ⊆ OAI.NumberTheory.Vojta.Geometry.isoLocus f := by
    rintro _ ⟨z, rfl⟩
    exact OAI.NumberTheory.Vojta.Geometry.mem_isoLocus.mpr ⟨_, h, (x.specializes_support z).mem_open U.isOpen hx⟩
  obtain ⟨y, he, hu⟩ := OAI.NumberTheory.Vojta.Geometry.existsUnique_lift_of_range_subset_isoLocus x.hom hs
  exact ⟨⟨y⟩, Scheme.pt.ext he,
    fun z hz => Scheme.pt.ext (hu z.hom (congrArg Scheme.pt.hom hz))⟩

end OAI.NumberTheory.EffectiveVojta
