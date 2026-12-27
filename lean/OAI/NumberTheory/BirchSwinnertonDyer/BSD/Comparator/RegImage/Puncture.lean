module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Platform

/-! # The canonical puncture -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open CategoryTheory AlgebraicGeometry Common Plate BSDSpec.RegImage
open scoped P6.RegImage

@[instance_reducible]
def puncture (E : EC ℚ) : Puncture E.spec E.sap.S where
  good := space_nice E.qp
  ι := spaceHom E.sap.ι.hom
  injective f := E.sap.ι.hom.app_injective_of_mono f
  punctured {S} _ f x := by
    change x ∈ Set.range (E.sap.ι.hom.app f) ↔ _
    constructor
    · rintro ⟨y,rfl⟩ K _ k
      have he := E.sap.ι.hom.naturality k (show k.comp f = k.comp f from rfl) y
      have : _ ∈ Set.range (E.sap.ι.hom.app (k.comp f)) := ⟨_, he⟩
      rw [E.sap_range] at this
      exact this
    · intro h
      rw [E.sap.ι.hom.range_app_of_open]
      rintro _ ⟨s,rfl⟩
      let k := spPreimage ((Spec (.of S)).fromSpecResidueField s)
      have : (E.qp.space.map k (show k.comp f = k.comp f from rfl) x)
          ∈ Set.range (E.sap.ι.hom.app (k.comp f)) := by
        rw [E.sap_range]
        exact h k
      rw [E.sap.ι.hom.range_app_local, Sch.support, Sch.probe_map, Scheme.Hom.comp_apply,
        spMap_spPreimage] at this
      erw [Scheme.fromSpecResidueField_apply] at this
      exact this
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
