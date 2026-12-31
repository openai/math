module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.Prolong
public import OAI.NumberTheory.Langlands.GoodContact.ComapContact

/-! Contact after passage to a number field (P2). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F]

namespace PlacePt

variable (x : PlacePt K) (ι : ClosureHom ℚ F)

/-- Field contact: restrict to the field motion subgroup and multiply by the
absolute local degree. Still extended by zero at the identity. -/
def fieldContact : Measure (ZF K ι) :=
  absDegree (x.place ι).Comp • (x.contact.comap (ZF.subtype K ι))

lemma good_fieldContact : GoodContact (x.DF ι) (x.fieldContact ι) :=
  (x.good_contact.comap (KF.subtype K ι)
    (KF K ι).isOpen.isOpenEmbedding_subtypeVal).nsmul (absDegree_pos _)

instance : SigmaFinite (x.fieldContact ι) := (x.good_fieldContact ι).finite.sigmaFinite

lemma fieldContact_smul (z : ZF K ι) :
    (ZF.subtype K ι z • x).fieldContact ι =
      (x.fieldContact ι).map (fun y => z * y * z⁻¹) := by
  rw [fieldContact, fieldContact, place_smul, contact_smul, Measure.map_smul _ (by fun_prop)]
  congr 1
  ext s hs
  let i := ZF.subtype K ι
  have hi : MeasurableEmbedding i := (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding
  rw [hi.comap_apply, Measure.map_apply (by fun_prop) (hi.measurableSet_image' hs),
    Measure.map_apply (by fun_prop) hs, hi.comap_apply]
  congr 1
  change (fun y => i z * y * (i z)⁻¹) ⁻¹' (i '' s) = i '' _
  ext y
  constructor
  · rintro ⟨w,hw,e⟩
    change i w = i z * y * (i z)⁻¹ at e
    refine ⟨z⁻¹ * w * z, ?_, ?_⟩
    · simp [mul_assoc, hw]
    · simp [e, mul_assoc]
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,hw,by simp⟩

end PlacePt

namespace Prolong

variable {ι : ClosureHom ℚ F} {v : Place F} (P : Prolong K ι v)

/-- Field contact at a prolongation. -/
abbrev fieldContact : Measure (ZF K ι) := P.pt.fieldContact ι

lemma fieldContact_eq :
    P.fieldContact = absDegree v.Comp • (P.pt.contact.comap (ZF.subtype K ι)) := by
  rw [fieldContact, PlacePt.fieldContact, place]

lemma good_fieldContact : GoodContact P.D P.fieldContact := P.pt.good_fieldContact ι

end Prolong

end OAI.NumberTheory.Langlands
