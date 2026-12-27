module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat

/-!
# Affine curves admit strict spec models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


namespace QP
open Common AlgebraicGeometry
variable {k : Type} [Field k]

lemma AffCurve.iso {X Y : QP k} [X.AffCurve] (e : X ≅ Y) : Y.AffCurve := by
  have aux (P : MorphismProperty Scheme) [P.RespectsIso] (h : P X.space.scheme.hom) :
      P Y.space.scheme.hom := by
    rwa [← Over.w e.inv.hom.scheme, P.cancel_left_of_respectsIso]
  exact ⟨aux @IsAffineHom inferInstance, aux _ inferInstance, aux _ inferInstance⟩

lemma exists_spec_model (X : QP k) [X.AffCurve] :
    ∃ (R : Type) (_ : CommRing R) (a : k →+* R) (ha : a.Smooth),
      (spec a ha).AffCurve ∧ Nonempty (X ≅ spec a ha) := by
  have : IsAffine X.space.scheme.left := isAffine_of_isAffineHom X.space.scheme.hom
  obtain ⟨c,hc⟩ := GeoOps.exists_top_chart X.space
  let e : X ≅ X.chart c := isoMk (asIso c.hom).symm
  exact ⟨_, _, _, _, AffCurve.iso e, ⟨e⟩⟩

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
