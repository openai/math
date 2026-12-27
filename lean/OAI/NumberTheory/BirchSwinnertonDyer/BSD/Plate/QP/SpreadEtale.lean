module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadArrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vectors

/-!
# Spreading finite étale covers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

namespace QP

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {D : RingNet I S} {a : R →+* S}

@[instance_reducible]
def bcEq (X : QP R) {a b : R →+* S} (h : a = b) : X.bc a ≅ X.bc b :=
  isoMk (X.space.bcEq h)

theorem eventually_finite_etale {X : QP R} {Y : QP S} (b : D.Base a)
    (f : Y ⟶ X.bc a)
    (hf : IsFinite f.hom.scheme.left) (he : Etale f.hom.scheme.left) :
    ∀ᶠ i in atTop, ∃ (Z : QP (D.obj i)) (g : Z ⟶ X.bc (b.of i)),
      IsFinite g.hom.scheme.left ∧ Etale g.hom.scheme.left ∧
      ∃ e : Z.bc (D.ι i) ≅ Y,
        e.hom ≫ f = g.bc (D.ι i) ≫ (X.bcEq (b.ι_of i)).hom := by
  have hX : X.space.FP := ⟨inferInstance,inferInstance,inferInstance⟩
  have hY : Y.space.FP := ⟨inferInstance,inferInstance,inferInstance⟩
  filter_upwards [spreadable_finite_etale.eventually_arrow b hX hY f.hom ⟨hf,he⟩] with i hi
  obtain ⟨Z,g,-,⟨fin,et⟩,e,h⟩ := hi
  exact ⟨(X.bc (b.of i)).ofAffineHom g,⟨g⟩,fin,et,isoMk e,hom_ext h⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
