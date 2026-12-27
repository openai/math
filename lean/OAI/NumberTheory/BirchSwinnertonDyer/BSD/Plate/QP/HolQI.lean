module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ComplexSheaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Holo

/-!
# Filtered holomorphic to smooth comparison

`holSmooth_qi`, `holSmoothF_qi` give the QIs on stalks (hence also on RΓ).
Just an application of Forms comparisons after recognizing holomorphic
forms inside smooth by `holSmooth_range`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic

namespace QP

variable {R : Type} [CommRing R] (X : QP R) (r : R →+* ℂ)

lemma range_holSmooth :
    (X.holSmooth r).range = (X.space.scene r).hol := by
  ext x z
  obtain ⟨a,h,rfl⟩ := (X.space.scene r).exists_germ z
  exact (X.holSmooth_range r h).trans ((X.space.scene r).germ_mem_hol h).symm

def holIso :
    ((Boundary.none X).forms (.hol r)).Hom (X.space.scene r).hol.sheaf :=
  (X.holSmooth r).codRestrict _ (fun x z => by rw [← range_holSmooth]; exact ⟨_,rfl⟩)

lemma holIso_bijective : (X.holIso r).Bijective := by
  intro x
  constructor
  · intro a b e
    exact X.holSmooth_injective r x (congrArg Subtype.val e)
  · intro b
    have hb : b.val ∈ (X.holSmooth r).range x := by
      rw [range_holSmooth]; exact b.prop
    obtain ⟨a,ha⟩ := hb
    exact ⟨a,Subtype.ext ha⟩

lemma holSmooth_qi : (X.holSmooth r).QI :=
  (X.space.scene r).hol_qi.comp (X.holIso_bijective r).qi

lemma holSmooth_maps_tail (p) :
    (X.holSmooth r).Maps (((Boundary.none X).forms (.hol r)).tail p)
      ((X.space.scene r).F p) := by
  intro x z hz
  exact (X.space.scene r).hol_maps_tail p x _
    ((X.holIso r).maps_tail₀ p x z hz)

abbrev holSmoothF (p) :=
  (X.holSmooth r).subMap _ _ (X.holSmooth_maps_tail r p)

lemma holSmoothF_linear (p) : (X.holSmoothF r p).Linear ℂ :=
  (X.holSmooth_linear r).subMap _ _ _

lemma holSmoothF_qi (p) : (X.holSmoothF r p).QI :=
  ((X.space.scene r).hol_tail_qi p).comp ((X.holIso_bijective r).tail p).qi

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
