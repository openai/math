module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback

/-!
# Affine and punctured line as QP
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate
open Polynomial

namespace BSD.Weight.Spread.Line

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

theorem smooth : (C : A →+* A[X]).Smooth :=
  RingHom.smooth_algebraMap.mpr (by exact {})

abbrev base (A : Type) [CommRing A] := QP.spec C (smooth (A := A))

variable {a : A →+* R}

def atCoord (a : A →+* R) (x : R) : (base A).space.pt a :=
  ⟨eval₂RingHom a x, RingHom.ext fun _ => eval₂_C _ _⟩

lemma atCoord_coord (x : (base A).space.pt a) : atCoord a (x.1 X) = x := by
  rcases x with ⟨j,rfl⟩
  apply Subtype.ext
  ext
  · exact eval₂_C _ _
  · exact eval₂_X _ _

lemma coord_injective : Function.Injective (fun x : (base A).space.pt a => x.1 X) :=
  Function.LeftInverse.injective (g := atCoord a) atCoord_coord

lemma coord_atCoord (a : A →+* R) (x : R) : (atCoord a x).1 X = x := eval₂_X _ _

@[instance_reducible]
def iso (A : Type) [CommRing A] : base A ≅ QP.affine A Unit :=
  QP.isoMk (Sch.isoOfBijective ⟨fun _ x _ => x.1 X, fun _ _ _ => rfl⟩ (fun _ =>
    ⟨fun _ _ h => coord_injective (congrFun h ()),
      fun z => ⟨atCoord _ (z ()),funext fun _ => coord_atCoord _ _⟩⟩))

theorem dim (A : Type) [CommRing A] : (base A).Dim 1 := by
  simpa using (QP.affine_dim A Unit).of_etale (iso A).hom

variable (P : A[X])

abbrev ring := Localization.Away P
abbrev openMap := algebraMap A[X] (ring P)
abbrev baseMap := (openMap P).comp C

theorem smoothBase : (baseMap P).Smooth :=
  smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)

abbrev ray := QP.spec (baseMap P) (smoothBase P)

@[instance_reducible]
def notch : ray P ⟶ base A := ⟨Sch.specMap _ rfl⟩

instance : IsOpenImmersion (notch P).hom.scheme.left :=
  (Sch.prop_specMap @IsOpenImmersion _).mpr (IsOpenImmersion.of_isLocalization P)

theorem dim_ray : (ray P).Dim 1 := (dim A).of_etale (notch P)

theorem range_notch (x : (base A).space.pt a) :
    x ∈ Set.range ((notch P).hom.app a) ↔ IsUnit (x.1 P) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (IsLocalization.Away.algebraMap_isUnit P).map y.1
  · intro h
    let j : ring P →+* R := IsLocalization.Away.lift P h
    have hj : j.comp (openMap P) = x.1 := RingHom.ext (IsLocalization.Away.lift_eq P h)
    exact ⟨⟨j, by rw [baseMap, ← RingHom.comp_assoc, hj, x.2]⟩,Subtype.ext hj⟩

theorem atCoord_eval (a : A →+* R) (x : R) :
    (atCoord a x).1 P = (P.map a).eval x := (eval_map ..).symm

abbrev bar (A : Type) [CommRing A] := QP.ps A (Option Unit)

theorem proj_bar (A : Type) [CommRing A] : (bar A).Proj := QP.ps_proj A _

def embed : ray P ⟶ bar A :=
  notch P ≫ (iso A).hom ≫ QP.affineIncl A Unit

instance : IsOpenImmersion (embed P).hom.scheme.left := by
  simp only [embed, QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

abbrev total (Y : QP A[X]) := Y.restrict C smooth
abbrev rayTotal (Z : QP (ring P)) := Z.restrict (baseMap P) (smoothBase P)

theorem dim_total {Y : QP A[X]} {n : ℕ} (h : Y.Dim n) : (total Y).Dim (n+1) :=
  h.along (dim A) (QP.paramSpec _ _)

theorem dim_rayTotal {Z : QP (ring P)} {n : ℕ} (h : Z.Dim n) :
    (rayTotal P Z).Dim (n+1) :=
  h.along (dim_ray P) (QP.paramSpec _ _)

abbrev proj (Y : QP A[X]) : total Y ⟶ base A := Y.projRestrict C smooth
abbrev rayProj (Z : QP (ring P)) : rayTotal P Z ⟶ ray P := Z.projRestrict _ _

variable (Y : QP A[X])

abbrev rayFamily := Y.bc (openMap P)

def rayIncl : rayTotal P (rayFamily P Y) ⟶ total Y :=
  Y.pullAlong (QP.paramSpec C smooth) (notch P)

theorem ray_pb :
    QP.PB (rayIncl P Y) (rayProj P (rayFamily P Y)) (proj Y) (notch P) :=
  Y.pb_pullAlong (QP.paramSpec C smooth) (notch P)

end BSD.Weight.Spread.Line

end OAI.NumberTheory.BirchSwinnertonDyer
