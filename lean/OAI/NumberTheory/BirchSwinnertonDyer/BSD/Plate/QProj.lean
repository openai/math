module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Quasi-projectivity over affine base via immersion into projective space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} [Finite I] [Finite J]
variable {X Y Z : Sch R}

/-- Immersible in finite projective space. We do not impose quasi-compactness
here (but in `QP` we do). -/
def QProj (X : Sch R) : Prop :=
  ∃ (I : Type) (_ : Finite I) (i : X ⟶ PS R I), IsImmersion i.scheme.left

namespace GeoOps

open Sch

lemma prop_bc_obj (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P X.scheme.hom) (a : R →+* S) :
    P (X.bc a).scheme.hom :=
  P.of_isPullback (X.isPullback_bc a) h

lemma prop_prod (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (h : P X.scheme.hom) (k : P Y.scheme.hom) :
    P (X.prod Y).scheme.hom := by
  rw [← Over.w (prodFst X Y).scheme]
  exact P.comp_mem _ _ (prodFst_prop P k) h

variable {W : Sch R}

/- Same as `Sch.cross` in SchematicImage; duplicated to limit imports. -/

@[instance_reducible]
def prodHom (u : W ⟶ Y) (v : X ⟶ Z) : W.prod X ⟶ Y.prod Z :=
  prodLift (prodFst W X ≫ u) (prodSnd W X ≫ v)

lemma prodHom_left (u : W ⟶ Y) (X : Sch R) :
    PtPullback (prodFst W X) (prodHom u (𝟙 X)) u (prodFst Y X) where
  w := rfl
  ext h k := Prod.ext h (by have := congrArg Prod.snd k; exact this)
  lift w y h := ⟨(w,y.2), rfl, Prod.ext h rfl⟩

lemma prodHom_right (W : Sch R) (v : X ⟶ Z) :
    PtPullback (prodSnd W X) (prodHom (𝟙 W) v) v (prodSnd W Z) where
  w := rfl
  ext h k := Prod.ext (by have := congrArg Prod.fst k; exact this) h
  lift x z h := ⟨(z.1,x), rfl, Prod.ext rfl h⟩


lemma prodHom_prop (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (u : W ⟶ Y) (v : X ⟶ Z)
    (hu : P u.scheme.left) (hv : P v.scheme.left) :
    P (prodHom u v).scheme.left := by
  rw [show prodHom u v = prodHom u (𝟙 X) ≫ prodHom (𝟙 Y) v from rfl, scheme_comp, Over.comp_left]
  exact P.comp_mem _ _ (P.of_isPullback (prodHom_left _ _).scheme hu)
    (P.of_isPullback (prodHom_right _ _).scheme hv)

variable {ι κ : Type} [Finite ι] [Finite κ]
/-- Product over an empty type. -/
def piEmpty [IsEmpty ι] (J : ι → Sch R) : pi J ≅ trivial R :=
  isoOfBijective (toTrivial _) (fun f => by
    change Function.Bijective (fun (_ : ∀ i, (J i).pt f) => PUnit.unit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨fun i => isEmptyElim i,rfl⟩⟩)

/-- Reindex a finite product. -/
@[instance_reducible]
def piReindex (J : κ → Sch R) (e : ι ≃ κ) : pi J ≅ pi (fun i => J (e i)) :=
  isoOfBijective (piLift fun i => piπ J (e i))
    (fun f => (Equiv.piCongrLeft (fun i => (J i).pt f) e).symm.bijective)

/-- Split off a factor. -/
@[instance_reducible]
def piOption (J : Option ι → Sch R) :
    pi J ≅ (J none).prod (pi (fun i => J (some i))) :=
  isoOfBijective (prodLift (piπ J none) (piLift fun i => piπ J (some i)))
    (fun f => (Equiv.piOptionEquivProd (β := fun i => (J i).pt f)).bijective)

/-- A property invariant under isomorphism, stable under binary products, and holding on the
trivial object is stable under finite products. -/
lemma pi_property (P : Sch R → Prop)
    (iso : ∀ {G H} (_ : G ≅ H), P H → P G)
    (unit : P (trivial R))
    (mul : ∀ {G H}, P G → P H → P (Sch.prod G H)) :
    ∀ (J : ι → Sch R), (∀ i, P (J i)) → P (pi J) := by
  let Q (ι : Type) := ∀ [Finite ι] (J : ι → Sch R), (∀ i, P (J i)) → P (pi J)
  apply Finite.induction_empty_option (P := Q) _ _ _ ι
  · intro α β e ih _ J h
    have := Finite.of_equiv _ e.symm
    exact iso (piReindex J e) (ih _ (fun i => h _))
  · intro _ J _; exact iso (piEmpty J) unit
  · intro α _ ih _ J h
    exact iso (piOption J) (mul (h _) (ih _ (fun i => h _)))

lemma prop_pi (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    {Z : I → Sch R} (h : ∀ i, P (Z i).scheme.hom) : P (pi Z).scheme.hom :=
  pi_property (fun X => P X.scheme.hom) (fun e h => by
    have := (isIso_scheme_iff e.hom).mpr inferInstance
    rwa [← Over.w e.hom.scheme, P.cancel_left_of_respectsIso])
    (by have := trivial_isIso (R:=R); exact P.of_isIso _) (prop_prod P) _ h

end GeoOps

namespace QProj

lemma of_immersion (h : QProj Y) (i : X ⟶ Y) [IsImmersion i.scheme.left] :
    QProj X := by
  obtain ⟨I,_,j,_⟩ := h
  exact ⟨I,‹_›, i ≫ j, by rw [Sch.scheme_comp, Over.comp_left]; infer_instance⟩

lemma of_iso (h : QProj Y) (e : X ≅ Y) : QProj X := by
  have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
  exact h.of_immersion e.hom

lemma bc (h : QProj X) (a : R →+* S) : QProj (X.bc a) := by
  obtain ⟨I,_,j,h⟩ := h
  exact ⟨I,‹_›,j.bc a, Sch.prop_bc @IsImmersion j h a⟩

lemma separated (h : QProj X) : IsSeparated X.scheme.hom := by
  obtain ⟨I,_,j,_⟩ := h
  rw [← Over.w j.scheme]
  infer_instance

lemma lft (h : QProj X) : LocallyOfFiniteType X.scheme.hom := by
  obtain ⟨I,_,j,_⟩ := h
  rw [← Over.w j.scheme]
  infer_instance

lemma exists_closed (h : QProj X) (hp : IsProper X.scheme.hom) :
    ∃ (I : Type) (_ : Finite I) (i : X ⟶ PS R I), IsClosedImmersion i.scheme.left := by
  obtain ⟨I,_,j,_⟩ := h
  rw [← Over.w j.scheme] at hp
  have := IsProper.of_comp j.scheme.left (PS R I).scheme.hom
  exact ⟨I,‹_›,j, .of_isPreimmersion _ j.scheme.left.isClosedMap.isClosed_range⟩

lemma exists_veryAmple (h : QProj X) (hp : IsProper X.scheme.hom) :
    ∃ L : LineBundle X, L.IsVeryAmpleClosed := by
  obtain ⟨I,_,i,h⟩ := h.exists_closed hp
  exact ⟨_, (PS.isVeryAmpleClosed R I).pull i h⟩

lemma of_veryAmple {L : LineBundle X} (h : L.IsVeryAmpleClosed) : QProj X := by
  have := h.isProper
  obtain ⟨_,s,hs⟩ := h.exists_separates
  have := hs.closed
  exact ⟨_, inferInstance, LineBundle.Generated.toPS hs.generated, inferInstance⟩

lemma ps (R : Type) [CommRing R] (I : Type) [Finite I] : QProj (PS R I) :=
  of_veryAmple (PS.isVeryAmpleClosed R I)

lemma prod (h : QProj X) (k : QProj Y) : QProj (X.prod Y) := by
  obtain ⟨I,_,i,h⟩ := h
  obtain ⟨J,_,j,k⟩ := k
  have : IsImmersion _ := GeoOps.prodHom_prop @IsImmersion i j h k
  exact (of_veryAmple ((PS.isVeryAmpleClosed R I).prod
    (PS.isVeryAmpleClosed R J))).of_immersion (GeoOps.prodHom i j)

lemma pb (h : QProj X) (k : QProj Y)
    {W : Sch R} {p : W ⟶ X} {q : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (H : Sch.PtPullback p q u v) : QProj W := by
  have := H.isImmersion_prodLift
  exact (h.prod k).of_immersion (Sch.prodLift p q)

end QProj

namespace GeoOps

open Sch
variable (K : Type)

/-- Identify affine space with the standard chart in projective space
using an extra coordinate. Strict under base change. -/
def psChartIso (R : Type) [CommRing R] (K : Type) :
    affineSpace R K ≅ PS.chart R (none : Option K) where
  hom := {
    app _ x := PS.ChartPt.of (fun j => j.elim 1 x) rfl
    naturality i h x := PS.ChartPt.ext <| by
      rintro (_|j) hj
      · contradiction
      · change (PS.ChartPt.of _ _).z _ = (PS.ChartPt.map (PS.ChartPt.of _ _) i).z _
        rw [PS.ChartPt.z_map, PS.ChartPt.z_of, PS.ChartPt.z_of]
        rfl
  }
  inv := {
    app _ x j := PS.ChartPt.z x (some j)
    naturality i h x := funext fun j => PS.ChartPt.z_map x i (some j)
  }
  hom_inv_id := by
    ext S _ f x : 1
    exact funext fun j => congrFun (PS.ChartPt.z_of _ (by rfl)) (some j)
  inv_hom_id := by
    ext S _ f x : 1
    apply PS.ChartPt.ext
    rintro (_|j) hj
    · contradiction
    · exact congrFun (PS.ChartPt.z_of _ (by rfl)) (some j)

def affineIncl (R : Type) [CommRing R] (K : Type) :
    affineSpace R K ⟶ PS R (Option K) :=
  (psChartIso R K).hom ≫ PS.incl R none

instance : IsOpenImmersion (affineIncl R K).scheme.left := by
  rw [affineIncl, scheme_comp, Over.comp_left]
  have := (isIso_scheme_iff (psChartIso R K).hom).mpr inferInstance
  infer_instance

lemma affineIncl_coords (a : R →+* S) (x : (affineSpace R K).pt a) :
    PS.Point.Coords ((affineIncl R K).app a x) (fun j => j.elim 1 x) := by
  nth_rw 1 [show (fun j : Option K => j.elim 1 x) =
    PS.ChartPt.z ((psChartIso R K).hom.app a x) from
    (PS.ChartPt.z_of _ (by rfl)).symm]
  exact PS.ChartPt.coords _

lemma range_affineIncl (a : R →+* S) (y : (PS R (Option K)).pt a) :
    y ∈ Set.range ((affineIncl R K).app a) ↔ PS.Point.InChart y none := by
  rw [← PS.range_incl]
  exact (Set.ext_iff.mp <| ((isIso_iff_app _).mp
    (inferInstance : IsIso (psChartIso R K).hom) a).surjective.range_comp ((PS.incl R none).app a)) y

lemma affineSpace_isAffine (R : Type) [CommRing R] (K : Type) :
    IsAffine (affineSpace R K).scheme.left :=
  .of_isIso (inv ((affineSpace R K).probe (AffineSpace.generic R K)))

lemma spec_isAffine (a : R →+* S) : IsAffine (spec a).scheme.left :=
  .of_isIso (inv ((spec a).probe (specId a)))

lemma exists_top_chart (X : Sch R) [IsAffine X.scheme.left] :
    ∃ c : X.AffChart, IsIso c.hom := by
  obtain ⟨c,hc⟩ := exists_affChart_opens (X := X) ⊤ (isAffineOpen_top _)
  refine ⟨c, (isIso_iff_app _).mpr (fun f => ⟨c.hom.app_injective_of_mono f,
    fun x => (c.contains_iff_range x).mp ?_⟩)⟩
  rw [AffChart.contains, hc]
  exact Set.subset_univ _

lemma generates_closed {a : R →+* S} {x : K → S} (h : Generates a x) :
    IsClosedImmersion ((affineSpace R K).ofPt (a := a) x).scheme.left := by
  apply (prop_probe_iff @IsClosedImmersion _).mp
  rw [AffineSpace.probe_eq]
  have : IsClosedImmersion (spMap (MvPolynomial.eval₂Hom a x)) :=
    IsClosedImmersion.spec_of_surjective _ h
  infer_instance

lemma exists_affine_closed (X : Sch R) [IsAffine X.scheme.left]
    [LocallyOfFiniteType X.scheme.hom] :
    ∃ (n : ℕ) (i : X ⟶ affineSpace R (Fin n)), IsClosedImmersion i.scheme.left := by
  obtain ⟨c,_⟩ := exists_top_chart X
  obtain ⟨n,x,h⟩ := exists_generates c.finiteType
  refine ⟨n, inv c.hom ≫ (affineSpace R (Fin n)).ofPt x, ?_⟩
  rw [scheme_comp, Over.comp_left]
  have := (isIso_scheme_iff (inv c.hom)).mpr inferInstance
  have := generates_closed _ h
  infer_instance

end GeoOps

namespace QProj

lemma affine (R : Type) [CommRing R] (I : Type) [Finite I] :
    QProj (Sch.affineSpace R I) :=
  (ps _ _).of_immersion (GeoOps.affineIncl R I)

lemma of_affine (X : Sch R) [IsAffine X.scheme.left] [LocallyOfFiniteType X.scheme.hom] :
    QProj X := by
  obtain ⟨_,i,_⟩ := GeoOps.exists_affine_closed X
  exact (affine _ _).of_immersion i

lemma trivial (R : Type) [CommRing R] : QProj (Sch.trivial R) := by
  have := Sch.trivial_isIso (R := R)
  have := IsAffine.of_isIso (Sch.trivial R).scheme.hom
  exact of_affine _

lemma pi {Z : I → Sch R} (h : ∀ i, QProj (Z i)) : QProj (Sch.pi Z) :=
  GeoOps.pi_property _ (fun e k => k.of_iso e) (trivial _) prod _ h

end QProj
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
