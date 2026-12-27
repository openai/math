module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Exact sequences of group schemes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GS

variable {X Y Z W : GS R} {i : X ⟶ Y} {p : Y ⟶ Z}

/-- Short exactness with fpqc local surjectivity. -/
structure FpqcExact (i : X ⟶ Y) (p : Y ⟶ Z) : Prop where
  injective {S : Type} [CommRing S] (a : R →+* S) : Function.Injective (i.app a)
  exact {S : Type} [CommRing S] (a : R →+* S) : Function.Exact (i.app a) (p.app a)
  fpqcEpi : FpqcEpi p

lemma SmoothExact.fpqc (h : SmoothExact i p) : FpqcExact i p where
  injective := h.injective
  exact := h.exact
  fpqcEpi := by
    have := h.smooth
    have := h.surjective
    intro S _ a x
    exact Sch.fpqcEpi_smooth p.space x

namespace FpqcExact

variable (h : FpqcExact i p)
include h

lemma bc (a : R →+* S) : FpqcExact (i.bc a) (p.bc a) where
  injective f := h.injective (f.comp a)
  exact f := h.exact (f.comp a)
  fpqcEpi := by
    intro _ _ _ x
    exact Sch.FpqcEpi.bc (u := p.space) h.fpqcEpi a x

lemma comp : i ≫ p = 0 :=
  hom_ext fun f x => (h.exact f _).mpr ⟨x,rfl⟩

lemma mono : Mono i := (mono_iff_app _).mpr h.injective

lemma epi : Epi p := FpqcEpi.epi h.fpqcEpi

lemma surjective : Surjective p.scheme.left := Sch.FpqcEpi.surjective (u := p.space) h.fpqcEpi

lemma square : PtPullback i 0 p (0 : trivial R ⟶ Z) where
  w := congrArg (forgetSpace R).map h.comp
  ext he _ := h.injective _ he
  lift x _ e := by
    obtain ⟨y,rfl⟩ := (h.exact _ x).mp e
    exact ⟨y,rfl,rfl⟩

lemma lift (a : W ⟶ Y) (ha : a ≫ p = 0) : ∃ l, l ≫ i = a := by
  obtain ⟨l,e,-⟩ := h.square.isPullback.exists_lift a 0 (ha.trans (by simp))
  exact ⟨l,e⟩

lemma desc (a : Y ⟶ W) (ha : i ≫ a = 0) : ∃ d, p ≫ d = a := by
  apply FpqcEpi.desc h.fpqcEpi
  intro S _ f x y e
  obtain ⟨z,hz⟩ := (h.exact f (x-y)).mp (by rw [map_sub, e, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← hz]
  exact congr($(ha).app f z)

def kerIso (h : FpqcExact i p) : X ≅ ker p :=
  h.square.isPullback.isoIsPullback _ _ (kerSquare p).isPullback

@[reassoc (attr := simp)]
lemma kerIso_hom_ι : h.kerIso.hom ≫ kerι p = i :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

lemma torsor :
    PtPullback (prodFst X Y ≫ i + prodSnd X Y) (prodSnd X Y) p p where
  w := congrArg (forgetSpace R).map (show (_ + _) ≫ p = prodSnd X Y ≫ p from by
    simp [Preadditive.add_comp, h.comp])
  ext {S} _ {f z z'} e k := by
    change z.2 = z'.2 at k
    change i.app f z.1 + z.2 = i.app f z'.1 + z'.2 at e
    rw [k] at e
    exact Prod.ext (h.injective _ (add_right_cancel e)) k
  lift {S} _ {f} y y' e := by
    change Y.pt f at y y'
    obtain ⟨x,hx⟩ := (h.exact f (y-y')).mp (by rw [map_sub, show p.app f y = _ from e]; exact sub_self _)
    have E := eq_sub_iff_add_eq.mp hx
    exact ⟨(x,y'), E, rfl⟩

lemma ker_prop (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (hp : P p.scheme.left) : P X.scheme.hom :=
  (prop_to_trivial P (0 : X ⟶ trivial R)).mp (P.of_isPullback h.square.scheme hp)

lemma prop (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] (hp : P X.scheme.hom) :
    P p.scheme.left := by
  have sq : PtPullback (prodFst X Y) (prodSnd X Y)
      (0 : X ⟶ trivial R) 0 :=
    ⟨Sch.hom_ext (fun _ _ => rfl), fun h k => Prod.ext h k, fun x y _ => ⟨(x,y),rfl,rfl⟩⟩
  exact Sch.FpqcEpi.descend P h.fpqcEpi h.torsor.scheme
    (P.of_isPullback sq.scheme ((prop_to_trivial P _).mpr hp))

lemma smooth [X.IsSmooth] : SmoothExact i p where
  injective := h.injective
  exact := h.exact
  smooth := h.prop (@Smooth) inferInstance
  surjective := h.surjective

lemma extension (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] [P.IsStableUnderComposition]
    (hp : P X.scheme.hom) (hq : P Z.scheme.hom) : P Y.scheme.hom := by
  rw [← Over.w p.scheme]
  exact P.comp_mem _ _ (h.prop P hp) hq

lemma smooth_extension [X.IsSmooth] [Z.IsSmooth] : Y.IsSmooth :=
  ⟨Y.model,h.extension (@Smooth) inferInstance inferInstance⟩

lemma finite_extension [X.FiniteType] [Z.FiniteType] : Y.FiniteType :=
  ⟨Y.model,h.extension (@LocallyOfFiniteType) inferInstance inferInstance,
   h.extension (@QuasiCompact) inferInstance inferInstance⟩

lemma separated_extension [X.Separated] [Z.Separated] : Y.Separated :=
  ⟨Y.model,h.extension (@IsSeparated) inferInstance inferInstance⟩

lemma connected_extension [X.IsSmooth] [X.GeomConnected] [Z.IsSmooth] [Z.GeomConnected] :
    Y.GeomConnected := by
  have : IsZariskiLocalAtTarget (@GeometricallyConnected : MorphismProperty Scheme.{0}) := by
    rw [GeometricallyConnected.eq_geometrically]; infer_instance
  have := h.prop (@GeometricallyConnected) inferInstance
  have := h.smooth.smooth
  exact ⟨Y.model, (Over.w p.scheme) ▸ GeometricallyConnected.comp p.scheme.left Z.scheme.hom⟩

omit h in
lemma of_square (sq : PtPullback i 0 p (0 : trivial R ⟶ Z)) (e : FpqcEpi p) :
    FpqcExact i p where
  fpqcEpi := e
  injective _ _ _ he := sq.ext he rfl
  exact f y :=
    ⟨fun k => by obtain ⟨x,r,-⟩ := sq.lift y .unit k; exact ⟨x,r⟩,
     fun ⟨x,r⟩ => by rw [← r]; exact congr($(sq.w).app f x)⟩

omit h in
lemma ker {p : Y ⟶ Z} (e : FpqcEpi p) : FpqcExact (kerι p) p :=
  of_square (kerSquare _) e

lemma pullback (a : W ⟶ Z) :
    FpqcExact (fiberLift i 0 (show i ≫ p = 0 ≫ a from by simp [h.comp]))
      (fiberSnd p a) where
  fpqcEpi := Sch.FpqcEpi.pullback h.fpqcEpi (fiberSquare _ _)
  injective _ _ _ e := h.injective _ congr($(e).val.1)
  exact f y := by
    constructor
    · intro k
      change y.val.2 = 0 at k
      have : p.app f y.val.1 = a.app f y.val.2 := y.property
      rw [k,map_zero] at this
      obtain ⟨x,hx⟩ := (h.exact _ _).mp this
      exact ⟨x,Subtype.ext (Prod.ext hx k.symm)⟩
    · rintro ⟨_,rfl⟩; rfl

end FpqcExact

variable {X' Y' Z' : GS R} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}

lemma FpqcEpi.prod (h : FpqcEpi p) (h' : FpqcEpi p') : FpqcEpi (prodMap p p') := by
  intro S _ f z
  obtain ⟨T,_,a,ha,y,e⟩ := h z.1
  obtain ⟨U,_,b,hb,y',e'⟩ := h' (Z'.map (g := a.comp f) a rfl z.2)
  change p.app _ y = Z.map _ _ _ at e
  change p'.app _ y' = Z'.map _ _ _ at e'
  rw [map_map] at e'
  refine ⟨_,_,_,ff_comp ha hb,(Y.map b rfl y,y'),Prod.ext ?_ e'⟩
  change p.app (b.comp (a.comp f)) (Y.map b rfl y) = Z.map (b.comp a) _ _
  rw [p.naturality, e, map_map]
  rfl

lemma FpqcExact.prod (h : FpqcExact i p) (h' : FpqcExact i' p') :
    FpqcExact (prodMap i i') (prodMap p p') where
  fpqcEpi := FpqcEpi.prod h.fpqcEpi h'.fpqcEpi
  injective _ _ _ e := Prod.ext (h.injective _ congr($(e).1)) (h'.injective _ congr($(e).2))
  exact f y := by
    constructor
    · intro k
      obtain ⟨x,e⟩ := (h.exact f y.1).mp congr($(k).1)
      obtain ⟨x',e'⟩ := (h'.exact f y.2).mp congr($(k).2)
      exact ⟨(x,x'),Prod.ext e e'⟩
    · rintro ⟨x,rfl⟩
      exact Prod.ext congr($(h.comp).app f x.1) congr($(h'.comp).app f x.2)

lemma fpqcEpi_iso (u : X ⟶ Y) [IsIso u] : FpqcEpi u :=
  Sch.FpqcEpi.of_surjective (fun f => ((isIso_iff_app u).mp inferInstance f).surjective)

lemma FpqcEpi.compose {u : X ⟶ Y} {v : Y ⟶ Z} (h : FpqcEpi u) (k : FpqcEpi v) :
    FpqcEpi (u ≫ v) :=
  Sch.FpqcEpi.comp h k

lemma FpqcExact.of_iso (h : FpqcExact i p) (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z')
    (e : i ≫ y.hom = x.hom ≫ i') (k : p ≫ z.hom = y.hom ≫ p') :
    FpqcExact i' p' := by
  refine .of_square (ptPullback_of
    (h.square.isPullback.of_iso x y (.refl _) z e (by simp) k (by simp))) ?_
  have : p' = y.inv ≫ p ≫ z.hom := by rw [k, y.inv_hom_id_assoc]
  rw [this]
  intro _ _ _ t
  exact FpqcEpi.compose (u := y.inv) (v := p ≫ z.hom) (fpqcEpi_iso y.inv)
    (FpqcEpi.compose (u := p) (v := z.hom) h.fpqcEpi (fpqcEpi_iso z.hom)) t

namespace SmoothExact

lemma isSmooth (h : SmoothExact i p) : X.IsSmooth :=
  ⟨X.model, h.fpqc.ker_prop (@Smooth) h.smooth⟩

lemma epi (h : SmoothExact i p) : Epi p := h.fpqc.epi

lemma mono (h : SmoothExact i p) : Mono i := h.fpqc.mono

lemma surjective_app (h : SmoothExact i p) {K : Type} [Field K] [IsAlgClosed K]
    (f : R →+* K) : Function.Surjective (p.app f) := by
  have := h.smooth
  have := h.surjective
  exact Sch.surjective_app_ac p.space f

lemma of_iso (h : SmoothExact i p) (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z')
    (e : i ≫ y.hom = x.hom ≫ i') (k : p ≫ z.hom = y.hom ≫ p') :
    SmoothExact i' p' := by
  have := h.isSmooth
  have := IsSmooth.of_iso x.symm
  exact (h.fpqc.of_iso x y z e k).smooth

lemma iso_middle (h : SmoothExact i p) (y : Y ≅ Y') :
    SmoothExact (i ≫ y.hom) (y.inv ≫ p) :=
  h.of_iso (.refl _) y (.refl _) (by simp) (by simp)

lemma pullback (h : SmoothExact i p) (a : W ⟶ Z) :
    SmoothExact (fiberLift i 0 (show i ≫ p = 0 ≫ a from by simp [h.comp]))
      (fiberSnd p a) := by
  have := h.isSmooth
  exact (h.fpqc.pullback a).smooth

lemma prod (h : SmoothExact i p) (h' : SmoothExact i' p') :
    SmoothExact (prodMap i i') (prodMap p p') := by
  have := h.isSmooth
  have := h'.isSmooth
  exact (h.fpqc.prod h'.fpqc).smooth

end SmoothExact

variable {K : Type} [Field K] {T G H : GS K} {A : AV K}

lemma SmoothExact.isSemiAV [T.IsTorus] {i : T ⟶ G} {p : G ⟶ A.toGS}
    (h : SmoothExact i p) : G.IsSemiAV where
  smooth := h.fpqc.smooth_extension
  finiteType := h.fpqc.finite_extension
  geomConnected := h.fpqc.connected_extension
  exists_extension := ⟨T,A,i,p,inferInstance,h⟩

lemma SmoothExact.isSplitSemiAV [T.IsSplitTorus] {i : T ⟶ G} {p : G ⟶ A.toGS}
    (h : SmoothExact i p) : G.IsSplitSemiAV where
  toIsSemiAV := h.isSemiAV
  exists_split_extension := ⟨T,A,i,p,inferInstance,h⟩

lemma IsSemiAV.of_iso (e : G ≅ H) [h : H.IsSemiAV] : G.IsSemiAV := by
  obtain ⟨_,_,_,_,_,k⟩ := h.exists_extension
  exact (k.iso_middle e.symm).isSemiAV

instance [h : G.IsSemiAV] [k : H.IsSemiAV] : (G.prod H).IsSemiAV := by
  obtain ⟨_,A,_,_,_,a⟩ := h.exists_extension
  obtain ⟨_,B,_,_,_,b⟩ := k.exists_extension
  exact SmoothExact.isSemiAV (A := A.prod B) (a.prod b)

instance {ι : Type} [Finite ι] (F : ι → GS K) [h : ∀ i, (F i).IsSemiAV] :
    (pi F).IsSemiAV :=
  pi_property IsSemiAV (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) F h

lemma IsSplitSemiAV.of_iso (e : G ≅ H) [h : H.IsSplitSemiAV] : G.IsSplitSemiAV := by
  obtain ⟨_,_,_,_,_,k⟩ := h.exists_split_extension
  exact (k.iso_middle e.symm).isSplitSemiAV

instance [h : G.IsSplitSemiAV] [k : H.IsSplitSemiAV] : (G.prod H).IsSplitSemiAV := by
  obtain ⟨_,A,_,_,_,a⟩ := h.exists_split_extension
  obtain ⟨_,B,_,_,_,b⟩ := k.exists_split_extension
  exact SmoothExact.isSplitSemiAV (A := A.prod B) (a.prod b)

instance {ι : Type} [Finite ι] (F : ι → GS K) [h : ∀ i, (F i).IsSplitSemiAV] :
    (pi F).IsSplitSemiAV :=
  pi_property IsSplitSemiAV (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) F h

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
