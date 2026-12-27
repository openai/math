module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSawAffine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RelFun.RelRepresentable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry
set_option autoImplicit false

/-! ## Closed conditions -/

variable {R : Type} [CommRing R]
variable {X : Sch R}
namespace Sch

/-- Closed subfunctor tested by ideals. -/
def ClosedCondition (P : X.PtPred) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), ∃ I : Ideal S, ∀ {T : Type} [CommRing T] (g : S →+* T),
    P (X.map g rfl x) ↔ I ≤ RingHom.ker g

namespace ClosedCondition

variable {P : X.PtPred} (h : ClosedCondition P)
include h

lemma map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} {x : X.pt f} (hx : P x) (i : S →+* T) (e : i.comp f = g) :
    P (X.map i e x) := by
  subst g
  obtain ⟨I,hI⟩ := h x
  apply (hI i).mpr
  exact ((hI (.id S)).mp (by rwa [map_id])).trans (by
    intro r hr
    change r = 0 at hr
    rw [hr]; exact Submodule.zero_mem _)

@[instance_reducible] def rel : X.RelFun where
  pt f := { x : X.pt f // P x }
  map i e x := ⟨_, h.map x.property i e⟩
  proj := Subtype.val
  naturality _ _ _ := rfl

lemma representable : h.rel.Representable := by
  intro S _ f x
  obtain ⟨I,hI⟩ := h x
  let q := Ideal.Quotient.mk I
  have uniq {T : Type} [CommRing T] (g : S →+* T) : Subsingleton ((spec q).pt g) :=
    ⟨fun y z => Subtype.ext ((RingHom.cancel_right Ideal.Quotient.mk_surjective).mp
      (y.property.trans z.property.symm))⟩
  refine SchemeModel.of_bijective (spec q) (fun g y => ⟨_,Ideal.Quotient.lift_comp_mk I g ?_⟩)
    (fun _ _ _ => Subsingleton.elim ..) ?_
  · exact fun _ ht => (hI g).mp (y.property ▸ y.val.property) ht
  · intro T _ g
    constructor
    · exact fun y z _ => Subtype.ext (Subtype.ext (y.property.trans z.property.symm))
    · intro z
      suffices hp : P (X.map g rfl x) from ⟨⟨⟨_,hp⟩,rfl⟩, Subsingleton.elim ..⟩
      apply (hI g).mpr
      intro r hr
      change g r = 0
      rw [← z.property,RingHom.comp_apply,show q r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,
        map_zero]

abbrev locus : Sch R := h.rel.total h.representable
def ι : h.locus ⟶ X := h.rel.morphism h.representable

open CategoryTheory.Limits in
lemma probe {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) :
    IsClosedImmersion (pullback.snd h.ι.scheme.left (X.probe x)) := by
  obtain ⟨I,hI⟩ := h x
  let q := Ideal.Quotient.mk I
  let y : h.locus.pt (q.comp f) :=
    ⟨_,(hI q).mpr fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr hr⟩
  have pb : PtPullback (h.locus.ofPt y) (specMap q rfl) h.ι (X.ofPt x) := by
    refine ⟨by rw [ofPt_comp,specMap_ofPt]; rfl,
      fun _ e => Subtype.ext ((RingHom.cancel_right Ideal.Quotient.mk_surjective).mp
        (congrArg Subtype.val e)),?_⟩
    rintro T _ g z ⟨i,rfl⟩ e
    change z.val = X.map i rfl x at e
    let j := Ideal.Quotient.lift I i (fun _ hr => (hI i).mp (e ▸ z.property) hr)
    have hj : j.comp q = i := Ideal.Quotient.lift_comp_mk ..
    refine ⟨⟨j,right_whisker _ hj⟩,Subtype.ext ?_,Subtype.ext hj⟩
    change X.map j _ (X.map q rfl x) = z.val
    rw [map_map,e]
    congr
  have sq : IsPullback (h.locus.probe y) (spMap q) h.ι.scheme.left (X.probe x) := by
    rw [← probe_ofPt, ← probe_ofPt x]
    exact (IsPullback.of_horiz_isIso ⟨(probe_ofPt _).trans
      (probe_map q rfl (specId f))⟩).paste_horiz pb.scheme
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion) sq.isoPullback.hom,
    sq.isoPullback_hom_snd]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance closed : IsClosedImmersion h.ι.scheme.left := by
  obtain ⟨I,c,hc⟩ := X.exists_atlas
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) hc.cover
  exact fun i => h.probe (c i).pt

lemma range_app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) :
    x ∈ Set.range (h.ι.app f) ↔ P x := by
  exact ⟨by rintro ⟨z,rfl⟩; exact z.property, fun e => ⟨⟨x,e⟩,rfl⟩⟩

end ClosedCondition
end Sch

/-! ## Constant family of points

A rational point, repackaged to have strict base changes.
Useful for restrictions of families to slices. -/

variable {Y Z : Sch R}

namespace Sch

structure Const (X : Sch R) where
  app {S : Type} [CommRing S] (f : R →+* S) : X.pt f
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (e : i.comp f = g) : X.map i e (app f) = app g

namespace Const
variable {S T : Type} [CommRing S] [CommRing T]

abbrev value (x : X.Const) := x.app (.id R)

@[ext] lemma ext {x y : X.Const} (e : x.value = y.value) : x = y := by
  have w {S : Type} [CommRing S] {f : R →+* S} : x.app f = y.app f :=
    (x.naturality (f:=.id R) f rfl).symm.trans
      ((congrArg _ e).trans (y.naturality f rfl))
  cases x; cases y; congr; funext; exact w

def bc (x : X.Const) (f : R →+* S) : (X.bc f).Const where
  app i := x.app (i.comp f)
  naturality i e := x.naturality i (right_whisker f e)

def ofPoint {f : R →+* S} (x : X.pt f) : (X.bc f).Const where
  app i := X.map i rfl x
  naturality := by
    rintro _ _ _ _ j _ i rfl
    exact X.map_map j rfl i rfl _

abbrev of (x : X.pt (.id R)) : X.Const := ofPoint x

@[simp] lemma ofPoint_value {f : R →+* S} (x : X.pt f) :
    (ofPoint x).value = x := X.map_id x

@[simp] lemma of_value (x : X.pt (.id R)) : (of x).value = x := ofPoint_value x

def equivPoint (X : Sch R) (f : R →+* S) : (X.bc f).Const ≃ X.pt f where
  toFun x := x.value
  invFun := ofPoint
  left_inv _ := ext (ofPoint_value _)
  right_inv := ofPoint_value

lemma ofPoint_bc {f : R →+* S} (x : X.pt f) (i : S →+* T) :
    (ofPoint x).bc i = ofPoint (X.map i rfl x) :=
  ext (ofPoint_value _).symm

lemma ofPoint_surjective (X : Sch R) (f : R →+* S) (x : (X.bc f).Const) :
    ∃ y : X.pt f, ofPoint y = x :=
  (equivPoint X f).symm.surjective x

def hom (x : X.Const) (Y : Sch R) : Y ⟶ X where
  app f _ := x.app f
  naturality i e _ := (x.naturality i e).symm

def left (x : X.Const) (Y : Sch R) : Y ⟶ X.prod Y :=
  prodLift (x.hom Y) (𝟙 Y)

def right (y : Y.Const) (X : Sch R) : X ⟶ X.prod Y :=
  prodLift (𝟙 X) (y.hom X)

lemma left_bc (x : X.Const) (f : R →+* S) :
    (x.left Y).bc f = (x.bc f).left (Y.bc f) := rfl

lemma right_bc (y : Y.Const) (f : R →+* S) :
    (y.right X).bc f = (y.bc f).right (X.bc f) := rfl

def map (x : X.Const) (u : X ⟶ Y) : Y.Const where
  app f := u.app f (x.app f)
  naturality i e := by rw [← u.naturality,x.naturality]

end Const
end Sch

variable {S T : Type} [CommRing S] [CommRing T] {f : R →+* S}
namespace Sch

/-- Restricting a Picard class on X × Y to the slice at a point of Y. -/
def sliceCls (X : Sch R) {Y : Sch R} (y : Y.pt f) : (X.prod Y).Pics →+ (X.bc f).Pics :=
  ((Const.ofPoint y).right (X.bc f)).pullCls.comp ((X.prod Y).bcCls f)

lemma sliceCls_const (p : (X.prod Y).Pics) (y : (Y.bc f).Const) :
    sliceCls X (Y := Y) y.value p = (y.right (X.bc f)).pullCls ((X.prod Y).bcCls f p) := by
  rw [sliceCls, show Const.ofPoint (X := Y) (f := f) y.value = y from
    (Const.equivPoint Y f).symm_apply_apply y]
  rfl

lemma bc_sliceCls (p : (X.prod Y).Pics) (y : Y.pt f) (i : S →+* T) :
    (X.bc f).bcCls i (sliceCls X y p) = sliceCls X (Y.map i rfl y) p := by
  simp only [sliceCls, AddMonoidHom.comp_apply, bcCls_pullCls, Const.right_bc,
    Const.ofPoint_bc]
  induction p using Pics.induction; rfl

lemma sliceCls_bc (p : (X.prod Y).Pics) {i : S →+* T} (y : (Y.bc f).pt i) :
    sliceCls (X.bc f) y ((X.prod Y).bcCls f p) =
      sliceCls X (Y := Y) (f := i.comp f) y p := by
  induction p using Pics.induction; rfl

lemma sliceCls_cross (p : (X.prod Y).Pics) (u : Z ⟶ Y) (z : Z.pt f) :
    sliceCls X z ((cross (𝟙 X) u).pullCls p) = sliceCls X (u.app f z) p := by
  have e : (Const.ofPoint z).map (u.bc f) = Const.ofPoint (u.app f z) := by
    apply Const.ext
    change u.app f (Const.ofPoint z).value = _
    rw [Const.ofPoint_value,Const.ofPoint_value]
  simp only [sliceCls, AddMonoidHom.comp_apply,← e]
  induction p using Pics.induction; rfl

end Sch

namespace LineBundle

variable {M : LineBundle (X.prod Y)} {o : X.Const}

abbrev sliceConst (M : LineBundle (X.prod Y)) (y : (Y.bc f).Const) :=
  (M.bc f).pull (y.right (X.bc f))

/-- Gluing sections along slices. -/
theorem trivial_of_slices (ho : (o.left Y).pullCls M.cl = 0)
    (hs : ∀ {S : Type} [CommRing S] {f : R →+* S} (y : Y.pt f), X.sliceCls y M.cl = 0)
    (hc : ∀ {S : Type} [CommRing S] {f : R →+* S}, (X.bc f).OnlyScalars) : M.cl = 0 := by
  have sc {S : Type} [CommRing S] {f : R →+* S} (c : (Y.bc f).Const) : (M.sliceConst c).cl = 0 :=
    (Sch.sliceCls_const M.cl c).symm.trans (hs _)
  obtain ⟨e⟩ := (cl_eq_zero (L := M.pull (o.left Y))).mp ho
  let b := e.frameSection
  have aux {S : Type} [CommRing S] {f : R →+* S} (c : (Y.bc f).Const) :
      ∃ t : (M.sliceConst c).Section, t.IsFrame ∧
        ∀ {T : Type} [CommRing T] (i : S →+* T),
          t.app ((o.bc f).app i) = b.app (f := i.comp f) (c.app i) := by
    let a : (M.sliceConst c).Total (.id S) :=
      ⟨(o.bc f).value,⟨_,e.frameSection_isFrame.app (f := f) c.value⟩⟩
    obtain ⟨t,ht,hv⟩ := a.normalized_section (sc c)
    refine ⟨t,ht,fun {T} _ i => ?_⟩
    exact (t.naturality (x:=a.point) (g:=i) i rfl ((o.bc f).naturality i rfl)).symm.trans
      ((congrArg _ hv).trans (b.naturality (f:=f) i rfl (c.naturality (f:=.id S) (g:=i) i rfl)))
  choose t ht he using @aux
  have tc {S : Type} [CommRing S] {f : R →+* S} (c : (Y.bc f).Const) {T : Type} [CommRing T] (i : S →+* T) :
      (t c).bc i = t (f:=i.comp f) (c.bc i) :=
    ext_section_point (hc (f:=i.comp f)) (sc (f:=i.comp f) (c.bc i))
      (o.bc (i.comp f)).value
      ((he c i).trans (he (f:=i.comp f) (c.bc i) (.id T)).symm)

  let v {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (y : Y.pt f) : M.fiber (x,y) :=
    Equiv.piCongrLeft (fun y => M.fiber (x,y)) (Sch.Const.equivPoint Y f)
      (fun c => (t c).app (f:=.id S) x) y
  have hv {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (c : (Y.bc f).Const) :
      v x c.value = (t c).app (f:=.id S) x :=
    Equiv.piCongrLeft_apply_apply (fun y => M.fiber (x,y)) (Sch.Const.equivPoint Y f) _ _

  let s : M.Section := {
    app z := v z.1 z.2
    naturality := by
      rintro S T _ _ f _ ⟨x,y⟩ ⟨x',y'⟩ i rfl e
      obtain ⟨c,rfl⟩ := (Sch.Const.equivPoint Y f).surjective y
      have ex : X.map i rfl x = x' := congrArg Prod.fst e
      have ey : y' = (c.bc i).value := (congrArg Prod.snd e).symm.trans
        (c.naturality (f:=.id S) (g:=i) i rfl)
      subst y'
      change M.map i _ _ (v x c.value) = v x' (c.bc i).value
      rw [hv x c,hv (f:=i.comp f) x' (c.bc i)]
      exact ((t c).naturality (f:=.id S) (g:=i) (x:=x) (y:=x') i rfl ex).trans
        (congrArg (fun u => u.app (f:=.id T) x') (tc c i)) }
  suffices s.IsFrame from this.trivialize.cl
  apply s.isFrame_iff.mpr
  rintro S _ f ⟨x,y⟩
  obtain ⟨c,rfl⟩ := (Sch.Const.equivPoint Y f).surjective y
  change (M.fiber (x,c.value)).IsFrame (v x c.value)
  rw [hv x c]
  exact (ht c).app (f:=.id S) x

end LineBundle

namespace Sch

variable {p : (X.prod Y).Pics} {o : X.Const}

lemma trivial_iff_slices (hc : ∀ {S : Type} [CommRing S] {f : R →+* S}, (X.bc f).OnlyScalars)
    (ho : (o.left Y).pullCls p = 0) :
    p = 0 ↔ ∀ {S : Type} [CommRing S] {f : R →+* S} (y : Y.pt f), X.sliceCls y p = 0 := by
  refine ⟨by rintro rfl; simp, ?_⟩
  induction p using Pics.induction
  exact fun h => LineBundle.trivial_of_slices ho h hc

lemma cross_trivial_iff (hc : ∀ {S : Type} [CommRing S] {f : R →+* S}, (X.bc f).OnlyScalars)
    (ho : (o.left Y).pullCls p = 0) (u : Z ⟶ Y) :
    (cross (𝟙 X) u).pullCls p = 0 ↔
      ∀ {S : Type} [CommRing S] {f : R →+* S} (z : Z.pt f), X.sliceCls (u.app f z) p = 0 := by
  have e : o.left Z ≫ cross (𝟙 X) u = u ≫ o.left Y := rfl
  rw [trivial_iff_slices hc (o:=o)]
  · simp_rw [sliceCls_cross]
  · rw [pullCls_pullCls,e,← pullCls_pullCls,ho,map_zero]

end Sch

variable {K : Type} [Field K]

namespace Sch.SeeSaw
variable {A B C : Sch K} (ha : A.SeeSaw) {o : A.Const} {p : (A.prod B).Pics}

include ha

lemma trivial_iff (ho : (o.left B).pullCls p = 0) :
    p = 0 ↔ ∀ {S : Type} [CommRing S] {f : K →+* S} (y : B.pt f),
      A.sliceCls y p = 0 :=
  trivial_iff_slices (ha.scalars.bc _) ho

theorem closed (ho : (o.left B).pullCls p = 0) :
    ClosedCondition (fun y => A.sliceCls y p = 0) := by
  induction p using Pics.induction with
  | _ M =>
  intro S _ f y
  obtain ⟨e⟩ := (LineBundle.cl_eq_zero (L := M.pull (o.left B))).mp ho
  let c := Const.ofPoint y
  let a : (M.sliceConst c).Total (.id S) :=
    ⟨(o.bc f).value, ⟨_,e.frameSection_isFrame.app (f:=f) c.value⟩⟩
  obtain ⟨I,h⟩ := LineBundle.trivial_iff_closed ha a
  refine ⟨I,fun i => ?_⟩
  change A.sliceCls _ M.cl = 0 ↔ _
  rw [← bc_sliceCls]
  exact h i

end Sch.SeeSaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
