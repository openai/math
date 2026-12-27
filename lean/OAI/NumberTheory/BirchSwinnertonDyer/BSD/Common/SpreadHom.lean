module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Spreading out morphisms in a directed system of rings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable (X : Sch R) {a : R →+* S} {b : R →+* T} {c : R →+* U}

set_option backward.isDefEq.respectTransparency false
lemma bcProj_comp (a : R →+* S) (i : S →+* T) :
    (X.bc a).bcProj i ≫ X.bcProj a = X.bcProj (i.comp a) := by
  apply test_ext_left
  intro _ _ b x
  rw [← Category.assoc, bcProj_app, bcProj_app]
  exact (bcProj_app X (i.comp a) b x).symm

lemma bcProj_id : X.bcProj (.id R) = 𝟙 X.scheme.left := by
  apply test_ext_left
  intros
  rw [bcProj_app]
  symm
  exact Category.comp_id _

/-- Projection along a commuting triangle. -/
def bcProjMap (i : S →+* T) (h : i.comp a = b) :
    (X.bc b).scheme.left ⟶ (X.bc a).scheme.left :=
  h ▸ ((X.bc a).bcProj i :
    (X.bc (i.comp a)).scheme.left ⟶ _)

lemma bcProjMap_rfl (i : S →+* T) :
    X.bcProjMap (a := a) i rfl = (X.bc a).bcProj i := rfl

lemma bcProjMap_congr {i j : S →+* T} {h : i.comp a = b} {h' : j.comp a = b}
    (e : i = j) : X.bcProjMap i h = X.bcProjMap j h' := by subst j; rfl

lemma bcProjMap_id :
    X.bcProjMap (a := a) (b := a) (.id S) rfl = 𝟙 _ :=
  (X.bc a).bcProj_id

@[reassoc]
lemma bcProjMap_comp (i : S →+* T) (hi : i.comp a = b)
    (j : T →+* U) (hj : j.comp b = c) :
    X.bcProjMap j hj ≫ X.bcProjMap i hi =
      X.bcProjMap (j.comp i) (ringHom_triangle hi hj) := by
  subst b c
  exact (X.bc a).bcProj_comp _ _

@[reassoc]
lemma bcProjMap_proj (i : S →+* T) (h : i.comp a = b) :
    X.bcProjMap i h ≫ X.bcProj a = X.bcProj b := by
  subst b
  exact X.bcProj_comp a i

lemma isPullback_bcProjMap (i : S →+* T) (h : i.comp a = b) :
    IsPullback (X.bcProjMap i h) (X.bc b).scheme.hom (X.bc a).scheme.hom (spMap i) := by
  subst b
  exact (X.bc a).isPullback_bc i

@[reassoc]
lemma bcProjMap_hom (i : S →+* T) (h : i.comp a = b) :
    X.bcProjMap i h ≫ (X.bc a).scheme.hom =
      (X.bc b).scheme.hom ≫ spMap i :=
  (X.isPullback_bcProjMap i h).w

variable {X} {Y : Sch R}

@[reassoc]
lemma bcProjMap_naturality (u : X.bc a ⟶ Y.bc a) (i : S →+* T) (h : i.comp a = b) :
    (u.bcMap i h).scheme.left ≫ Y.bcProjMap i h =
      X.bcProjMap i h ≫ u.scheme.left := by
  subst b
  exact bcProj_naturality u i

/-- Forget the base change on target. -/
def NatHom.unbase (u : X.bc a ⟶ Y.bc a) :
    (X.bc a).scheme.left ⟶ Y.scheme.left :=
  u.scheme.left ≫ Y.bcProj a

open NatHom

lemma NatHom.unbase_hom (u : X.bc a ⟶ Y.bc a) :
    u.unbase ≫ Y.scheme.hom = X.bcProj a ≫ X.scheme.hom := by
  rw [unbase, Category.assoc, (Y.isPullback_bc _).w, Over.w_assoc,
    (X.isPullback_bc _).w]

lemma unbase_ext {u v : X.bc a ⟶ Y.bc a} (h : u.unbase = v.unbase) : u = v := by
  apply (toOver _).map_injective
  change u.scheme = v.scheme
  ext1
  exact (Y.isPullback_bc _).hom_ext h (by simp)

lemma exists_unbase (g : (X.bc a).scheme.left ⟶ Y.scheme.left)
    (h : g ≫ Y.scheme.hom = X.bcProj a ≫ X.scheme.hom) :
    ∃ u : X.bc a ⟶ Y.bc a, u.unbase = g := by
  rw [(X.isPullback_bc a).w] at h
  obtain ⟨l,hl₁,hl₂⟩ := (Y.isPullback_bc a).exists_lift _ _ h
  obtain ⟨u,hu⟩ := (toOver S).map_surjective (X := X.bc a) (Y := Y.bc a) (Over.homMk l hl₂)
  refine ⟨u, ?_⟩
  change u.scheme = _ at hu
  rw [unbase, hu]
  exact hl₁

lemma NatHom.bcMap_unbase (u : X.bc a ⟶ Y.bc a) (i : S →+* T) (h : i.comp a = b) :
    (u.bcMap i h).unbase = X.bcProjMap i h ≫ u.unbase := by
  rw [unbase, unbase, ← bcProjMap_naturality_assoc, bcProjMap_proj]

end Sch

/--
An elementary presentation of a directed colimit of rings.
Use with `[IsDirectedOrder I] [Nonempty I]`.
-/
structure RingNet (I : Type) [Preorder I] (S : Type) [CommRing S] where
  obj : I → Type
  [ring : ∀ i, CommRing (obj i)]
  map : ∀ {i j}, i ≤ j → (obj i →+* obj j)
  ι : ∀ i, obj i →+* S
  map_refl : ∀ i, map (le_refl i) = .id _
  map_trans : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), (map h').comp (map h) = map (h.trans h')
  ι_map : ∀ {i j} (h : i ≤ j), (ι j).comp (map h) = ι i
  surj : ∀ x : S, ∃ i y, ι i y = x
  inj : ∀ {i x y}, ι i x = ι i y → ∃ j, ∃ h : i ≤ j, map h x = map h y

attribute [instance] RingNet.ring

namespace RingNet

open Opposite Filter

variable {I : Type} [Preorder I] (D : RingNet I S)

structure Base (a : R →+* S) where
  of : ∀ i, R →+* D.obj i
  map_of : ∀ {i j} (h : i ≤ j), (D.map h).comp (of i) = of j
  ι_of : ∀ i, (D.ι i).comp (of i) = a

lemma ι_map_apply {i j : I} (h : i ≤ j) (x : D.obj i) :
    D.ι j (D.map h x) = D.ι i x :=
  DFunLike.congr_fun (D.ι_map h) x

lemma map_map {i j k : I} (h : i ≤ j) (h' : j ≤ k) (x : D.obj i) :
    D.map h' (D.map h x) = D.map (h.trans h') x :=
  DFunLike.congr_fun (D.map_trans h h') x

@[instance_reducible]
def ringDiagram : I ⥤ CommRingCat.{0} where
  obj i := .of (D.obj i)
  map h := CommRingCat.ofHom (D.map h.le)
  map_id i := congrArg CommRingCat.ofHom (D.map_refl i)
  map_comp f g := congrArg CommRingCat.ofHom (D.map_trans f.le g.le).symm

set_option backward.isDefEq.respectTransparency false
@[instance_reducible]
def ringCocone : Cocone D.ringDiagram where
  pt := .of S
  ι :=
    { app i := CommRingCat.ofHom (D.ι i)
      naturality _ _ f := by
        exact congrArg CommRingCat.ofHom (D.ι_map f.le) }

abbrev specDiagram := D.ringDiagram.op ⋙ Scheme.Spec

@[instance_reducible]
def specCone : Cone D.specDiagram :=
  Scheme.Spec.mapCone D.ringCocone.op

def ringIsColimit [IsDirectedOrder I] [Nonempty I] : IsColimit D.ringCocone := by
  have := reflectsColimit_of_reflectsIsomorphisms D.ringDiagram (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i,y,h⟩ := D.surj x
    exact ⟨i,y,h.symm⟩
  intro i x y h
  obtain ⟨j,g,h⟩ := D.inj (i := i) (x := x) (y := y) h
  exact ⟨j,homOfLE g,h⟩

def specIsLimit [IsDirectedOrder I] [Nonempty I] : IsLimit D.specCone :=
  isLimitOfPreserves _ D.ringIsColimit.op

namespace Base

variable {D} {a : R →+* S} (b : D.Base a) (X : Sch R)

open Sch

@[instance_reducible]
def diagram : Iᵒᵖ ⥤ Scheme.{0} where
  obj i := (X.bc (b.of i.unop)).scheme.left
  map f := X.bcProjMap _ (b.map_of f.unop.le)
  map_id i := Eq.trans (X.bcProjMap_congr (D.map_refl i.unop)) X.bcProjMap_id
  map_comp f g := by
    rw [bcProjMap_comp]
    exact X.bcProjMap_congr (D.map_trans _ _).symm

@[instance_reducible]
def cone : Cone (b.diagram X) where
  pt := (X.bc a).scheme.left
  π :=
    { app i := X.bcProjMap _ (b.ι_of i.unop)
      naturality i j f := by
        change 𝟙 (X.bc a).scheme.left ≫ X.bcProjMap _ (b.ι_of j.unop) =
          X.bcProjMap _ (b.ι_of i.unop) ≫ X.bcProjMap _ (b.map_of f.unop.le)
        rw [Category.id_comp, bcProjMap_comp]
        exact X.bcProjMap_congr (D.ι_map _).symm }

@[instance_reducible]
def toSpec : b.diagram X ⟶ D.specDiagram where
  app i := (X.bc (b.of i.unop)).scheme.hom
  naturality _ _ f := X.bcProjMap_hom _ (b.map_of f.unop.le)

def isLimit [IsDirectedOrder I] [Nonempty I] : IsLimit (b.cone X) :=
  have := IsCofiltered.isConnected Iᵒᵖ
  isLimitOfIsPullbackOfIsConnected (b.toSpec X) (b.cone X) D.specCone
    ⟨(X.bc a).scheme.hom, fun i => (X.bcProjMap_hom _ (b.ι_of i.unop)).symm⟩
    (fun i => X.isPullback_bcProjMap _ (b.ι_of i.unop)) D.specIsLimit

instance {i j} (f : i ⟶ j) : IsAffineHom ((b.diagram X).map f) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom)
    (X.isPullback_bcProjMap _ (b.map_of f.unop.le)).flip inferInstance

instance [QuasiCompact X.scheme.hom] (i : Iᵒᵖ) :
    CompactSpace ((b.diagram X).obj i) :=
  (quasiCompact_iff_compactSpace _).mp
    (MorphismProperty.of_isPullback (X.isPullback_bc (b.of i.unop)) inferInstance)

instance [QuasiSeparated X.scheme.hom] (i : Iᵒᵖ) :
    QuasiSeparatedSpace ((b.diagram X).obj i) :=
  (quasiSeparated_iff_quasiSeparatedSpace _).mp
    (MorphismProperty.of_isPullback (X.isPullback_bc (b.of i.unop)) inferInstance)

@[instance_reducible]
def toBase : b.diagram X ⟶ (Functor.const _).obj (Spec (.of R)) where
  app i := X.bcProj (b.of i.unop) ≫ X.scheme.hom
  naturality i j f := by
    change X.bcProjMap _ (b.map_of f.unop.le) ≫ X.bcProj (b.of j.unop) ≫ X.scheme.hom =
      (X.bcProj (b.of i.unop) ≫ X.scheme.hom) ≫ 𝟙 (Spec (.of R))
    rw [bcProjMap_proj_assoc, Category.comp_id]

variable {X} {Y : Sch R} [IsDirectedOrder I] [Nonempty I]

/-- Any map after base change along a directed limit descends to some level. -/
lemma exists_hom [QuasiCompact X.scheme.hom] [QuasiSeparated X.scheme.hom]
    [LocallyOfFinitePresentation Y.scheme.hom] (u : X.bc a ⟶ Y.bc a) :
    ∃ i, ∃ v : X.bc (b.of i) ⟶ Y.bc (b.of i), v.bcMap _ (b.ι_of i) = u := by
  obtain ⟨i,g,hg,hover⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ (b.toBase X) Y.scheme.hom _ (b.isLimit X) u.unbase (by
      ext1; funext i
      change X.bcProjMap _ (b.ι_of _) ≫ X.bcProj (b.of i.unop) ≫ X.scheme.hom =
        u.unbase ≫ Y.scheme.hom
      rw [u.unbase_hom, bcProjMap_proj_assoc])
  obtain ⟨v,hv⟩ := exists_unbase (X := X) (a := b.of i.unop) (Y := Y) g hover
  refine ⟨i.unop,v,unbase_ext ?_⟩
  rw [v.bcMap_unbase, hv]
  exact hg

/-- Equality after base change to the limit descends to some level. -/
lemma exists_eq [QuasiCompact X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom] {i}
    {u v : X.bc (b.of i) ⟶ Y.bc (b.of i)}
    (h : u.bcMap _ (b.ι_of i) = v.bcMap _ (b.ι_of i)) :
    ∃ j, ∃ hij : i ≤ j, u.bcMap _ (b.map_of hij) = v.bcMap _ (b.map_of hij) := by
  have e := congrArg NatHom.unbase h
  rw [u.bcMap_unbase, v.bcMap_unbase] at e
  obtain ⟨j,g,hg⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    _ (b.toBase X) Y.scheme.hom _ (b.isLimit X) (i := op i)
    u.unbase v.unbase u.unbase_hom.symm v.unbase_hom.symm e
  refine ⟨j.unop,g.unop.le,unbase_ext ?_⟩
  rw [u.bcMap_unbase, v.bcMap_unbase]
  exact hg

end Base

instance (i) : CompactSpace (D.specDiagram.obj i) :=
  inferInstanceAs (CompactSpace (Spec _))

instance (i) : QuasiSeparatedSpace (D.specDiagram.obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec _))

instance {i j} (f : i ⟶ j) : IsAffineHom (D.specDiagram.map f) :=
  inferInstanceAs (IsAffineHom (spMap (D.map f.unop.le)))

namespace Base

variable {D} {a : R →+* S} (b : D.Base a) {X Y : Sch R}

@[instance_reducible]
def fromSpec : D.specDiagram ⟶ (Functor.const _).obj (Spec (.of R)) where
  app i := spMap (b.of i.unop)
  naturality i j f := by
    change spMap (D.map f.unop.le) ≫ spMap (b.of j.unop) =
      spMap (b.of i.unop) ≫ 𝟙 (Spec (.of R))
    rw [Category.comp_id, ← spMap_comp, b.map_of]

open Sch
variable [IsDirectedOrder I] [Nonempty I]

lemma exists_pt [LocallyOfFinitePresentation X.scheme.hom] (x : X.pt a) :
    ∃ i, ∃ y : X.pt (b.of i), X.map _ (b.ι_of i) y = x := by
  obtain ⟨i,g,hg,hover⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ b.fromSpec X.scheme.hom _ D.specIsLimit (X.model.equiv _ x).left (by
      ext1; funext i
      change spMap (D.ι i.unop) ≫ spMap (b.of i.unop) = (X.model.equiv _ x).left ≫ X.scheme.hom
      rw [Over.w, ← spMap_comp, b.ι_of]; rfl)
  obtain ⟨y,hy⟩ := (X.model.equiv (b.of i.unop)).surjective (Over.homMk g hover)
  refine ⟨i.unop,y,(X.model.equiv _).injective ?_⟩
  rw [X.model.naturality, hy]
  ext1
  exact hg

lemma exists_pt_eq [LocallyOfFiniteType X.scheme.hom] {i} {x y : X.pt (b.of i)}
    (h : X.map _ (b.ι_of i) x = X.map _ (b.ι_of i) y) :
    ∃ j, ∃ hij : i ≤ j, X.map _ (b.map_of hij) x = X.map _ (b.map_of hij) y := by
  have e := congrArg (X.model.equiv a) h
  rw [X.model.naturality, X.model.naturality] at e
  obtain ⟨j,f,hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    _ b.fromSpec X.scheme.hom _ D.specIsLimit (i := op i)
    (X.model.equiv _ x).left (X.model.equiv _ y).left
    (Over.w (X.model.equiv _ x)).symm (Over.w (X.model.equiv _ y)).symm
    (congrArg (·.left) e)
  refine ⟨j.unop,f.unop.le,(X.model.equiv _).injective ?_⟩
  rw [X.model.naturality, X.model.naturality]
  ext1
  exact hf

omit [IsDirectedOrder I] [Nonempty I] in
lemma bcMap_toLimit {i j} (h : i ≤ j) (u : X.bc (b.of i) ⟶ Y.bc (b.of i)) :
    (u.bcMap _ (b.map_of h)).bcMap _ (b.ι_of j) = u.bcMap _ (b.ι_of i) := by
  rw [u.bcMap_bcMap]
  exact u.bcMap_congr (D.ι_map _)

omit [IsDirectedOrder I] [Nonempty I] in
lemma bcMap_trans {i j k} (h : i ≤ j) (h' : j ≤ k)
    (u : X.bc (b.of i) ⟶ Y.bc (b.of i)) :
    (u.bcMap _ (b.map_of h)).bcMap _ (b.map_of h') = u.bcMap _ (b.map_of (h.trans h')) := by
  rw [u.bcMap_bcMap]
  exact u.bcMap_congr (D.map_trans _ _)

lemma eventually_hom [QuasiCompact X.scheme.hom] [QuasiSeparated X.scheme.hom]
    [LocallyOfFinitePresentation Y.scheme.hom] (u : X.bc a ⟶ Y.bc a) :
    ∀ᶠ i in atTop, ∃ v : X.bc (b.of i) ⟶ Y.bc (b.of i), v.bcMap _ (b.ι_of i) = u := by
  obtain ⟨i,v,h⟩ := b.exists_hom u
  exact eventually_atTop.mpr ⟨i, fun _ hij =>
    ⟨_, (b.bcMap_toLimit hij v).trans h⟩⟩

lemma eventually_eq [QuasiCompact X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom] {i}
    {u v : X.bc (b.of i) ⟶ Y.bc (b.of i)}
    (h : u.bcMap _ (b.ι_of i) = v.bcMap _ (b.ι_of i)) :
    ∀ᶠ j in atTop, ∃ hij : i ≤ j, u.bcMap _ (b.map_of hij) = v.bcMap _ (b.map_of hij) := by
  obtain ⟨j,hij,e⟩ := b.exists_eq h
  refine eventually_atTop.mpr ⟨j, fun k hjk => ⟨hij.trans hjk, ?_⟩⟩
  rw [← b.bcMap_trans hij hjk, ← b.bcMap_trans hij hjk, e]

lemma eventually_iso [QuasiCompact X.scheme.hom] [QuasiSeparated X.scheme.hom]
    [LocallyOfFinitePresentation X.scheme.hom]
    [QuasiCompact Y.scheme.hom] [QuasiSeparated Y.scheme.hom]
    [LocallyOfFinitePresentation Y.scheme.hom]
    (e : X.bc a ≅ Y.bc a) :
    ∀ᶠ i in atTop, ∃ v : X.bc (b.of i) ≅ Y.bc (b.of i), v.hom.bcMap _ (b.ι_of i) = e.hom := by
  obtain ⟨i, ⟨f,hf⟩, g,hg⟩ := ((b.eventually_hom e.hom).and (b.eventually_hom e.inv)).exists
  have l := b.eventually_eq (u := f ≫ g) (v := 𝟙 _) (by simp [hf,hg])
  have r := b.eventually_eq (u := g ≫ f) (v := 𝟙 _) (by simp [hf,hg])
  refine (l.and r).mono ?_
  rintro j ⟨⟨hij,hl⟩,_,hr⟩
  rw [NatHom.comp_bcMap, NatHom.id_bcMap] at hl hr
  exact ⟨⟨_,_,hl,hr⟩, (b.bcMap_toLimit hij f).trans hf⟩

end Base

/-- Indices starting from `i`. -/
structure Tail (i : I) where
  val : I
  le : i ≤ val

instance (i : I) : Preorder (Tail i) :=
  Preorder.lift Tail.val

instance (i : I) : Nonempty (Tail i) := ⟨i,le_rfl⟩

variable [IsDirectedOrder I]

instance (i : I) : IsDirectedOrder (Tail i) := by
  constructor
  intro j k
  obtain ⟨l,hj,hk⟩ := directed_of (· ≤ ·) j.val k.val
  exact ⟨⟨l,j.le.trans hj⟩,hj,hk⟩

@[instance_reducible]
def tail (i : I) : RingNet (Tail i) S where
  obj j := D.obj j.val
  map h := D.map h
  ι j := D.ι j.val
  map_refl j := D.map_refl _
  map_trans h h' := D.map_trans h h'
  ι_map h := D.ι_map h
  surj x := by
    obtain ⟨j,y,e⟩ := D.surj x
    obtain ⟨k,hi,hj⟩ := directed_of (· ≤ ·) i j
    exact ⟨⟨k,hi⟩,_, (D.ι_map_apply hj y).trans e⟩
  inj {j} _ _ h := by
    obtain ⟨k,hj,e⟩ := D.inj h
    exact ⟨⟨k,j.le.trans hj⟩,hj,e⟩

@[instance_reducible]
def tailBase (i : I) : (D.tail i).Base (D.ι i) where
  of j := D.map j.le
  map_of _ := D.map_trans _ _
  ι_of _ := D.ι_map _

lemma exists_hom {i} {X Y : Sch (D.obj i)}
    [QuasiCompact X.scheme.hom] [QuasiSeparated X.scheme.hom]
    [LocallyOfFinitePresentation Y.scheme.hom] (u : X.bc (D.ι i) ⟶ Y.bc (D.ι i)) :
    ∃ j, ∃ hij : i ≤ j, ∃ v : X.bc (D.map hij) ⟶ Y.bc (D.map hij),
      v.bcMap _ (D.ι_map hij) = u := by
  obtain ⟨j,v,e⟩ := (D.tailBase i).exists_hom u
  exact ⟨j.val,j.le,v,e⟩

lemma Base.exists_bc_eq [Nonempty I] {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    {X Y : Sch R} [QuasiCompact X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom]
    {u v : X ⟶ Y} (h : u.bc a = v.bc a) :
    ∃ i, u.bc (b.of i) = v.bc (b.of i) := by
  let i : I := Classical.arbitrary _
  obtain ⟨j,_,e⟩ := b.exists_eq (u := u.bc (b.of i)) (v := v.bc (b.of i))
    (by simpa using h)
  exact ⟨j, by simpa using e⟩

end RingNet

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
