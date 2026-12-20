module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.LiftExist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.EtPreRing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Locus

/-!
# Coefficient systems from probes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}

structure Coeff (p : ℕ) (π : R →+* k) where
  obj : Probe p π → AddCommGrpCat.{0}
  map {X Y : Probe p π} : X.Map Y → obj X →+ obj Y
  id (X) (x) : map (.id X) x = x
  comp {X Y Z : Probe p π} (f : X.Map Y) (g : Y.Map Z) (x) : map (g.comp f) x = map g (map f x)

structure Coeff.Hom (F G : Coeff p π) where
  app (X) : F.obj X →+ G.obj X
  natural {X Y : Probe p π} (f : X.Map Y) (x) : G.map f (app X x) = app Y (F.map f x)

variable [Fact p.Prime] [EtIntegralBC.{0}] {L : CoordBase p π}
  {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S'']
  {r : k →+* S} {r' : k →+* S'} {r'' : k →+* S''}

namespace EulerLift

variable (X : EulerLift L r) (Y : EulerLift L r') (Z : EulerLift L r'')

def aff (U : EtAff (Sp S)) : EulerLift L (U.pt.toRingHom.comp r) := by
  have : Etale (Sp.map U.pt.toRingHom) := by
    rw [show Sp.map U.pt.toRingHom = U.pt.hom from Sp.map_pre _]
    infer_instance
  exact (X.etale _).some

def loc (x : (Sp S).GeomPt) : EulerLift L (x.locPoint.toRingHom.comp r) :=
  (X.stalk x).some

abbrev germ (U : EtAff (Sp S)) {x : (Sp S).GeomPt} (t : x.Lift U.pt.hom) :
    (X.aff U).probe.Map (X.loc x).probe :=
  (X.aff U).map (X.loc x) (U.ρ t) (by rw [← RingHom.comp_assoc, ← Sp.toRingHom_map, U.ρ_pt])

omit [EtIntegralBC] in
lemma over (f : X.probe.Map Y.probe) : Sp.map f.ψ ≫ Sp.map r = Sp.map r' := by
  rw [← Sp.map_comp, f.r]

omit [Fact p.Prime] [EtIntegralBC] in
lemma over_aux {A B : Type} [CommRing A] [CommRing B]
    (f : Sp S' ⟶ Sp S) (e : f ≫ Sp.map r = Sp.map r')
    {x : (Sp S).pt A} {y : (Sp S').pt B} {φ : A →+* B} (h : x.map φ = f.pt y) :
    φ.comp (x.toRingHom.comp r) = y.toRingHom.comp r' := by
  rw [← RingHom.comp_assoc, ← Sp.toRingHom_map, h]
  apply Sp.ptEquiv.symm.injective
  change Sp.pt _ = Sp.pt _
  rw [← Sp.map_pt, ← Sp.map_pt, ← Scheme.pt.pt_comp, e]

abbrev locMap (f : Sp S' ⟶ Sp S) (e : f ≫ Sp.map r = Sp.map r') (y : (Sp S').GeomPt) :
    (X.loc (y.push f)).probe.Map (Y.loc y).probe :=
  (X.loc _).map (Y.loc y) (y.mapO f) (over_aux f e (y.locPoint_mapO f))

abbrev toLoc (x : (Sp S).GeomPt) : X.probe.Map (X.loc x).probe :=
  X.map (X.loc x) x.locPoint.toRingHom rfl

lemma locMap_toLoc (f : X.probe.Map Y.probe) (y : (Sp S').GeomPt) :
    (X.locMap Y _ (X.over Y f) y).comp (X.toLoc _) = (Y.toLoc y).comp f := by
  apply X.map_ext (Y.loc _)
  change (y.mapO (Sp.map f.ψ)).comp (y.push _).locPoint.toRingHom = y.locPoint.toRingHom.comp _
  rw [← Sp.toRingHom_map, y.locPoint_mapO, Sp.map_pt, Sp.toRingHom_pt]

end EulerLift

namespace Coeff

variable (F : Coeff p π) (X : EulerLift L r) (Y : EulerLift L r') (Z : EulerLift L r'')

abbrev pre : EtPre (Sp S) where
  obj U := F.obj (X.aff U).probe
  stalk x := F.obj (X.loc x).probe
  germ {U} _ t := F.map (X.germ U t)

lemma restricts : (F.pre X).Restricts := by
  apply EtPre.restricts_of_ring
  intro U V φ e a
  let f := (X.aff U).map (X.aff V) φ
    (by rw [← RingHom.comp_assoc, ← Sp.toRingHom_map, e])
  refine ⟨F.map f a, fun x t v h => ?_⟩
  dsimp only [pre]
  rw [← F.comp]
  exact congrArg (fun g => F.map g a) ((X.aff U).map_ext (X.loc x) h)

def Valid (L : CoordBase p π) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] {r : k →+* S} (X : EulerLift L r), (F.pre X).Valid

variable {F}

abbrev Valid.ab (h : F.Valid L) := (F.pre X).ab (h X)

abbrev Valid.pull (h : F.Valid L) (f : Sp S' ⟶ Sp S) (e : f ≫ Sp.map r = Sp.map r') :
    (h.ab X).Arrow (h.ab Y) :=
  EtPre.arrow (h X) (h Y) f (fun y => F.map (X.locMap Y f e y)) (by
    apply EtPre.compatibleOver_of_ring
    intro U V φ k a
    refine ⟨F.map ((X.aff U).map (Y.aff V) φ (EulerLift.over_aux f e k)) a, fun y t v d => ?_⟩
    dsimp only [pre]
    rw [← F.comp, ← F.comp]
    exact congrArg (fun g => F.map g a) ((X.aff U).map_ext (Y.loc y) d))

lemma Valid.pull_comp (h : F.Valid L) (f : Sp S' ⟶ Sp S) (g : Sp S'' ⟶ Sp S')
    (e : f ≫ Sp.map r = Sp.map r') (e' : g ≫ Sp.map r' = Sp.map r'') :
    h.pull X Z (g ≫ f) (by rw [Category.assoc, e, e']) =
      (h.pull Y Z g e').comp (h.pull X Y f e) := by
  apply AbSh.Arrow.ext_apply (EtSite.map_comp g f)
  intro z _ a
  let m := X.locMap Y f e (z.push g)
  let n := Y.locMap Z g e' z
  change F.map _ a = F.map n (F.map m a)
  have eq : X.locMap Z (g ≫ f) (by rw [Category.assoc, e, e']) z = n.comp m :=
    (X.loc _).map_ext (Z.loc z) (z.mapO_comp g f)
  exact (congrArg (fun j => F.map j a) eq).trans (F.comp m n a)

lemma Valid.pull_congr (h : F.Valid L) {f g : Sp S' ⟶ Sp S}
    {e : f ≫ Sp.map r = Sp.map r'} {e' : g ≫ Sp.map r = Sp.map r'} (a : f = g) :
    h.pull X Y f e = h.pull X Y g e' := by cases a; rfl

abbrev Valid.arrow (h : F.Valid L) (f : X.probe.Map Y.probe) :
    (h.ab X).Arrow (h.ab Y) :=
  h.pull X Y (Sp.map f.ψ) (X.over Y f)

lemma Valid.arrow_comp (h : F.Valid L) (f : X.probe.Map Y.probe) (g : Y.probe.Map Z.probe) :
    h.arrow X Z (g.comp f) = (h.arrow Y Z g).comp (h.arrow X Y f) := by
  rw [Valid.arrow, Valid.arrow, Valid.arrow, ← Valid.pull_comp]
  exact h.pull_congr X Z (Sp.map_comp _ _)

variable {G : Coeff p π}

abbrev Hom.ab (u : F.Hom G) (h : F.Valid L) (i : G.Valid L) :
    (h.ab X).Hom (i.ab X) :=
  EtPre.hom (h X) (i X) (fun x => u.app (X.loc x).probe) fun U a =>
    ⟨u.app (X.aff U).probe a, fun _ t => u.natural (X.germ U t) a⟩

lemma Hom.square (u : F.Hom G) (h : F.Valid L) (i : G.Valid L) (f : X.probe.Map Y.probe) :
    (i.arrow X Y f).comp (u.ab X h i).arrow = (u.ab Y h i).arrow.comp (h.arrow X Y f) :=
  AbSh.Arrow.ext_apply ((Geom.id_comp _).trans (Geom.comp_id _).symm) fun y _ a =>
    u.natural (X.locMap Y _ (X.over Y f) y) a

namespace Valid
variable (h : F.Valid L)

lemma equiv_exists :
    ∃ e : F.obj X.probe ≃+ (h.ab X).Sections,
      ∀ a x, (e a).app x () = F.map (X.toLoc x) a := by
  let U := EtAff.id S
  have : IsIso U.pt.hom := inferInstanceAs (IsIso (𝟙 (Sp S)))
  have idU : U.pt.toRingHom = .id S := by
    change Sp.pre (𝟙 (Sp S)) = _
    rw [← Sp.map_id, Sp.pre_map]
  let f := X.map (X.aff U) U.pt.toRingHom rfl
  let g := (X.aff U).map X (.id S) (by rw [idU]; rfl)
  let d : F.obj X.probe ≃+ F.obj (X.aff U).probe := {
    toFun := F.map f
    invFun := F.map g
    map_add' := map_add _
    left_inv a := by rw [← F.comp, show g.comp f = .id _ from X.map_ext X idU, F.id]
    right_inv a := by
      rw [← F.comp, show f.comp g = .id _ from (X.aff U).map_ext _ idU, F.id]
  }
  refine ⟨d.trans ((F.pre X).sections (h X) U), fun a x => ?_⟩
  let t : x.Lift U.pt.hom := ⟨x.hom, Category.comp_id _⟩
  rw [AddEquiv.trans_apply, (F.pre X).sections_app (h X) U _ x t]
  change F.map (X.germ U t) (F.map f a) = _
  rw [← F.comp]
  apply congrArg (fun g => F.map g a)
  apply X.map_ext (X.loc x)
  change (U.ρ t).comp U.pt.toRingHom = _
  rw [← Sp.toRingHom_map, U.ρ_pt]
  rfl

def secs : F.obj X.probe ≃+ (h.ab X).Sections := (h.equiv_exists X).choose

lemma secs_app (a) (x) : (h.secs X a).app x () = F.map (X.toLoc x) a :=
  (h.equiv_exists X).choose_spec ..

lemma global_secs (f : X.probe.Map Y.probe) (a) :
    (h.arrow X Y f).onGlobal (h.secs X a) = h.secs Y (F.map f a) := by
  refine Sheets.Hom.ext (funext fun y => funext fun _ => ?_)
  change F.map (X.locMap Y _ (X.over Y f) y) ((h.secs X a).app _ ()) = (h.secs Y _).app y ()
  rw [secs_app, secs_app, ← F.comp, X.locMap_toLoc, F.comp]

end Valid

lemma Hom.global_secs (u : F.Hom G) (h : F.Valid L) (i : G.Valid L) (a) :
    (u.ab X h i).arrow.onGlobal (h.secs X a) = i.secs X (u.app X.probe a) := by
  refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
  change u.app (X.loc x).probe ((h.secs X a).app x ()) = (i.secs X _).app x ()
  rw [h.secs_app, i.secs_app, u.natural]

end Coeff
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
