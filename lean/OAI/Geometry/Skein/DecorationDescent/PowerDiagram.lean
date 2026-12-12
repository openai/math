import OAI.CategoryTheory.DG.FiberwiseAssembly
import OAI.Geometry.Skein.SpatialAlgebra.CohomologicalTrace
import OAI.Geometry.Skein.SpatialAlgebra.DecorationPowers

/-!
Finite nonempty sets index powers of the decoration data. Diagrams on the Grothendieck construction
correspond to compatible sections.
-/

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG

inductive FiniteNonempty
| lone
| more (i : FiniteNonempty)

namespace FiniteNonempty

def Carrier : FiniteNonempty → Type
  | lone => Unit
  | more i => Option i.Carrier

instance (i : FiniteNonempty) : Finite i.Carrier := by
  induction i <;> unfold Carrier <;> infer_instance

instance (i : FiniteNonempty) : Nonempty i.Carrier := by
  cases i with
  | lone => exact ⟨()⟩
  | more _ => exact ⟨none⟩

@[ext]
structure Hom (i j : FiniteNonempty) where
  reindex : j.Carrier → i.Carrier

instance : SmallCategory FiniteNonempty where
  Hom := Hom
  id _ := ⟨id⟩
  comp f g := ⟨f.reindex ∘ g.reindex⟩

variable {i j : FiniteNonempty}

lemma hom_ext {f g : i ⟶ j} (e : ∀ x, f.reindex x = g.reindex x) : f = g :=
  Hom.ext (funext e)

lemma aspheric : Aspheric FiniteNonempty :=
  .isInitial (Limits.IsInitial.ofUniqueHom (fun _ => (⟨fun _ => ()⟩ : lone ⟶ _))
    (fun _ _ => hom_ext (fun _ => rfl)))

def add : FiniteNonempty ⥤ FiniteNonempty where
  obj i := more i
  map f := ⟨Option.map f.reindex⟩
  map_id _ := hom_ext (by rintro (_|_) <;> rfl)
  map_comp _ _ := hom_ext (by rintro (_|_) <;> rfl)

def before (i) : add.obj i ⟶ i := ⟨some⟩

def after (i) : add.obj i ⟶ lone := ⟨fun _ => none⟩

open StructuredArrow

lemma aspheric_restrictHistory {C : Type} [SmallCategory C] (u : FiniteNonempty ⥤ C) (c : C)
    {A : Type} (e : ∀ i : FiniteNonempty, (c ⟶ u.obj i) ≃ (i.Carrier → A))
    (nat : ∀ {i j} (g : c ⟶ u.obj i) (f : i ⟶ j),
      e _ (g ≫ u.map f) = e _ g ∘ f.reindex) (a : A) :
    Aspheric (StructuredArrow c u) := by
  let base := StructuredArrow.mk ((e lone).symm (fun _ => a))
  let row (x : StructuredArrow c u) := e _ x.hom
  let addRow (x : StructuredArrow c u) : (add.obj x.right).Carrier → A :=
    fun t => Option.elim t a (row x)
  let new (x : StructuredArrow c u) := (e _).symm (addRow x)
  have commute {x y : StructuredArrow c u} (α : x ⟶ y) :
      new x ≫ u.map (add.map α.right) = new y := by
    apply (e _).injective
    rw [nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    funext t
    cases t with
    | none => rfl
    | some v =>
      exact congrFun ((nat x.hom α.right).symm.trans
        (congrArg (e _) (StructuredArrow.w α))) v

  let grow : StructuredArrow c u ⥤ StructuredArrow c u := {
    obj x := StructuredArrow.mk (new x)
    map α := homMk _ (commute α)
    map_id _ := StructuredArrow.hom_ext _ _ (add.map_id _)
    map_comp _ _ := StructuredArrow.hom_ext _ _ (add.map_comp ..)
  }
  let L : grow ⟶ 𝟭 _ := {
    app x := homMk (before _) (show new x ≫ _ = x.hom by
      apply (e _).injective
      rw [nat, Equiv.apply_symm_apply]; rfl)
    naturality _ _ _ := StructuredArrow.hom_ext _ _ rfl
  }
  let R : grow ⟶ (Functor.const _).obj base := {
    app x := homMk (after _) (show new x ≫ _ = (e _).symm _ by
      apply (e _).injective
      rw [nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
    naturality _ _ _ := StructuredArrow.hom_ext _ _ rfl
  }
  exact .zigzag ((Zigzag.of_hom L).symm.trans (.of_hom R))

end FiniteNonempty

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable (T) {i j : FiniteNonempty}

abbrev level (i : FiniteNonempty) := T.power i.Carrier

abbrev erase (i : FiniteNonempty) := forgetDecoration (level T i)

abbrev reindexPower (f : i ⟶ j) : DecorationMap (level T i) (level T j) :=
  T.reindex f.reindex

variable {T}

abbrev diagonalMap (r : DecorationMap R T) (i : FiniteNonempty) : DecorationMap R (level T i) :=
  r.seq (T.replicate _)

abbrev LocalAlgebras (T : Decorations U) (i) := LocalDiagrams (level T i)

abbrev Link (f : i ⟶ j) (x : LocalAlgebras T i) (y : LocalAlgebras T j) :=
  OverMap (reindexPower T f) x y

variable (T)

def powerDiagram : Displayed FiniteNonempty where
  Obj := LocalAlgebras T
  Hom := Link
  id' x e :=
    (OverMap.vertical (𝟙 x)).change (by subst_vars; rfl)
  comp' a b e :=
    (a.seq b).change (by subst_vars; rfl)
  id_comp' _ _ := OverMap.ext fun _ => id_comp _
  comp_id' _ _ := OverMap.ext fun _ => comp_id _
  assoc' _ _ _ _ _ _ _ := OverMap.ext fun _ => assoc ..

def under {x y : LocalAlgebras T i} (a : (powerDiagram T).Hom (𝟙 i) x y) : x ⟶ y :=
  OverMap.under a

lemma preCart (f : i ⟶ j) (y : LocalAlgebras T j) :
    (powerDiagram T).IsPrecartesian (f := f) (y := y) (OverMap.cartesianLift
        (reindexPower T f) y) := by
  intro z
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => OverMap.vertical b.unwrap,
     fun _ => OverMap.ext fun _ => comp_id _,
     fun _ => OverMap.ext fun _ => comp_id _⟩

/-- Restriction from undecorated `LocalDiagrams` as a section. All transitions of the section
are identities. -/
def readAll {J : Type} [SmallCategory J] (p : J ⥤ FiniteNonempty) :
    LocalDiagrams (plain U) ⥤ (powerDiagram T).FunctorLift p where
  obj x := {
    obj j := (restrict (erase T (p.obj j))).obj x
    map {_ j} f := OverMap.cross (reindexPower T (p.map f)) (erase T (p.obj j)) x
    map_id _ := rfl
    map_comp _ _ := OverMap.ext fun _ => (id_comp _).symm
  }
  map a := {
    app j := OverMap.vertical ((restrict (erase T (p.obj j))).map a)
    natural _ := OverMap.ext fun _ => (id_comp _).trans (comp_id _).symm
  }
  map_id _ := rfl
  map_comp _ _ := rfl

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

/-! Grothendieck construction of the power resolution. Objects in any fiber are the same to very
high strictness. -/

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {J : Type} [SmallCategory J] (T) (p : J ⥤ FiniteNonempty) {i j k : J}

abbrev levelIndex (i : J) := Index (level T (p.obj i))

def shift : IndexedCat (levelIndex T p) where
  act f := (reindexPower T (p.map f)).change
  id_act i := by rw [p.map_id]; exact DecorationMap.change_id
  comp_act f g := by
    rw [p.map_comp]
    exact DecorationMap.change_seq (reindexPower T (p.map f)) (reindexPower T (p.map g))

instance : (shift T p).StrictTransport where
  strictOnSlots_act f := (reindexPower T (p.map f)).syntaxMap.strictOnSlots

abbrev PowerIndex := Grothendieck (shift T p)

abbrev forgetAtLevel (j : J) := (erase T (p.obj j)).change

def forgetPower : PowerIndex T p ⥤ Index (plain U) where
  obj x := (forgetAtLevel T p x.base).obj x.fiber
  map {_ y} f := (forgetAtLevel T p y.base).map f.fiber
  map_id x := (forgetAtLevel T p x.base).map_id _
  map_comp {_ _ z} f g := (forgetAtLevel T p z.base).map_comp
    (((shift T p).act g.base).map f.fiber) g.fiber

lemma trim : StrictOnSlots (forgetPower T p) where
  slots _ := rfl
  slotMaps {_ y} f a := (erase T (p.obj y.base)).syntaxMap.strictOnSlots.slotMaps f.fiber a
  proj := by
    rintro _ _ _ @⟨i, _, _, f, h⟩
    exact (erase T (p.obj i)).tight.projects h

abbrev forgetDecoration := (trim T p).preservesSlots.toPreservesCuts

abbrev forgetEnv := (DecorationDescent.forgetDecoration T p).activeCat

/-- Transition marking. -/
def transitions : MorphismProperty (ActiveCat (PowerIndex T p)) :=
  fun _ _ f => ∃ e, f.underlying.fiber = eqToHom e

lemma trace_id (x) : transitions T p (𝟙 x) := ⟨rfl, rfl⟩

abbrev transitionArrow (f : i ⟶ j) (x : levelIndex T p i) := Grothendieck.lift (shift T p) f x

lemma transitionArrow_forgetPower (f : i ⟶ j) (x : levelIndex T p i) :
    (forgetPower T p).map (transitionArrow T p f x) = 𝟙 _ :=
  (forgetAtLevel T p j).map_id _

lemma powerEnvelope_ext {x y : PowerIndex T p} {f g : x ⟶ y} (h : f.base = g.base)
    (e : f.fiber = g.fiber) : f = g :=
  Grothendieck.Hom.ext h (e.trans (id_comp _).symm)

lemma transitionArrow_comp (f : i ⟶ j) (g : j ⟶ k) (x : levelIndex T p i) :
    transitionArrow T p f x ≫ transitionArrow T p g _ = transitionArrow T p (f ≫ g) x :=
  powerEnvelope_ext T p rfl ((comp_id _).trans (((shift T p).act g).map_id _))

@[elab_as_elim]
lemma transition_cases
    {motive : {x y : ActiveCat (PowerIndex T p)} → (f : x ⟶ y) → transitions T p f → Prop}
    (step : ∀ {i j} (f : i ⟶ j) (x : levelIndex T p i),
      motive (x := ⟨⟨i, x⟩⟩) (y := ⟨⟨j, _⟩⟩)
        ⟨transitionArrow T p f x, Grothendieck.active_lift _ f x⟩ ⟨rfl, rfl⟩)
    {x y} {f : x ⟶ y} (h : transitions T p f) : motive f h := by
  rcases x with ⟨⟨i, x⟩⟩
  rcases y with ⟨⟨j, y⟩⟩
  rcases f with ⟨⟨f, a⟩, ha⟩
  change i ⟶ j at f
  change (∃ e, a = eqToHom e) at h
  rcases h with ⟨e, h⟩
  change ((shift T p).act f).obj x = y at e
  subst y
  cases h
  exact step f x

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {J : Type} [SmallCategory J] (T) (p : J ⥤ FiniteNonempty) {i j k : J}

open OAI.CategoryTheory.DG.Grothendieck OAI.CategoryTheory.DG.Grothendieck.Fold

abbrev piece (X : SplitDiagram (PowerIndex T p) DGCat) (i : J) :=
  Fold.restriction X i

abbrev restrictionMap (X : SplitDiagram (PowerIndex T p) DGCat) (f : i ⟶ j)
    (x : levelIndex T p i) :=
  X.map (active_lift _ f x)

def FiberwiseLocal : ObjectProperty (SplitDiagram (PowerIndex T p) DGCat) :=
  fun X => (∀ i, IsLocal (piece T p X i)) ∧
    ∀ ⦃i j⦄ (f : i ⟶ j) (x), WeakEq (restrictionMap T p X f x)

lemma fiberwiseLocal_weInvariant : FullSubcat.WeakEqInvariant (FiberwiseLocal T p) := by
  intro X Y a w
  refine and_congr (forall_congr' (fun i =>
    isLocal_iff ((strictOnSlots_fiberInclusion (shift T p) i).preservesSlots.homotopical_pull DGCat w))) ?_
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun f => forall_congr'
    fun x => ?_
  let k := active_lift (shift T p) f x
  exact (w _).left.symm.trans
    ((iff_of_eq (congrArg WeakEq (a.natural k))).trans (w _).right)

lemma fiberwiseLocal_local (X : SplitDiagram (PowerIndex T p) DGCat) (h : FiberwiseLocal T p X) :
    Inverts (transitions T p) X.activeCat := by
  intro x y f hf
  induction hf using transition_cases
  exact h.2 _ _

abbrev pullDiagram (Y : SpatialAlgebra.Diagram (plain U)) :=
  (DecorationDescent.forgetDecoration T p).pullObj Y

lemma pullDiagram_restrictionMap (Y : SpatialAlgebra.Diagram (plain U)) (f : i ⟶ j)
    (x : levelIndex T p i) :
    restrictionMap T p (pullDiagram T p Y) f x = 𝟙 _ :=
  (sameMap Y (transitionArrow_forgetPower T p f x)
    ((DecorationDescent.forgetDecoration T p).active (active_lift _ f x)) (Active.id _)).trans (Y.map_id _)

/-- The two restrictions to rows agree. -/
def restrictIso (Y : SpatialAlgebra.Diagram (plain U)) (i : J) :
    (erase T (p.obj i)).restrictDiagram.obj Y ⟶ piece T p (pullDiagram T p Y) i :=
  let a := 𝟙 ((erase T (p.obj i)).restrictDiagram.obj Y)
  ⟨fun _ => 𝟙 _, a.natural, a.unit, a.split⟩

lemma restrictIso_isLocal (Y : SpatialAlgebra.Diagram (plain U)) (i : J) :
    IsLocal (piece T p (pullDiagram T p Y) i) ↔ IsLocal Y :=
  (isLocal_iff (show WeakEq (restrictIso T p Y i) from fun _ => WeakEq.id _)).symm.trans
    ⟨isLocal_detect _, (erase T _).isLocal_restrictDiagram Y⟩

lemma pullDiagram_fiberwiseLocal (Y : SpatialAlgebra.Diagram (plain U)) (s : IsLocal Y) :
    FiberwiseLocal T p (pullDiagram T p Y) :=
  ⟨fun _ => (restrictIso_isLocal ..).mpr s,
   fun _ _ f x => by rw [pullDiagram_restrictionMap]; exact WeakEq.id _⟩

def present : LocalDiagrams (plain U) ⥤ FullSubcat (FiberwiseLocal T p) :=
  FullSubcat.map _ ((DecorationDescent.forgetDecoration T p).homotopical_pull DGCat)
    (pullDiagram_fiberwiseLocal T p)

abbrev localFiber (X : FullSubcat (FiberwiseLocal T p)) (i : J) : LocalAlgebras T (p.obj i) :=
  ⟨piece T p X.val i, X.prop.1 i⟩

def transition (X : FullSubcat (FiberwiseLocal T p)) (f : i ⟶ j) :
    Link (p.map f) (localFiber T p X i) (localFiber T p X j) :=
  let a := Fold.transition X.val f
  ⟨restrictionMap T p X.val f, a.natural, a.unit, a.split, X.prop.2 f⟩

def toSection : FullSubcat (FiberwiseLocal T p) ⥤ (powerDiagram T).FunctorLift p where
  obj X := {
    obj := localFiber T p X
    map := DecorationDescent.transition T p X
    map_id _ := OverMap.ext fun _ => X.val.map_id _
    map_comp f g := OverMap.ext fun x =>
      let l := active_lift (shift T p) f x
      let r := active_lift (shift T p) g (((shift T p).act f).obj x)
      (sameMap X.val (transitionArrow_comp T p f g x).symm (active_lift _ _ _) (l.comp r)).trans
        (X.val.map_comp l r)
  }
  map a := {
    app i := OverMap.vertical ⟨((strictOnSlots_fiberInclusion (shift T p) i).preservesSlots.pull DGCat).map a.val,
      ((strictOnSlots_fiberInclusion (shift T p) i).preservesSlots.homotopical_pull DGCat) a.prop⟩
    natural f := OverMap.ext fun x => a.val.natural (active_lift (shift T p) f x)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma row_ff : (toSection T p).Full ∧ (toSection T p).Faithful := by
  constructor
  · constructor
    intro X Y f
    let g i := under T (f.app i)
    exact ⟨⟨byRestriction (fun i => (g i).val) (fun _ _ k x =>
      congrArg (fun a => a.app x) (f.natural k)),
      fun x => (g x.base).prop x.fiber⟩, rfl⟩
  · constructor
    intro X Y f g e
    exact FullSubcat.hom_ext (SplitDiagram.Hom.ext (funext fun x =>
      congrArg (fun a => (a.app x.base).app x.fiber) e))

def direct : readAll T p ⟶ present T p ⋙ toSection T p where
  app X := {
    app i := OverMap.vertical ⟨restrictIso T p X.val i, fun _ => WeakEq.id _⟩
    natural f := OverMap.ext fun x =>
      ((id_comp _).trans (pullDiagram_restrictionMap T p X.val f x).symm).trans (id_comp _).symm
  }
  naturality _ _ _ := Displayed.FunctorLift.hom_ext fun _ =>
    OverMap.ext fun _ => (comp_id _).trans (id_comp _).symm

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {J : Type} [SmallCategory J] (T) (p : J ⥤ FiniteNonempty) {i j k : J}

open OAI.CategoryTheory.DG.Grothendieck OAI.CategoryTheory.DG.Grothendieck.Fold

namespace Sections

variable {T p} (s : (powerDiagram T).FunctorLift p)

def printRow (i : J) : SpatialAlgebra.Diagram (level T (p.obj i)) := (s.obj i).val

def cross : Transition (shift T p) (printRow s) :=
  fun f => (s.map f).unwrap.val

lemma cross_id (i : J) (x : levelIndex T p i) : (cross s (𝟙 i)).app x = 𝟙 _ :=
  congrArg (fun a => a.app x) (s.map_id i)

lemma cross_comp (f : i ⟶ j) (g : j ⟶ k) (x : levelIndex T p i) :
    (cross s (f ≫ g)).app x =
      (cross s f).app x ≫ (cross s g).app (((shift T p).act f).obj x) :=
  congrArg (fun a => a.app x) (s.map_comp f g)

lemma law : Law (cross s) where
  id x := by
    change (cross s (𝟙 x.base)).app x.fiber ≫
      (printRow s x.base).map (Active.id _) = _
    erw [cross_id, id_comp, SplitDiagram.map_id]
    rfl
  comp {x y z f g} hf hg := by
    let i := (active_iff _).mp hf
    let j := (active_iff _).mp hg
    let k := (strictTransport (shift T p) g.base).preservesSlots.active i
    change (cross s (f.base ≫ g.base)).app x.fiber ≫
      (printRow s z.base).map (k.comp j) =
        ((cross s f.base).app x.fiber ≫ (printRow s y.base).map i) ≫
        (cross s g.base).app y.fiber ≫ (printRow s z.base).map j
    erw [cross_comp, SplitDiagram.map_comp _ k j, assoc, assoc _ ((printRow s _).map i),
      (cross s g.base).natural_assoc i]
    rfl

def make := glue (cross s) (law s)

lemma make_restrictionMap (f : i ⟶ j) (x : levelIndex T p i) :
    restrictionMap T p (make s) f x = (s.map f).app x :=
  transition_glue_app (law s) f x

def ofSection : FullSubcat (FiberwiseLocal T p) where
  val := make s
  prop :=
    ⟨fun i => (isLocal_iff (WeakEq.iso (restrictionIso (law s) i).hom)).mpr (s.obj i).prop,
     fun _ _ f x => by rw [make_restrictionMap]; exact (s.map f).ok.we x⟩

def repeatIso : (toSection T p).obj (ofSection s) ≅ s where
  hom := {
    app i := OverMap.vertical ⟨(restrictionIso (law s) i).hom, WeakEq.iso _⟩
    natural f := OverMap.ext fun x =>
      ((comp_id _).trans (make_restrictionMap s f x)).trans (id_comp _).symm
  }
  inv := {
    app i := OverMap.vertical ⟨(restrictionIso (law s) i).inv, WeakEq.iso _⟩
    natural f := OverMap.ext fun x =>
      ((comp_id _).trans (make_restrictionMap s f x).symm).trans (id_comp _).symm
  }
  hom_inv_id := Displayed.FunctorLift.hom_ext fun _ => OverMap.ext fun _ => id_comp _
  inv_hom_id := Displayed.FunctorLift.hom_ext fun _ => OverMap.ext fun _ => id_comp _

end Sections

lemma readAll_zigzagEquivalence (h : ZigzagEquivalence (present T p)) :
    ZigzagEquivalence (readAll T p) := by
  have : (toSection T p).IsEquivalence := {
    faithful := (row_ff T p).2
    full := (row_ff T p).1
    essSurj := ⟨fun s => ⟨_, ⟨Sections.repeatIso s⟩⟩⟩
  }
  exact ZigzagEquivalence.of_zigzag (.of_hom (direct T p))
    (h.comp (ZigzagEquivalence.equivalence _))

end

end OAI.Geometry.Skein.DecorationDescent
