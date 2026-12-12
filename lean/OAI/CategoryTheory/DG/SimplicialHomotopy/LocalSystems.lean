import OAI.CategoryTheory.DG.SimplicialHomotopy.SharpMaps

/-!
Restriction along a weak equivalence of nerves induces an equivalence of simplicial local systems.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open MonoidalCategory
open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel
open OAI.AlgebraicTopology.SimplicialSet

attribute [local instance] Over.cartesianMonoidalCategory

variable {B : SmallSSet}

private def overArr (B : SmallSSet) : Over B ⥤ Arrow SmallSSet where
  obj X := Arrow.mk X.hom
  map f := Arrow.homMk f.left (𝟙 _) (by simp)
  map_id _ := rfl
  map_comp _ _ := by ext1; exact rfl; exact (comp_id _).symm

/-- Fibration replacement over B. -/
def replaceOver (B : SmallSSet) : Over B ⥤ Over B :=
  Over.lift _ (whiskerLeft (overArr B) fibrationFactor.p)

def toReplaceOver (B : SmallSSet) : 𝟭 _ ⟶ replaceOver B where
  app X := Over.homMk (fibrationFactor.i.app ((overArr B).obj X))
    (congr_app fibrationFactor.fac _)
  naturality _ _ f := Over.OverMorphism.ext (fibrationFactor.i.naturality ((overArr B).map f))

theorem toReplaceOver_weakEq (E : Over B) : WeakEq ((toReplaceOver B).app E).left :=
  (fibrationFactor.hi _).2

theorem replaceOver_weakEq {E E' : Over B} {f : E ⟶ E'} (h : WeakEq f.left) :
    WeakEq ((replaceOver B).map f).left := by
  apply (toReplaceOver_weakEq E).right.mp
  rw [← Over.comp_left, ← NatTrans.naturality, Over.comp_left]
  exact h.comp (toReplaceOver_weakEq E')

theorem replaceOver_sharpMap (E : Over B) : SharpMap ((replaceOver B).obj E).hom :=
  @SharpMap.fibration _ _ _ ⟨fibrationFactor.hp _⟩

def stringsOver (J : Type) [SmallCategory J] : J ⥤ Over (nerve J) :=
  Over.lift _ (stringsTotal J)

/-- Pullback along the strings. -/
def fibersRaw (J : Type) [SmallCategory J] : Over (nerve J) ⥤ J ⥤ SmallSSet :=
  curriedTensor _ ⋙
    (whiskeringLeft _ _ _).obj (stringsOver J) ⋙
    (whiskeringRight _ _ _).obj (Over.forget _)

theorem weakEq_to_string {T : SmallSSet} {j : J} (f : T ⟶ (strings J).obj j)
    (h : WeakEq (terminal.from T)) : WeakEq f := by
  apply (WeakEq.left (g := terminal.from _) (stringsPoint_weakEq J j)).mp
  rw [terminal.comp_from]
  exact h

theorem fibersRaw_local {E : Over (nerve J)} (h : SharpMap E.hom) :
    Inverts ⊤ ((fibersRaw J).obj E) :=
  fun i _ f _ =>
    (sharpMap_iff _).mp h ((stringsOver J).map f)
      (weakEq_to_string _ (stringsPoint_weakEq J i))

/-- Derived fibers as local system. -/
def fibers (J : Type) [SmallCategory J] : Over (nerve J) ⥤ J ⥤ SmallSSet :=
  replaceOver _ ⋙ fibersRaw J

theorem fibers_weakEq {E E' : Over (nerve J)} {f : E ⟶ E'} (h : WeakEq f.left) :
    WeakEq ((fibers J).map f) :=
  fun j => (replaceOver_sharpMap E).overWeakEq (replaceOver_sharpMap E') (replaceOver_weakEq h)
    ((stringsOver J).obj j)

variable (u : I ⥤ J) {X X' : I ⥤ SmallSSet}

def barAlong : (I ⥤ SmallSSet) ⥤ Over (nerve J) :=
  barOver I ⋙ Over.map (nerveMap u)

/-- Extend as local system using total spaces. -/
def localExtend : (I ⥤ SmallSSet) ⥤ J ⥤ SmallSSet :=
  barAlong u ⋙ fibers J

theorem localExtend_homotopical : Homotopical (localExtend u) :=
  fun _ _ _ h => fibers_weakEq (homotopical_bar I h)

theorem localExtend_local (X : I ⥤ SmallSSet) :
    Inverts ⊤ ((localExtend u).obj X) :=
  fibersRaw_local (replaceOver_sharpMap _)

namespace FibersRaw

variable (E : Over (nerve J))

def fst : (fibersRaw J).obj E ⟶ (const J).obj E.left where
  app j := pullback.fst E.hom ((stringsOver J).obj j).hom
  naturality _ _ f :=
    (Over.whiskerLeft_left_fst ((stringsOver J).map f)).trans (comp_id _).symm

def snd : (fibersRaw J).obj E ⟶ strings J where
  app j := pullback.snd E.hom ((stringsOver J).obj j).hom
  naturality _ _ f := Over.whiskerLeft_left_snd ((stringsOver J).map f)

theorem square (j : J) :
    IsPullback ((fst E).app j) ((snd E).app j) E.hom ((stringsTotal J).app j) :=
  .of_hasPullback ..

theorem squareRes :
    IsPullback (whiskerLeft u (fst E)) (whiskerLeft u (snd E))
      ((const I).map E.hom) (whiskerLeft u (stringsTotal J)) :=
  .of_forall_isPullback_app fun _ => square _ _

variable {E} {E' : Over (nerve J)}

theorem fst_map (f : E ⟶ E') :
    whiskerLeft u ((fibersRaw J).map f) ≫ whiskerLeft u (fst E') =
      whiskerLeft u (fst E) ≫ (const I).map f.left :=
  NatTrans.ext (funext fun i => Over.whiskerRight_left_fst (R := (stringsOver J).obj (u.obj i)) f)

theorem snd_map (f : E ⟶ E') :
    whiskerLeft u ((fibersRaw J).map f) ≫ whiskerLeft u (snd E') =
      whiskerLeft u (snd E) :=
  NatTrans.ext (funext fun i => Over.whiskerRight_left_snd (R := (stringsOver J).obj (u.obj i)) f)

end FibersRaw

def barStringsForget (X : I ⥤ SmallSSet) : barStrings X ⟶ strings I where
  app i := {
    app := fun n => ↾fun s =>
      s ⋙ CostructuredArrow.toOver (Functor.Elements.π (HomotopyColimit.level X n)) i
    naturality := fun _ _ _ => rfl
  }
  naturality _ _ _ := rfl

theorem barStringsForget_open (X : I ⥤ SmallSSet) (i : I) :
    barSection X i ≫ (barStringsForget X).app i =
      terminal.from _ ≫ nervePt (Over.mk (𝟙 i)) := rfl

namespace LocalExtend

open FibersRaw

private abbrev A (X : I ⥤ SmallSSet) := (barAlong u).obj X

private abbrev k (X : I ⥤ SmallSSet) := (toReplaceOver _).app (A u X)

private abbrev F (X : I ⥤ SmallSSet) := (replaceOver _).obj (A u X)

def lift (X : I ⥤ SmallSSet) :
    barStrings X ⟶ u ⋙ (fibersRaw J).obj (F u X) :=
  (squareRes u (F u X)).lift
    (barTotal X ≫ (const I).map (k u X).left)
    (barStringsForget X ≫ stringsMap u)
    (by rw [assoc, ← map_comp, Over.w]; rfl)

theorem lift_fst (X : I ⥤ SmallSSet) : lift u X ≫ whiskerLeft u (fst (F u X)) =
    barTotal X ≫ (const I).map (k u X).left :=
  IsPullback.lift_fst ..

theorem lift_snd (X : I ⥤ SmallSSet) : lift u X ≫ whiskerLeft u (snd (F u X)) =
    barStringsForget X ≫ stringsMap u :=
  IsPullback.lift_snd ..

theorem lift_natural (f : X ⟶ X') :
    barStringMap f ≫ lift u X' =
      lift u X ≫ whiskerLeft u ((localExtend u).map f) := by
  let g := (barAlong u).map f
  let G := (replaceOver _).map g
  have eqn : (k u X).left ≫ G.left = HomotopyColimit.map f ≫ (k u X').left :=
    congrArg (Over.forget _).map ((toReplaceOver _).naturality g).symm
  change _ = lift u X ≫ whiskerLeft u ((fibersRaw J).map G)
  apply (squareRes u (F u X')).hom_ext
  · rw [assoc, assoc, lift_fst, fst_map, ← assoc (lift u X), lift_fst, assoc (barTotal X),
      ← map_comp, eqn, (const I).map_comp, ← assoc (barTotal X), barTotal_natural, assoc]
  · rw [assoc, assoc, lift_snd, snd_map, lift_snd]
    rfl

theorem lift_weakEq (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ X) :
    WeakEq (lift u X) := by
  intro i
  have hw : WeakEq ((barAugmentation X).app i) := barAugmentation_weakEq X i
  have ho : WeakEq (barSection X i) := hw.left.mp (by rw [barSection_augmentation]; exact WeakEq.id _)
  apply ho.right.mp
  let t := nervePt (Over.mk (𝟙 i)) ≫ (stringsMap u).app i
  have wt : WeakEq t := weakEq_to_string _ (by
    rw [show terminal.from (⊤_ SmallSSet) = 𝟙 _ from terminal.hom_ext _ _]; exact WeakEq.id _)
  refine SharpMap.cube (barBase_sharpMap h) (replaceOver_sharpMap (A u X))
    (barBase_fiber X i) (square (F u X) (u.obj i))
    (k u X).left t (nerveMap u) (Over.w _) rfl _ ?_ ?_
    (toReplaceOver_weakEq _) wt hu
  · have e := congr_app (lift_fst u X) i
    rw [NatTrans.comp_app, whiskerLeft_app, NatTrans.comp_app] at e
    rw [assoc, e, ← assoc]
    rfl
  · have e := congr_app (lift_snd u X) i
    rw [NatTrans.comp_app, whiskerLeft_app, NatTrans.comp_app] at e
    rw [assoc, e, ← assoc, barStringsForget_open, assoc]

local instance (X : I ⥤ SmallSSet) : IsIso (ho (barAugmentation X)) := (barAugmentation_weakEq X).isIso

def leg (X : I ⥤ SmallSSet) : DerivedHom X (u ⋙ (localExtend u).obj X) :=
  inv (ho (barAugmentation X)) ≫ ho (lift u X)

theorem leg_iso (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ X) : IsIso (leg u X) := by
  have := (lift_weakEq u hu h).isIso
  unfold leg
  infer_instance

theorem leg_natural (f : DerivedHom X X') :
    f ≫ leg u X' = leg u X ≫ res u ((localExtend_homotopical u).map f) :=
  HoAction.natural .refl ((localExtend_homotopical u).hoAction.trans (res u)) (leg u) (by
    intro A B g
    rw [HoAction.refl_apply, HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
        res_ho]
    unfold leg
    erw [← cancel_epi (ho (barAugmentation A)), ← assoc, ← assoc _ (_ ≫ _), IsIso.hom_inv_id_assoc,
      ← ho_comp, barAugmentation_natural, ho_comp, assoc, IsIso.hom_inv_id_assoc, ← ho_comp,
      lift_natural, ho_comp]) f

theorem injective (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ X') :
    Function.Injective (fun f : DerivedHom X X' => (localExtend_homotopical u).map f) := by
  have := leg_iso u hu h
  intro f g e
  dsimp only at e
  rw [← cancel_mono (leg u X'), leg_natural, leg_natural, e]

theorem self_full (hx : Inverts ⊤ X) (hy : Inverts ⊤ X') :
    Function.Surjective (fun f : DerivedHom X X' => (localExtend_homotopical (𝟭 I)).map f) := by
  have w : WeakEq (nerveMap (𝟭 I)) := WeakEq.id _
  have := leg_iso (𝟭 I) w hx
  have := leg_iso (𝟭 I) w hy
  intro g
  refine ⟨leg (𝟭 I) X ≫ g ≫ inv (leg (𝟭 I) X'), ?_⟩
  dsimp only
  erw [← res_id ((localExtend_homotopical _).map _), ← cancel_epi (leg (𝟭 I) X),
    ← leg_natural, assoc, assoc g, IsIso.inv_hom_id, comp_id]

variable {Y Y' : J ⥤ SmallSSet}

private def compareBar (Y : J ⥤ SmallSSet) :
    (barAlong u).obj (u ⋙ Y) ⟶ (barAlong (𝟭 J)).obj Y :=
  Over.homMk (HomotopyColimit.reindex u Y) rfl

def compareToId (Y : J ⥤ SmallSSet) :
    DerivedHom ((localExtend u).obj (u ⋙ Y)) ((localExtend (𝟭 J)).obj Y) :=
  ho ((fibers J).map (compareBar u Y))

theorem compare_iso (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ Y) :
    IsIso (compareToId u Y) :=
  (fibers_weakEq (f := compareBar u Y) (barBase_map_weakEq u hu h)).isIso

theorem compare_natural (f : DerivedHom Y Y') :
    (localExtend_homotopical u).map (res u f) ≫ compareToId u Y' =
      compareToId u Y ≫ (localExtend_homotopical (𝟭 J)).map f :=
  HoAction.natural ((res u).trans (localExtend_homotopical u).hoAction)
    (localExtend_homotopical (𝟭 J)).hoAction (compareToId u) (by
      intro _ _ g
      rw [HoAction.trans_apply, res_ho, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
        Homotopical.map_ho, Homotopical.map_ho, compareToId, compareToId, ← ho_comp, ← ho_comp]
      unfold localExtend
      rw [Functor.comp_map, Functor.comp_map, ← map_comp, ← map_comp]
      rfl) f

theorem restriction (hu : WeakEq (nerveMap u)) (h : Inverts ⊤ Y) (h' : Inverts ⊤ Y') :
    Function.Bijective (fun f : DerivedHom Y Y' => res u f) := by
  have := compare_iso u hu h
  have := compare_iso u hu h'
  constructor
  · intro f g e
    dsimp only at e
    apply injective (𝟭 J) (WeakEq.id _) h'
    dsimp only
    rw [← cancel_epi (compareToId u Y), ← compare_natural, ← compare_natural, e]
  · intro g
    obtain ⟨f, w⟩ := self_full h h'
      (inv (compareToId u Y) ≫ (localExtend_homotopical u).map g ≫ compareToId u Y')
    dsimp only at w
    refine ⟨f, injective u hu (X' := u ⋙ Y') (fun _ _ i _ => h' (u.map i) trivial) ?_⟩
    dsimp only
    rw [← cancel_mono (compareToId u Y'), compare_natural, w, IsIso.hom_inv_id_assoc]

end LocalExtend

instance : LocalSystems where
  ff hu _ _ h h' := LocalExtend.restriction _ hu h h'
  ess_surj {_I _J} _ _ {u} hu {X} h :=
    ⟨_, LocalExtend.leg u X, localExtend_local u X, LocalExtend.leg_iso u hu h⟩

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG
