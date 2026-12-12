import OAI.CategoryTheory.DG.ArrowLifts
import OAI.CategoryTheory.DG.DKPresentation
import OAI.CategoryTheory.DG.SmallModelFamily

/-!
Pointed DK equivalences transport the candidate presentations assigned to marked slots.
-/

/-! Using a fixed supply of DG model categories. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DiagramLifting DKPresentation
variable {P : SmallModelFamily} {X Y : MarkedDG}

structure Candidate (P : SmallModelFamily) (X : MarkedDG) where
  item : P.WeakTarget X

def presentationOfCandidate (s : P.WeakTarget X) : DKPresentation :=
  ⟨X, s.model, s.targetLeg, s.dk⟩

def candidates (P : SmallModelFamily) (X : MarkedDG) : Candidates markedFunctor X where
  Index := Candidate P X
  val s := presentationOfCandidate s.item
  compare _ := 𝟙 X

def inModelFamily (P : SmallModelFamily) (V : DKPresentation) : Prop := V.strict ∈ Set.range P.model

variable {V : DKPresentation}

lemma candidates_inModelFamily (s : (candidates P X).Index) :
    inModelFamily P ((candidates P X).val s) :=
  ⟨s.item.slot, rfl⟩

lemma backward (v : inModelFamily P V) (k : X ⟶ V.marked) (d : DKEquivalence k) :
    ∃ (t : (candidates P X).Index) (f : (candidates P X).val t ⟶ V),
      f.marked = k ∧ IsIso f.strict := by
  obtain ⟨Y, B, j, g⟩ := V
  obtain ⟨s, e⟩ := v
  change P.model s = B at e
  subst B
  obtain ⟨c, e⟩ := P.arrow_surjective (k ≫ j)
  change P.arrow c = _ at e
  let t : (candidates P X).Index := ⟨⟨s, c, e.symm ▸ d.comp g⟩⟩
  have w : P.arrow c ≫ strict (𝟙 _) = k ≫ j := by
    rw [strict_id, comp_id, e]
  exact ⟨t, DKPresentation.arrow k (𝟙 _) 1 (comparison_one.mpr w), arrow_marked ..,
    inferInstanceAs (IsIso (𝟙 (P.model s)))⟩

lemma forward (v : inModelFamily P V) (k : V.marked ⟶ Y) (d : DKEquivalence k) :
    ∃ (t : (candidates P Y).Index) (f : V ⟶ (candidates P Y).val t),
      f.marked = k ∧ IsIso f.strict := by
  obtain ⟨X, B, j, g⟩ := V
  obtain ⟨s, e⟩ := v
  change P.model s = B at e
  subst B
  obtain ⟨a, p, w⟩ := d.factor j
  obtain ⟨c, rfl⟩ := P.arrow_surjective a
  let t : (candidates P Y).Index := ⟨⟨s, c, d.of_comp_right (w.dk g)⟩⟩
  have h : MarkedDG.Comparison (j ≫ strict (𝟙 _)) (k ≫ P.arrow c) p := by
    rw [strict_id, comp_id]; exact w
  exact ⟨t, DKPresentation.arrow k (𝟙 _) p h, arrow_marked ..,
    inferInstanceAs (IsIso (𝟙 (P.model s)))⟩

lemma candidates_arr {s t : (candidates P X).Index} (f : (candidates P X).val s ⟶
      (candidates P X).val t) :
    (candidates P X).compare s ≫ markedFunctor.map f = (candidates P X).compare t ↔ f.marked =
      𝟙 X := by
  change 𝟙 X ≫ f.marked = 𝟙 X ↔ _
  rw [id_comp]

lemma candidates_point (p : 𝟙_ MarkedDG ⟶ X) (t : (candidates P X).Index)
    (f : 𝟙_ DKPresentation ⟶ (candidates P X).val t) :
    p ≫ (candidates P X).compare t = LaxMonoidal.ε markedFunctor ≫ markedFunctor.map f ↔ f.marked =
      p := by
  change p ≫ 𝟙 X = 𝟙 _ ≫ f.marked ↔ _
  rw [id_comp, comp_id, eq_comm]

variable {p q : Prop} {x : p → (𝟙_ MarkedDG ⟶ X)} {y : q → (𝟙_ MarkedDG ⟶ Y)}

abbrev PointedCandidates (P : SmallModelFamily) (x : p → (𝟙_ MarkedDG ⟶ X)) :=
  LiftedPoint (candidates P X) x

def forgetPoint : PointedCandidates P x ⥤ DKPresentation where
  obj t := (candidates P X).val t.index
  map f := f.indexMap.map
  map_id _ := rfl
  map_comp _ _ := rfl

lemma forgetPoint_lo {s t : PointedCandidates P x} (f : s ⟶ t) :
    (forgetPoint.map f).marked = 𝟙 X :=
  (candidates_arr f.indexMap.map).mp f.indexMap.comm

lemma forgetPoint_point (s : PointedCandidates P x) (hp : p) :
    (s.point hp).marked = x hp :=
  (candidates_point _ _ _).mp (s.comm hp)

structure PointedDK (x : p → (𝟙_ MarkedDG ⟶ X)) (y : q → (𝟙_ MarkedDG ⟶ Y)) where
  k : X ⟶ Y
  dk : DKEquivalence k
  hp : p
  hq : q
  sq : x hp ≫ k = y hq

namespace PointedDK

variable (r : PointedDK x y)

structure Transport (s : PointedCandidates P x) (t : PointedCandidates P y) where
  map : forgetPoint.obj s ⟶ forgetPoint.obj t
  lo : map.marked = r.k
  point : s.point r.hp ≫ map = t.point r.hq
  iso : IsIso map.strict

lemma src (t : PointedCandidates P y) :
    ∃ s : PointedCandidates P x, Nonempty (r.Transport s t) := by
  obtain ⟨a, f, e, i⟩ := backward (candidates_inModelFamily t.index) r.k r.dk
  have w : x r.hp ≫ markedFunctor.map f = markedFunctor.map (t.point r.hq) := by
    change x r.hp ≫ f.marked = (t.point r.hq).marked
    erw [e, r.sq]
    exact (forgetPoint_point _ _).symm
  obtain ⟨g, l, h⟩ := (cart f i (t.point r.hq) (x r.hp) w).exists
  exact ⟨⟨a, fun _ => g, fun _ => (candidates_point ..).mpr l⟩, ⟨⟨f, e, h, i⟩⟩⟩

lemma tgt (s : PointedCandidates P x) :
    ∃ t : PointedCandidates P y, Nonempty (r.Transport s t) := by
  obtain ⟨b, f, e, i⟩ := forward (candidates_inModelFamily s.index) r.k r.dk
  exact ⟨⟨b, fun _ => s.point r.hp ≫ f, fun _ => (candidates_point ..).mpr (by
    erw [DKPresentation.marked_comp, e, forgetPoint_point, r.sq])⟩, ⟨⟨f, e, rfl, i⟩⟩⟩

variable {r} {s s' : PointedCandidates P x} {t t' : PointedCandidates P y}

lemma Transport.inject (c : r.Transport s t) {f g : s' ⟶ s}
    (h : forgetPoint.map f ≫ c.map = forgetPoint.map g ≫ c.map) : f = g :=
  LiftedPoint.ext ((cart _ c.iso).ext
    ((forgetPoint_lo f).trans (forgetPoint_lo g).symm) h)

lemma Transport.inj (c : r.Transport s t) {f g : t ⟶ t'}
    (h : c.map ≫ forgetPoint.map f = c.map ≫ forgetPoint.map g) : f = g :=
  LiftedPoint.ext ((co _ c.iso).ext
    ((forgetPoint_lo f).trans (forgetPoint_lo g).symm) h)

/-- Factor any map to t over k. -/
lemma Transport.factor (c : r.Transport s t) (f : forgetPoint.obj s' ⟶ forgetPoint.obj t)
    (e : f.marked = r.k) (p : s'.point r.hp ≫ f = t.point r.hq) :
    ∃ g : s' ⟶ s, forgetPoint.map g ≫ c.map = f := by
  obtain ⟨g, l, h⟩ := (cart _ c.iso f (𝟙 X) ((id_comp _).trans (c.lo.trans e.symm))).exists
  change g.marked = 𝟙 X at l
  have w : s'.point r.hp ≫ g = s.point r.hp := by
    apply (cart _ c.iso).ext
    · change _ = (s.point r.hp).marked
      rw [forgetPoint_point]
      exact (DKPresentation.marked_comp ..).trans (by erw [l, forgetPoint_point, comp_id])
    · erw [assoc, h, p, c.point]
  exact ⟨⟨⟨g, (candidates_arr _).mpr l⟩, fun _ => w⟩, h⟩

lemma Transport.back (c : r.Transport s t) (d : r.Transport s' t') (f : t ⟶ t') :
    ∃ g : s ⟶ s', forgetPoint.map g ≫ d.map = c.map ≫ forgetPoint.map f :=
  d.factor _ (by erw [DKPresentation.marked_comp, c.lo, forgetPoint_lo, comp_id])
    (by erw [← assoc, c.point]; exact f.comm _)

lemma Transport.again (c : r.Transport s t) (d : r.Transport s' t') (g : s ⟶ s') :
    ∃ f : t ⟶ t', forgetPoint.map g ≫ d.map = c.map ≫ forgetPoint.map f := by
  have e : c.map.marked ≫ 𝟙 Y = (forgetPoint.map g ≫ d.map).marked := by
    erw [comp_id, c.lo, DKPresentation.marked_comp, forgetPoint_lo, d.lo, id_comp]
  obtain ⟨f, l, h⟩ := (co _ c.iso (forgetPoint.map g ≫ d.map) (𝟙 Y) e).exists
  have w : t.point r.hq ≫ f = t'.point r.hq := by
    have a : s.point r.hp ≫ forgetPoint.map g = s'.point r.hp := g.comm _
    erw [← c.point, assoc, h, ← assoc, a, d.point]
  exact ⟨⟨⟨f, (candidates_arr _).mpr l⟩, fun _ => w⟩, h.symm⟩

variable (r)

def source (t : PointedCandidates P y) : PointedCandidates P x :=
  (r.src t).choose

def transport (t : PointedCandidates P y) : r.Transport (r.source t) t :=
  (r.src t).choose_spec.some

def step (f : t ⟶ t') : r.source t ⟶ r.source t' :=
  ((r.transport t).back (r.transport t') f).choose

lemma step_eq (f : t ⟶ t') :
    forgetPoint.map (r.step f) ≫ (r.transport t').map = (r.transport t).map ≫ forgetPoint.map f :=
  ((r.transport t).back (r.transport t') f).choose_spec

def transportFunctor : PointedCandidates P y ⥤ PointedCandidates P x where
  obj := r.source
  map := r.step
  map_id t := (r.transport t).inject (by simp [r.step_eq])
  map_comp {t t' t''} f g := (r.transport t'').inject (by
    rw [r.step_eq, forgetPoint.map_comp, forgetPoint.map_comp, assoc, r.step_eq, ← assoc,
      ← assoc, r.step_eq])

private lemma factor {s : PointedCandidates P x} {t : PointedCandidates P y}
    {s' : PointedCandidates P x}
    (c : r.Transport s t) (d : r.Transport s' t) :
    ∃ g : s ⟶ s', forgetPoint.map g ≫ d.map = c.map :=
  d.factor c.map c.lo c.point

lemma iso_of {s s' : PointedCandidates P x} {t : PointedCandidates P y}
    (c : r.Transport s t) (d : r.Transport s' t) : Nonempty (s ≅ s') := by
  obtain ⟨f, a⟩ := r.factor c d
  obtain ⟨g, b⟩ := r.factor d c
  exact ⟨⟨f, g,
    c.inject (by rw [forgetPoint.map_comp, assoc, b, a, forgetPoint.map_id, id_comp]),
    d.inject (by rw [forgetPoint.map_comp,assoc,a,b,forgetPoint.map_id,id_comp])⟩⟩

instance : (r.transportFunctor (P := P)).IsEquivalence where
  faithful := ⟨fun {t t' f g} e => (r.transport t).inj (by
    change r.step f = r.step g at e
    rw [← step_eq, ← step_eq, e])⟩
  full := ⟨fun {t t'} g => by
    obtain ⟨f, h⟩ := (r.transport t).again (r.transport t') g
    exact ⟨f, (r.transport t').inject ((r.step_eq f).trans h.symm)⟩⟩
  essSurj := ⟨fun s => by
    obtain ⟨t, ⟨c⟩⟩ := r.tgt s
    exact ⟨t, r.iso_of (r.transport t) c⟩⟩

theorem transportFamily {I : Type} [SmallCategory I] (F : I ⥤ PointedCandidates P x)
    (G : I ⥤ PointedCandidates P y)
    (a : F ⋙ forgetPoint ⟶ G ⋙ forgetPoint)
    (e : ∀ i, (a.app i).marked = r.k)
    (p : ∀ i, (F.obj i).point r.hp ≫ a.app i = (G.obj i).point r.hq) :
    Nonempty (F ⟶ G ⋙ r.transportFunctor) := by
  choose f h using fun i => (r.transport _).factor (a.app i) (e i) (p i)
  refine ⟨⟨f, fun i j u => (r.transport (G.obj j)).inject ?_⟩⟩
  change forgetPoint.map (F.map u ≫ f j) ≫ _ =
    forgetPoint.map (f i ≫ r.step (G.map u)) ≫ _
  rw [forgetPoint.map_comp, forgetPoint.map_comp, assoc, h, assoc, r.step_eq, ← assoc, h]
  exact a.naturality u

end PointedDK

variable {J : Type} [SmallCategory J] {s : MarkedSlots J} {A : MarkedDiagram s MarkedDG}

def modelLift (P : SmallModelFamily) (A : MarkedDiagram s MarkedDG) :
    DiagramLifting markedFunctor A where
  choices _ _ := candidates P _

theorem isIso_modelLift_displayMap (P : SmallModelFamily) {A : MarkedDiagram s MarkedDG} (h : A.Strong) :
    IsIso (modelLift P A).displayMap := by
  let B := modelLift P A
  refine (MarkedDiagram.isIso_iff (show (A.pull B.projection).Strong from fun _ => h _)
    (B.liftedDiagram.strong_post markedFunctor B.liftedDiagram_strong) _).mpr fun x i => ?_
  rw [displayMap_singletonMap]
  exact inferInstanceAs (IsIso (𝟙 ((A.pointedDiagram x.base).factor i)))

theorem iso_den (a : A.Strong) {x : J}
    (u : (modelLift P A).LiftFamily x) (t : Set (s.Cell x)) :
    IsIso ((modelLift P A).comparisonMap u t) :=
  let B := modelLift P A
  have : IsIso B.displayMap := isIso_modelLift_displayMap P a
  let X := MarkedDiagram.realize MarkedDG (s.pull B.projection) ⋙ SplitDiagram.forget _ MarkedDG
  let y : ActiveCat (SlotSubset (s.pull B.projection)) := ⟨⟨⟨x, u⟩, t⟩⟩
  inferInstanceAs (IsIso ((X.map B.displayMap).app y))

open Displayed Displayed.ArrowLifts

theorem transportOfUnary (P : SmallModelFamily) {x y : J} {f : x ⟶ y}
    {i : s.Cell x} {j : s.Cell y} (hi : i ∈ s.mark x) (hj : j ∈ s.mark y)
    {k : (A.pointedDiagram x).factor i ⟶ (A.pointedDiagram y).factor j}
    (w : (A.map f).UnaryComponent i j k) (d : DKEquivalence k) :
    (modelLift P A).SlotTransport f i j := by
  let B := modelLift P A
  let F : B.displayed.ArrowLifts f ⥤ PointedCandidates P ((A.pointedDiagram x).point i) :=
    source _ _ ⋙ B.observe x i
  let G : B.displayed.ArrowLifts f ⥤ PointedCandidates P ((A.pointedDiagram y).point j) :=
    target _ _ ⋙ B.observe y j
  let a : F ⋙ forgetPoint ⟶ G ⋙ forgetPoint :=
    ⟨fun t => t.liftFrom.step.trace w, fun _ _ m => (DiagramLifting.trace_natural w m).symm⟩

  let r : PointedDK ((A.pointedDiagram x).point i) ((A.pointedDiagram y).point j) :=
    ⟨k, d, hi, hj, w.point hi hj⟩
  exact ⟨r.transportFunctor, inferInstanceAs (r.transportFunctor (P := P)).IsEquivalence,
    r.transportFamily F G a (fun t =>
      (id_comp _).symm.trans ((t.liftFrom.step.trace_compare w).symm.trans (comp_id k)))
      (fun t => t.liftFrom.step.trace_point w hi hj)⟩

theorem slotTransport (P : SmallModelFamily) {x y : J} {f : x ⟶ y}
    {i : s.Cell x} {j : s.Cell y} (hi : i ∈ s.mark x) (hj : j ∈ s.mark y)
    (w : ((A.map f).op j).support = {i})
    (d : DKEquivalence ((A.map f).op j).map) :
    (modelLift P A).SlotTransport f i j := by
  apply transportOfUnary P hi hj ((A.map f).unaryComponent_spec w)
  refine (dk_of_iso _).comp ?_
  unfold SupportedMap.atSupport
  exact (dk_of_iso _).comp d

end LiftComparison

end

end OAI.CategoryTheory.DG

/-! ## `Factorization` decomposition -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DiagramLifting DKPresentation
variable {P : SmallModelFamily} {X Y : MarkedDG}

variable {V W : DKPresentation}

structure LiftFactorization (P : SmallModelFamily) (k : V.marked ⟶ Y) where
  t : (candidates P Y).Index
  m : V ⟶ (candidates P Y).val t
  eq : m.marked = k

namespace LiftFactorization
variable {k : V.marked ⟶ Y}

@[ext]
structure Hom (r s : LiftFactorization P k) where
  i : r.t ⟶ s.t
  sq : r.m ≫ i.map = s.m

instance : SmallCategory (LiftFactorization P k) where
  Hom := LiftFactorization.Hom
  id _ := ⟨𝟙 _, comp_id _⟩
  comp f g := ⟨f.i ≫ g.i, (Category.assoc _ f.i.map g.i.map).symm.trans (by rw [f.sq, g.sq])⟩
  id_comp f := Hom.ext (id_comp _)
  comp_id f := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..)

variable (P) in
def factorizationEquiv (k : V.marked ⟶ Y) (a : X ⟶ Y) (d : X ⟶ V.marked)
    [IsIso d] (e : d ≫ k = a) :
    Factorization (candidates P Y) a d ≌ LiftFactorization P k where
  functor := {
    obj r := ⟨r.index, r.lift, (cancel_epi d).mp
      (r.comm.symm.trans ((comp_id _).trans e.symm))⟩
    map f := ⟨f.indexMap, f.comm⟩
  }
  inverse := {
    obj r := ⟨r.t, r.m,
      (comp_id _).trans (e.symm.trans (congrArg (d ≫ ·) r.eq.symm))⟩
    map f := ⟨f.i, f.sq⟩
  }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := id_comp _

variable (P) in
def pre (k : V.marked ⟶ Y) (f : W ⟶ V) :
    LiftFactorization P k ⥤ LiftFactorization P (f.marked ≫ k) where
  obj r := ⟨r.t, f ≫ r.m, by rw [DKPresentation.marked_comp, r.eq]⟩
  map h := ⟨h.i, (Category.assoc f _ h.i.map).trans (by rw [h.sq])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : W ⟶ V) [i : IsIso f.strict] : (pre P k f).IsEquivalence where
  faithful := ⟨fun e => Hom.ext (congrArg (fun h => h.i) e)⟩
  full := ⟨fun {r s} h => by
    let k' : r.t ⟶ s.t := h.i
    refine ⟨⟨k', (co f i).ext ?_ ((Category.assoc f _ _).symm.trans h.sq)⟩, rfl⟩
    change (r.m ≫ k'.map).marked = s.m.marked
    exact (DKPresentation.marked_comp ..).trans
      ((congrArg₂ CategoryStruct.comp r.eq ((candidates_arr _).mp k'.comm)).trans
        ((comp_id _).trans s.eq.symm))⟩
  essSurj := ⟨by
    rintro ⟨t, h, e⟩
    obtain ⟨g, eq, rfl⟩ := (co f i h k e.symm).exists
    exact ⟨⟨t, g, eq⟩, ⟨Iso.refl _⟩⟩⟩

end LiftFactorization

def mapCandidate {s t : (candidates P Y).Index} (f : s ⟶ t) : s.item ⟶ t.item where
  map := f.map.strict
  tag := f.map.arrowUnit
  via := by
    have w := f.map.comparison
    erw [(candidates_arr _).mp f.comm, id_comp] at w
    exact w

def candidateFunctor (P : SmallModelFamily) (Y : MarkedDG) :
    (candidates P Y).Index ⥤ P.WeakTarget Y where
  obj t := t.item
  map := mapCandidate
  map_id _ := SmallModelFamily.WeakTarget.Hom.ext rfl (fun _ => rfl)
  map_comp f g := SmallModelFamily.WeakTarget.Hom.ext rfl (fun y => by
    change (f.map ≫ g.map).arrowUnit y =
      (strict g.map.strict).arrowUnit (f.map.arrowUnit y) * g.map.arrowUnit y
    rw [DKPresentation.comp_arrowUnit, (candidates_arr _).mp f.comm]
    rfl)

instance : (candidateFunctor P Y).IsEquivalence where
  faithful := ⟨fun {s t f g} e => Candidates.Arr.ext <| DKPresentation.ext
    (((candidates_arr _).mp f.comm).trans ((candidates_arr _).mp g.comm).symm)
    (congrArg (fun k => k.map) e) (fun y => congrArg (fun k => k.tag y) e)⟩
  full := ⟨fun {s t} g =>
    ⟨⟨DKPresentation.arrow (𝟙 Y) g.map g.tag (by erw [id_comp]; exact g.via),
      (candidates_arr _).mpr (arrow_marked ..)⟩, rfl⟩⟩
  essSurj := ⟨fun s => ⟨⟨s⟩, ⟨Iso.refl _⟩⟩⟩

/-- `DKPresentation` with trivial low comparison. -/
def identityPresentation (X : MarkedDG) : DKPresentation :=
  ⟨X, X.dgCat, 𝟙 X, dk_of_iso _⟩

namespace LiftFactorization
variable {a : X ⟶ Y}

abbrev Simple (P : SmallModelFamily) (a : X ⟶ Y) :=
  LiftFactorization P (V := identityPresentation X) a

def roof (s : Simple P a) : P.LabelledRoof a where
  weakTarget := s.t.item
  sourceLeg := s.m.strict
  comparison := s.m.arrowUnit
  via := by
    have w := s.m.comparison
    have e : (identityPresentation X).inclusion = 𝟙 X := rfl
    erw [s.eq, e, id_comp] at w
    exact w

def send (P : SmallModelFamily) (a : X ⟶ Y) : Simple P a ⥤ P.LabelledRoof a where
  obj := roof
  map {s t} f := {
    right := mapCandidate f.i
    source_comm := congrArg DKPresentation.Hom.strict f.sq
    comparison_comm := fun x => by
      have w : (s.m ≫ f.i.map).arrowUnit x = t.m.arrowUnit x := by rw [f.sq]
      rw [DKPresentation.comp_arrowUnit, s.eq] at w
      exact w
  }
  map_id s := SmallModelFamily.LabelledRoof.Hom.ext ((candidateFunctor P Y).map_id s.t)
  map_comp f g := SmallModelFamily.LabelledRoof.Hom.ext ((candidateFunctor P Y).map_comp f.i g.i)

lemma back {s t : Simple P a} (f : s.t ⟶ t.t)
    (g : s.m.strict ≫ f.map.strict = t.m.strict)
    (p : ∀ x, (strict f.map.strict).arrowUnit (s.m.arrowUnit x) * f.map.arrowUnit (a.obj x) =
        t.m.arrowUnit x) :
    s.m ≫ f.map = t.m := by
  refine DKPresentation.ext ?_ g (fun x => ?_)
  · erw [DKPresentation.marked_comp, s.eq, t.eq, (candidates_arr _).mp f.comm, comp_id]
  · rw [DKPresentation.comp_arrowUnit, s.eq]
    exact p x

instance : (send P a).IsEquivalence where
  faithful := ⟨fun e => Hom.ext <| (candidateFunctor P Y).map_injective (congrArg (fun h => h.right) e)⟩
  full := ⟨fun {s t} f => by
    obtain ⟨r, g, p⟩ := f
    obtain ⟨i, e⟩ := (candidateFunctor P Y).map_surjective (X := s.t) (Y := t.t) r
    subst r
    exact ⟨⟨i, back i g p⟩, SmallModelFamily.LabelledRoof.Hom.ext rfl⟩⟩
  essSurj := ⟨fun r => by
    let t : (candidates P Y).Index := ⟨r.weakTarget⟩
    have w :
        MarkedDG.Comparison ((identityPresentation X).inclusion ≫ strict r.sourceLeg)
          (a ≫ r.weakTarget.targetLeg) r.comparison := by
      have e : (identityPresentation X).inclusion = 𝟙 X := rfl
      erw [e, id_comp]; exact r.via
    exact ⟨⟨t, DKPresentation.arrow a r.sourceLeg r.comparison w, arrow_marked ..⟩, ⟨Iso.refl _⟩⟩⟩

lemma exists_identityPresentation (V : DKPresentation) :
    ∃ f : identityPresentation V.strict.marked ⟶ V, IsIso f.strict := by
  obtain ⟨b, p, h⟩ := V.dk.lift (𝟙 _)
  exact ⟨DKPresentation.arrow b (𝟙 V.strict) p (by erw [strict_id, comp_id]; exact h),
    (inferInstance : IsIso (𝟙 V.strict))⟩

def reduce (P : SmallModelFamily) (k : V.marked ⟶ Y)
    (f : identityPresentation X ⟶ V) [IsIso f.strict] :
    LiftFactorization P k ≌ P.LabelledRoof (f.marked ≫ k) :=
  (pre P k f).asEquivalence.trans (send P _).asEquivalence

end LiftFactorization

end LiftComparison

end

end OAI.CategoryTheory.DG
