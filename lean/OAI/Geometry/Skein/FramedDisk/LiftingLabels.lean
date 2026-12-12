import OAI.Geometry.Skein.FramedDisk.Shrinking
import OAI.Geometry.Skein.SpatialAlgebra.DecorationPowers
import OAI.Topology.PrismDescent.Shrinking

/-!
Homotopies of admissible placement labels transfer a lifting property between label conditions and
give a full faithfulness criterion.
-/

/-! Finite deformation criterion for `DecorationMap` comparison. -/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open CouponArray OAI.Topology.Prism CylinderMovie

abbrev PlacementLabels := Decorations (diskCylinderSignatures .bare)

abbrev LabelCondition (T : PlacementLabels) :=
  {P : Topology.Prism} → (P → BoxPlacement) → (P → T.Tag) → Prop

abbrev AdmissibleFramesTag (T : PlacementLabels) : LabelCondition T :=
  fun e a => T.Ok (i := ()) (j := ()) e a

variable {R T : PlacementLabels} {P Q : Topology.Prism}

def InImage (d : DecorationMap R T) : LabelCondition T :=
  fun e a => ∃ b, AdmissibleFramesTag R e b ∧ (fun p => d.mapTag (i := ()) (j := ()) (e p) (b p)) =
    a

def LabelInjective (d : DecorationMap R T) : Prop :=
  ∀ e : BoxPlacement, Injective (d.mapTag (i := ()) (j := ()) e)

lemma InImage.pull {d : DecorationMap R T} {e : P → BoxPlacement} {a : P → T.Tag}
    (h : InImage d e a) (r : Q ⟶ P) :
    InImage d (fun q => e (r q)) (fun q => a (r q)) := by
  obtain ⟨_, hb, rfl⟩ := h
  exact ⟨_, R.ok_pull hb r, rfl⟩

abbrev Signature := Background .bare diskCylinder

/-- Deterministic edit, pointwise. -/
structure LabelDeformation (T : PlacementLabels) where
  unary {b : Signature} : ShrinkHomotopy b → BoxPlacement → T.Tag → interval → Unary b b
  label {b : Signature} : ShrinkHomotopy b → BoxPlacement → T.Tag → interval → T.Tag

namespace LabelDeformation

variable (G : LabelDeformation T) {b : P → Signature} (C : ShrinkFamily b)
  (e : P → BoxPlacement) (a : P → T.Tag)

abbrev motion (z : P.prod interval) :=
  G.unary (C.get (left z)) (e (left z)) (a (left z)) (right z)

abbrev slot (z : P.prod interval) :=
  ((G.motion C e a z).placements ()).comp (e (left z))

abbrev labelFamily (z : P.prod interval) :=
  G.label (C.get (left z)) (e (left z)) (a (left z)) (right z)

variable (d : DecorationMap R T) (A : LabelCondition T)

structure Deforms : Prop where
  start (p : P) :
    G.motion C e a (pair p 0) = selfOp (b p) ∧
    G.labelFamily C e a (pair p 0) = a p
  plotSmooth : InsertionPlot (G.motion C e a)
  ok : AdmissibleFramesTag T (G.slot C e a) (G.labelFamily C e a)
  keep : InImage d e a → InImage d (G.slot C e a) (G.labelFamily C e a)
  finish : A (fun p => G.slot C e a (pair p 1)) (fun p => G.labelFamily C e a (pair p 1))

end LabelDeformation

open SpatialAlgebra.Index
variable {ι : Type} {d : DecorationMap R T}

abbrev Allows (A : LabelCondition T) {b : ι → Color T P} {c : Color T P}
    (z : OperationFamily b c) :=
  ∀ i, A (fun p => (z.op p).placements i) (z.tag i)

abbrev SatisfiesCondition (A : LabelCondition T) {x y : Index T} (f : x ⟶ y) :=
  ∀ j, Allows A (operations f j).operationFamily

section
variable {b : ι → Color R P} {c : Color R P}

lemma LabelInjective.operationFamily (h : LabelInjective d) :
    Injective (d.operationFamily (b := b) (c := c)) := by
  rintro ⟨f, hf, a, ha⟩ ⟨g, hg, b, hb⟩ q
  have e : f = g := congrArg OperationFamily.op q
  subst g
  have e : a = b := by
    funext i p
    exact h ((f p).placements i) (congrFun (congrFun (congrArg OperationFamily.tag q) i) p)
  cases e; rfl

lemma LabelInjective.operation_injective_of_labelInjective (h : LabelInjective d) : Injective (d.operation (b := b) (c := c)) := by
  rintro ⟨s, z⟩ ⟨t, w⟩ q
  have e : s = t := congrArg Operation.used q
  subst t
  have e : z = w := h.operationFamily (eq_of_heq ((Operation.mk.inj q).2))
  cases e; rfl

lemma inImage_operationFamily_iff {z : OperationFamily (d.color ∘ b) (d.color c)} :
    Allows (InImage d) z ↔ ∃ w : OperationFamily b c, d.operationFamily w = z := by
  constructor
  · intro h
    choose a ha eq using h
    exact ⟨⟨z.op, z.pp, a, ha⟩, OperationFamily.ext (fun _ => rfl) (funext eq)⟩
  · rintro ⟨w, rfl⟩ i
    exact ⟨_, w.admissible i, rfl⟩

end

open OAI.CategoryTheory.DG
section
variable {x y : ActiveCat (Index R)}

lemma LabelInjective.map (h : LabelInjective d) : Injective (d.active.map (X := x) (Y := y)) := by
  rintro ⟨⟨r, f⟩, _⟩ ⟨⟨s, g⟩, _⟩ q
  have e := congrArg ActiveCat.Hom.underlying q
  have rs : r = s := congrArg OAI.CategoryTheory.DG.Grothendieck.Hom.base e
  subst s
  apply ActiveCat.Hom.ext
  refine Index.ext rfl fun i => h.operation_injective_of_labelInjective ?_
  have w := eq_of_heq (Grothendieck.Hom.mk.inj e).2
  exact congrArg (fun t => t.term i) w

lemma inImage_map_iff {g : d.active.obj x ⟶ d.active.obj y} :
    SatisfiesCondition (InImage d) g.underlying ↔ ∃ f : x ⟶ y, d.active.map f = g := by
  constructor
  · intro h
    let b := (x.underlying.pull g.underlying.base.unop).colors
    let s j := (operations g.underlying j).used
    have k (j : y.underlying.Pos) := (inImage_operationFamily_iff
      (b := fun i : s j => b i.val) (c := y.underlying.colors j)).mp (h j)
    choose z e using k
    exact ⟨⟨event g.underlying.base.unop (fun j => ⟨_, z j⟩) (disjointUses g.underlying),
      (active_iff _).mpr ((active_iff _).mp g.active)⟩,
      ActiveCat.Hom.ext (Index.ext rfl fun j => congrArg (Operation.mk (b := d.color ∘ b) (c := d.color (y.underlying.colors j)) (s j)) (e j))⟩
  · rintro ⟨f, rfl⟩ j i
    exact ⟨_, (operations f.underlying j).operationFamily.admissible i, rfl⟩

end

lemma unitSplitter (ι : Type) : InputPartition (fun i : ι => fun _ : Unit => i) :=
  ⟨by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩

lemma idle_subst {b : ι → Signature} {c : Signature} (f : Insertion b c)
    (g : ∀ i, Unary (b i) (b i))
    (h : ∀ i, g i = selfOp _) :
    f.subst b (unitSplitter ι) g = f := by
  obtain rfl := funext h
  refine Insertion.ext (fun i => ?_) ?_ rfl rfl
  · rw [Insertion.placements_subst (x := ())]
    rfl
  · funext i
    rw [Insertion.gauges_subst (x := ())]
    exact mul_one _

variable {G : LabelDeformation T} {A : LabelCondition T}

section
variable {b : ι → Color T P} {c : Color T P}

abbrev DeformsAll (d : DecorationMap R T) (G : LabelDeformation T) (A : LabelCondition T)
    (C : ∀ i, ShrinkFamily (b i).signature) (w : OperationFamily b c) :=
  ∀ i, G.Deforms (C i) (fun p => (w.op p).placements i) (w.tag i) d A

namespace DeformsAll
variable [Finite ι] {C : ∀ i, ShrinkFamily (b i).signature} {w : OperationFamily b c}
variable (h : DeformsAll d G A C w)

def operationFamily :
    OperationFamily (fun i => (b i).pull (fst P interval)) (c.pull (fst P interval)) where
  op z := (w.op (left z)).subst _ (unitSplitter ι)
    (fun i => G.motion (C i) (fun p => (w.op p).placements i) (w.tag i) z)
  pp := (w.pp.reindex (piecewiseLinear (fst P interval))).subst _ _ _ (fun i => (h i).plotSmooth)
  tag i := G.labelFamily (C i) (fun p => (w.op p).placements i) (w.tag i)
  admissible i := by
    simp only [Insertion.placements_subst (hr := unitSplitter ι) (x := ())]
    exact (h i).ok

lemma slot (z) (i) : (h.operationFamily.op z).placements i =
    G.slot (C i) (fun p => (w.op p).placements i) (w.tag i) z :=
  (w.op _).placements_subst _ (unitSplitter ι) _ i ()

lemma start : h.operationFamily.pull (onLeft _ 0) = w :=
  OperationFamily.ext (fun p => idle_subst (w.op p) _ (fun i => ((h i).start _).1))
    (funext fun i => funext fun p => ((h i).start p).2)

lemma keep (s : Allows (InImage d) w) : Allows (InImage d) h.operationFamily := by
  intro i
  simp only [h.slot]
  exact (h i).keep (s i)

lemma finish : Allows A (h.operationFamily.pull (onLeft _ 1)) := by
  intro i
  change A (fun p => (h.operationFamily.op (pair p 1)).placements i) _
  simp only [h.slot]
  exact (h i).finish

end DeformsAll
end

def ShrinkFamily.pull {b : P → Signature} (C : ShrinkFamily b) (r : Q ⟶ P) :
    ShrinkFamily (fun q => b (r q)) where
  get q := C.get (r q)
  plotSmooth := C.plotSmooth.reindex (piecewiseLinear (prodMap r (𝟙 _)))
  rect := C.rect.pull (prodMap r (𝟙 _))

abbrev PlacementIndex (T : PlacementLabels) := ActiveCat (Index T)

section
variable {x y : PlacementIndex T}

abbrev pullParam (y : PlacementIndex T) (r : P ⟶ y.underlying.cell) : PlacementIndex T :=
  ⟨y.underlying.pull r⟩

def rebase (f : x ⟶ y) (r : P ⟶ y.underlying.cell) : x ⟶ pullParam y r :=
  ⟨event (r ≫ f.underlying.base.unop) (fun j => (operations f.underlying j).pull r)
      (disjointUses f.underlying),
    (active_iff _).mpr ((active_iff _).mp f.active)⟩

lemma rebase_inImage {f : x ⟶ y} (h : SatisfiesCondition (InImage d) f.underlying)
    (r : P ⟶ y.underlying.cell) :
    SatisfiesCondition (InImage d) (rebase f r).underlying :=
  fun j i => (h j i).pull r

abbrev InputShrinks (x : PlacementIndex T) :=
  ∀ i, ShrinkFamily (x.underlying.colors i).signature

lemma HasShrinkFamilies.inputShrinks (k : HasShrinkFamilies) (x : PlacementIndex T) :
    Nonempty (InputShrinks x) :=
  ⟨fun i => (k (x.underlying.colors i).pp (x.underlying.colors i).allowed).some⟩

abbrev DeformationOfArrow (d : DecorationMap R T) (G : LabelDeformation T) (A : LabelCondition T)
    (C : InputShrinks x) (f : x ⟶ y) :=
  ∀ j, DeformsAll d G A (fun i => (C i.val).pull f.underlying.base.unop)
    (operations f.underlying j).operationFamily

namespace DeformationOfArrow
variable {C : InputShrinks x} {f : x ⟶ y} (h : DeformationOfArrow d G A C f)

def arrow : x ⟶ pullParam y (fst _ interval) :=
  ⟨event (fst _ interval ≫ f.underlying.base.unop) (fun j => ⟨_, (h j).operationFamily⟩)
      (disjointUses f.underlying),
    (active_iff _).mpr ((active_iff _).mp f.active)⟩

lemma keep (s : SatisfiesCondition (InImage d) f.underlying) :
    SatisfiesCondition (InImage d) h.arrow.underlying :=
  fun j => (h j).keep (s j)

lemma finish : SatisfiesCondition A (rebase h.arrow (onLeft _ 1)).underlying :=
  fun j => (h j).finish

lemma start : rebase h.arrow (onLeft _ 0) = f :=
  ActiveCat.Hom.ext (Index.ext rfl fun j =>
    congrArg (Operation.mk (b := (x.underlying.pull f.underlying.base.unop).colors)
        (c := y.underlying.colors j) _)
      (h j).start)

lemma pull (r : P ⟶ y.underlying.cell)
    {g : x ⟶ pullParam y r} (k : DeformationOfArrow d G A C g) (e : rebase f r = g) :
    rebase h.arrow (prodMap r (𝟙 _)) = k.arrow := by
  subst g; rfl

end DeformationOfArrow
end

open OAI.Topology.PrismDescent Opposite

abbrev diagram (R : PlacementLabels) : PrismAction (PlacementIndex R) :=
  (Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat (ColorsOverPrism R))).activeCat

lemma diagram_step (y : PlacementIndex R) (r : Q ⟶ P) :
    (((diagram R).rays y).map r.op).underlying =
      (pullParam y (fst _ P)).underlying.step (prodMap (𝟙 _) r) := by
  apply (Grothendieck.lift_cocart (IndexedSubstitution.indexedCat (ColorsOverPrism R))
      (fst y.underlying.cell P).op y.underlying.fiber).ext
  · exact (congrArg ActiveCat.Hom.underlying ((diagram R).ray_map y r.op)).trans
      (Index.step_comp y.underlying (fst _ P) (prodMap (𝟙 _) r))
  · rfl

variable {x y : PlacementIndex R}

abbrev target (d : DecorationMap R T) (x y : PlacementIndex R) : Plots :=
  (diagram R).rays y ⋙ d.active ⋙ coyoneda.obj (op (d.active.obj x))

abbrev comparisonMap (d : DecorationMap R T) (x y : PlacementIndex R) :=
  (diagram R).compareWeight d.active x y

abbrev Link (d : DecorationMap R T) (x y : PlacementIndex R) (P : Topology.Prism) :=
  d.active.obj x ⟶ pullParam (d.active.obj y) (fst _ P)

lemma target_map (r : Q ⟶ P) (f : Link d x y P) :
    (target d x y).map r.op f = rebase f (prodMap (𝟙 _) r) := by
  change f ≫ d.active.map (((diagram R).rays y).map r.op) = _
  apply ActiveCat.Hom.ext
  change f.underlying ≫ d.change.map (((diagram R).rays y).map r.op).underlying = _
  erw [diagram_step, d.step (x := (pullParam y (fst _ P)).underlying) (prodMap (𝟙 _) r)]
  exact Index.ext rfl fun j => operations_comp_step ..

lemma hit_satisfiesCondition (f : Link d x y P) :
    Topology.PrismDescent.InImage (comparisonMap d x y) P f ↔ SatisfiesCondition
      (FramedDisk.InImage d) f.underlying :=
  (inImage_map_iff (x := x) (y := pullParam y (fst _ P))).symm

abbrev SlotCondition (d : DecorationMap R T) (x y : PlacementIndex R) (A : LabelCondition T)
    (P : Topology.Prism) (f : (target d x y).obj (op P)) :=
  SatisfiesCondition A (ActiveCat.Hom.underlying f)

abbrev HomotopyAt (d : DecorationMap R T) (x y : PlacementIndex R)
    (G : LabelDeformation T) (A : LabelCondition T) (C : InputShrinks (d.active.obj x))
    (P : Topology.Prism) (f : (target d x y).obj (op P)) :=
  DeformationOfArrow d G A C (y := pullParam (d.active.obj y) (fst _ P)) f

private def assoc (P Q S : Topology.Prism) :
    P.prod (Q.prod S) ⟶ (P.prod Q).prod S :=
  liftProd (prodMap (𝟙 P) (fst _ _)) (snd _ _ ≫ snd _ _)

namespace HomotopyAt
variable {C : InputShrinks (d.active.obj x)} {f : (target d x y).obj (op P)}
  (h : HomotopyAt d x y G A C P f)

def cylinder : (target d x y).obj (op (P.prod interval)) :=
  rebase h.arrow (assoc _ _ _)

lemma start : (target d x y).map (onLeft _ (0 : interval)).op h.cylinder = f :=
  (target_map (onLeft _ _) (show Link d x y _ from h.cylinder)).trans
    (DeformationOfArrow.start h)

lemma finish : SlotCondition d x y A _
    ((target d x y).map (onLeft _ (1 : interval)).op h.cylinder) := by
  rw [target_map]
  exact DeformationOfArrow.finish h

lemma keep (s : Topology.PrismDescent.InImage (comparisonMap d x y) _ f) :
    Topology.PrismDescent.InImage (comparisonMap d x y) _ h.cylinder :=
  (hit_satisfiesCondition (d := d) (x := x) (y := y) (P := P.prod interval) _).mpr
    (rebase_inImage (DeformationOfArrow.keep h ((hit_satisfiesCondition _).mp s)) (assoc _ _ _))

lemma natural (r : Q ⟶ P) {g : (target d x y).obj (op Q)}
    (k : HomotopyAt d x y G A C Q g) (e : (target d x y).map r.op f = g) :
    (target d x y).map (prodMap r (𝟙 _)).op h.cylinder = k.cylinder := by
  rw [target_map] at e ⊢
  exact congrArg (fun f => rebase f (assoc _ _ _))
    (DeformationOfArrow.pull h (prodMap (𝟙 _) r) k e)

end HomotopyAt

open OAI.CategoryTheory.DG.NerveInclusion

section

abbrev PlotCondition (Y : Plots) := ∀ P : Topology.Prism, Y.obj (op P) → Prop

variable {X Y : Plots} {S V : PlotCondition Y} {f : X ⟶ Y}

structure DeformationToImage (f : X ⟶ Y) (S : PlotCondition Y) (K : Type)
    (P : K → Topology.Prism) (z : ∀ i, Y.obj (op (P i))) where
  deform (i : K) : Y.obj (op ((P i).prod interval))
  natural (i j : K) (r : P i ⟶ P j) : Y.map r.op (z j) = z i →
    Y.map (prodMap r (𝟙 _)).op (deform j) = deform i
  start (i) : Y.map (onLeft _ (0 : interval)).op (deform i) = z i
  keep (i) : Topology.PrismDescent.InImage f _ (z i) → Topology.PrismDescent.InImage f _ (deform i)
  finish (i) : S _ (Y.map (onLeft _ (1 : interval)).op (deform i))

def LiftsDiagrams (f : X ⟶ Y) (S : PlotCondition Y) : Prop :=
  ∀ {D I : Type} [SmallCategory D] [SmallCategory I] [Finite I]
  (i : D ⥤ I) (u : I ⥤ Y.Elements) (hu : LandsIn i (inImage f) u),
    (∀ j, S _ (u.obj j).2) → SimplicialHomotopy.TestedLift (NerveInclusion.square i
        (inImage f) u hu)

lemma LiftsDiagrams.of_forall_mem_range (w : ∀ P z, S P z → Topology.PrismDescent.InImage f P z) :
    LiftsDiagrams f S :=
  fun i u _ h => square_testedLift i (inImage f) u (fun j => w _ _ (h j))

lemma LiftsDiagrams.step (h : LiftsDiagrams f S)
    (t : ∀ (K : Type) [Finite K] (P : K → Topology.Prism) (z : ∀ i, Y.obj (op (P i))),
      (∀ i, V _ (z i)) → Nonempty (DeformationToImage f S K P z)) :
    LiftsDiagrams f V := by
  intro D I _ _ _ i u hu hV
  let p := u ⋙ Functor.Elements.π Y
  obtain ⟨d⟩ := t I (fun j => (p.obj j).unop) (fun j => (u.obj j).2) hV

  let prod : Topology.Prismᵒᵖ ⥤ Topology.Prismᵒᵖ := {
    obj := fun P => op (P.unop.prod interval)
    map := fun a => (prodMap a.unop (𝟙 interval)).op
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  have away {i j} (a : i ⟶ j) :
      Y.map ((p ⋙ prod).map a) (d.deform i) = d.deform j :=
    d.natural j i (p.map a).unop (u.map a).map_val
  let atEnd : p ⋙ prod ⟶ p := {
    app := fun _ => (onLeft _ (1 : interval)).op
    naturality := fun _ _ _ => rfl
  }
  let m : I ⥤ Y.Elements := {
    obj := fun i => Y.elementsMk ((p ⋙ prod).obj i) (d.deform i)
    map := fun a => ⟨(p ⋙ prod).map a, away a⟩
    map_id := fun _ => CategoryTheory.Functor.Elements.Hom.ext ((p ⋙ prod).map_id _)
    map_comp := fun _ _ => CategoryTheory.Functor.Elements.Hom.ext ((p ⋙ prod).map_comp _ _)
  }
  let v : I ⥤ Y.Elements := {
    obj := fun i => Y.elementsMk (p.obj i) (Y.map (atEnd.app i) (d.deform i))
    map := fun {i j} a => ⟨p.map a, by
      change Y.map (p.map a) (Y.map (atEnd.app i) (d.deform i)) = _
      rw [← Y.map_comp_apply, ← atEnd.naturality, Y.map_comp_apply, away]
    ⟩
    map_id := fun _ => CategoryTheory.Functor.Elements.Hom.ext (p.map_id _)
    map_comp := fun _ _ => CategoryTheory.Functor.Elements.Hom.ext (p.map_comp _ _)
  }

  let beginAt : m ⟶ u := {
    app := fun j => ⟨(onLeft _ (0 : interval)).op, d.start j⟩
    naturality := fun _ _ _ => rfl
  }
  let finishAt : m ⟶ v := {
    app := fun j => ⟨atEnd.app j, rfl⟩
    naturality := fun _ _ _ => rfl
  }
  have hm : LandsIn i (inImage f) m := fun j => d.keep _ (hu j)
  have hv : LandsIn i (inImage f) v := by
    intro j
    obtain ⟨z, e⟩ := hm j
    exact ⟨X.map (atEnd.app (i.obj j)) z, (f.naturality_apply _ z).trans
      (congrArg (fun x => Y.map _ x) e)⟩
  rw [← square_testedLift_iff i _ beginAt hm hu, square_testedLift_iff i _ finishAt hm hv]
  exact h i v hv d.finish

lemma LiftsDiagrams.resolves (h : LiftsDiagrams f S) (all : ∀ P z, S P z)
    (inj : ∀ P : Topology.Prism, Injective (f.app (op P))) :
    Resolves f :=
  resolves_inImage f inj (weakEq_of_testedLift _ (fun i u hu => h i u hu (fun _ => all _ _)))

end

def HasLiftingProperty (d : DecorationMap R T) (A : LabelCondition T) : Prop :=
  HasShrinkFamilies → ∀ x y, LiftsDiagrams (comparisonMap d x y) (SlotCondition d x y A)

lemma HasLiftingProperty.of_inImage
    (w : ∀ {P : Topology.Prism} (e : P → BoxPlacement) a,
      AdmissibleFramesTag T e a → A e a → FramedDisk.InImage d e a) :
    HasLiftingProperty d A := by
  intro _ x y
  apply LiftsDiagrams.of_forall_mem_range
  intro P f h
  let f' : Link d x y P := f
  exact (hit_satisfiesCondition f').mpr (fun j i => w _ _
      ((operations f'.underlying j).operationFamily.admissible i) (h j i))

lemma HasLiftingProperty.inImage (d : DecorationMap R T) :
    HasLiftingProperty d (FramedDisk.InImage d) :=
  HasLiftingProperty.of_inImage (fun _ _ _ => id)

lemma HasLiftingProperty.weightFullyFaithful (h : HasLiftingProperty d (AdmissibleFramesTag T))
    (k : HasShrinkFamilies) (s : LabelInjective d) :
    WeightFullyFaithful d := by
  intro x y
  refine LiftsDiagrams.resolves (h k x y) ?_ ?_
  · intro P f j i
    let f' : Link d x y P := f
    exact (operations f'.underlying j).operationFamily.admissible i
  · intro P
    exact s.map (x := x) (y := pullParam y (fst _ P))

lemma ShrinkFamily.sig {b : P → Signature} (C : ShrinkFamily b) : BackgroundPlot b :=
  C.plotSmooth.cod.reindex (piecewiseLinear (onLeft _ (0 : interval)))

variable {B : LabelCondition T}

lemma HasLiftingProperty.of_eventual_deformation (h : HasLiftingProperty d A)
    {K : Type u} (l : Filter K) [l.NeBot] (turn : K → LabelDeformation T)
    (s : ∀ {P : Topology.Prism} {b : P → Signature} (C : ShrinkFamily b) e a,
      AdmissibleFramesTag T e a → B e a → ∀ᶠ k in l, (turn k).Deforms C e a d A) :
    HasLiftingProperty d B := by
  intro tilt x y
  obtain ⟨C⟩ := tilt.inputShrinks (d.active.obj x)
  apply LiftsDiagrams.step (h tilt x y)
  intro I _ P f hf
  have h : ∀ᶠ k in l, ∀ i, HomotopyAt d x y (turn k) A C (P i) (f i) := by
    apply eventually_all.mpr; intro i
    let w : Link d x y (P i) := f i
    apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro u
    exact s _ _ _ ((operations w.underlying j).operationFamily.admissible u) (hf i j u)
  obtain ⟨k, g⟩ := h.exists
  exact ⟨⟨fun i => (g i).cylinder,
    fun i j r => (g j).natural r (g i),
    fun i => (g i).start, fun i => (g i).keep, fun i => (g i).finish⟩⟩

lemma HasLiftingProperty.of_homotopy (h : HasLiftingProperty d A)
    (w : BoxPlacement → T.Tag → interval → T.Tag)
    (s : ∀ {P : Topology.Prism} (e : P → BoxPlacement) a,
      AdmissibleFramesTag T e a → B e a →
      let e' (z : P.prod interval) := e (left z)
      let m (z : P.prod interval) := w (e (left z)) (a (left z)) (right z)
      (∀ p, w (e p) (a p) 0 = a p) ∧
      AdmissibleFramesTag T e' m ∧
      (FramedDisk.InImage d e a → FramedDisk.InImage d e' m) ∧
      A e (fun p => w (e p) (a p) 1)) :
    HasLiftingProperty d B := by
  let G : LabelDeformation T := ⟨fun _ _ _ _ => selfOp _, fun _ => w⟩
  apply h.of_eventual_deformation (pure ()) (fun _ => G)
  intro P b C e a ha hB
  obtain ⟨h₁, h₂, h₃, h₄⟩ := s e a ha hB
  exact Eventually.of_forall (fun _ =>
    ⟨fun p => ⟨rfl, h₁ p⟩, .unit () C.plotSmooth.cod, h₂, h₃, h₄⟩)

end

end OAI.Geometry.Skein.FramedDisk
