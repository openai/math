import OAI.Geometry.Skein.WeightedTangle.Realization.OrdinaryModels

/-!
Diagrams of operations indexed by a quiver encode compatible evaluations at vertices and edges. They
compare the presentations of resolved tangles.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open OAI.CategoryTheory.DG _root_.CategoryTheory Category PortAction SpatialAlgebra
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.DG.CoherentSections hiding Component

attribute [local instance] DGCat.relativeDK
open MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {F G H : GlobalDiagram .bare}

namespace QuiverEvaluation
universe u

structure Shape where
  Vert : Type u
  Edge : Type u
  left : Edge → Vert
  right : Edge → Vert

structure Diagram (R : Shape) (A : DGCat) where
  val : R.Vert → A.Obj
  bundledHom : R.Edge → BundledGrassmannHom A
  src (e) : (bundledHom e).src = val (R.left e)
  dst (e) : (bundledHom e).dst = val (R.right e)

variable {R : Shape} {A B C D : DGCat}

lemma Diagram.ext {x y : QuiverEvaluation.Diagram R A} (val : ∀ i, x.val i = y.val i)
    (bolt : ∀ e, x.bundledHom e = y.bundledHom e) : x = y := by
  cases x; cases y
  cases funext val; cases funext bolt
  rfl

/-- Naturally close. -/
def Isomorphic (x y : QuiverEvaluation.Diagram R A) : Prop :=
  ∃ m : R.Vert → BundledGrassmannHom A, (∀ i, IsoFromTo (m i) (x.val i) (y.val i)) ∧
    ∀ e, CommSquare (x.bundledHom e) (y.bundledHom e) (m (R.left e)) (m (R.right e))

lemma Isomorphic.refl (x : QuiverEvaluation.Diagram R A) : Isomorphic x x := by
  refine ⟨_, fun _ => IsoFromTo.one _, fun e => ?_⟩
  rw [← x.src e, ← x.dst e]
  exact CommSquare.verticalId _

variable {x y z : QuiverEvaluation.Diagram R A}

lemma Isomorphic.symm (p : Isomorphic x y) : Isomorphic y x := by
  obtain ⟨_, h, g⟩ := p
  exact ⟨_, fun i => (h i).symm, fun e => (g e).reverseVertical (h _).invertible (h _).invertible⟩

lemma Isomorphic.trans (p : Isomorphic x y) (q : Isomorphic y z) : Isomorphic x z := by
  obtain ⟨_, h, g⟩ := p; obtain ⟨_, k, f⟩ := q
  exact ⟨_, fun i => (h i).link (k i), fun e => (g e).stack (f e)⟩

def Diagram.pair (x : QuiverEvaluation.Diagram R A) (y : QuiverEvaluation.Diagram R B) :
    QuiverEvaluation.Diagram R (A ⊗ B) where
  val i := (x.val i, y.val i)
  bundledHom e := (x.bundledHom e).pair (y.bundledHom e)
  src e := by rw [BundledGrassmannHom.pair_src,x.src,y.src]
  dst e := by rw [BundledGrassmannHom.pair_dst,x.dst,y.dst]

lemma Isomorphic.pair {u v : QuiverEvaluation.Diagram R B} (p : Isomorphic x y)
    (q : Isomorphic u v) :
    Isomorphic (x.pair u) (y.pair v) := by
  obtain ⟨m, h, g⟩ := p; obtain ⟨n, k, f⟩ := q
  refine ⟨fun i => (m i).pair (n i), fun i => ⟨?_, ?_, ?_⟩, fun e => (g e).pair (f e)⟩
  · rw [BundledGrassmannHom.pair_src, (h i).src, (k i).src]; rfl
  · rw [BundledGrassmannHom.pair_dst, (h i).dst, (k i).dst]; rfl
  · exact ⟨_, (h i).invertible.partner.pair (k i).invertible.partner⟩

def Diagram.freeze (a : A.Obj) : QuiverEvaluation.Diagram R A where
  val _ := a
  bundledHom _ := .one a
  src _ := rfl
  dst _ := rfl

def Diagram.run (x : QuiverEvaluation.Diagram R A) (f : A ⟶ B) : QuiverEvaluation.Diagram R B where
  val i := f.obj (x.val i)
  bundledHom e := (x.bundledHom e).map f
  src e := congrArg f.obj (x.src e)
  dst e := congrArg f.obj (x.dst e)

lemma Diagram.freeze_pair (a : A.Obj) (b : B.Obj) :
    (freeze (R := R) a).pair (freeze b) = freeze (a, b) :=
  ext (fun _ => rfl) (fun _ => BundledGrassmannHom.pair_one ..)

lemma Diagram.freeze_run (a : A.Obj) (f : A ⟶ B) :
    (freeze (R := R) a).run f = freeze (f.obj a) :=
  ext (fun _ => rfl) (fun _ => BundledGrassmannHom.map_one ..)

lemma Isomorphic.run (p : Isomorphic x y) (f : A ⟶ B) : Isomorphic (x.run f) (y.run f) := by
  obtain ⟨_, h, g⟩ := p
  exact ⟨_, fun i => (h i).run f, fun e => (g e).pushforward f⟩

lemma Isomorphic.of_run {f : A ⟶ B} (ff : DGCat.QuasiFullyFaithful f)
    (p : Isomorphic (x.run f) (y.run f)) : Isomorphic x y := by
  obtain ⟨m, h, g⟩ := p
  let n i := BundledGrassmannHom.lift ff (x.val i) (y.val i) (m i) (h i).src.symm (h i).dst.symm
  have run i : (n i).map f = m i := BundledGrassmannHom.lift_map ..
  refine ⟨n, fun i => ⟨rfl, rfl, ?_⟩, fun e =>
    ⟨(x.src e).symm, (y.src e).symm, (x.dst e).symm, (y.dst e).symm, ?_⟩⟩
  · exact Invertible.of_pushforward (by rw [run]; exact (h i).invertible) ff
  · apply BundledGrassmannHom.same ff (x.src e).symm (y.dst e)
    rw [BundledGrassmannHom.map_compTotal _ (y.src e).symm, BundledGrassmannHom.map_compTotal _
        (x.dst e), run, run]
    exact (g e).w

def Diagram.send (x : QuiverEvaluation.Diagram R A) (f : A.marked ⟶ B.marked) :
    QuiverEvaluation.Diagram R B where
  val i := f.obj (x.val i)
  bundledHom e := .put (GrassmannH.map f.map (x.bundledHom e).val)
  src e := congrArg f.obj (x.src e)
  dst e := congrArg f.obj (x.dst e)

lemma Diagram.send_id (x : QuiverEvaluation.Diagram R A) : x.send (𝟙 _) = x :=
  ext (fun _ => rfl) (fun _ => congrArg BundledGrassmannHom.put (Grassmann.ext fun _ =>
    MarkedDG.id_map (X := A.marked) _))

lemma Diagram.send_comp (x : QuiverEvaluation.Diagram R A) (f : A.marked ⟶ B.marked)
    (g : B.marked ⟶ C.marked) :
    x.send (f ≫ g) = (x.send f).send g :=
  ext (fun _ => rfl) (fun _ => congrArg BundledGrassmannHom.put
      (Grassmann.ext fun _ => MarkedDG.comp_map f g _))

lemma Diagram.send_strict (x : QuiverEvaluation.Diagram R A) (f : A ⟶ B) :
    x.send (strict f) = x.run f :=
  ext (fun _ => rfl) (fun _ => congrArg BundledGrassmannHom.put
      (Grassmann.ext fun _ => MarkedDG.strict_map f _))

lemma tensor_bi {X Y Z W : MarkedDG} {i j : X.Obj} {k l : Y.Obj}
    (f : X ⟶ Z) (g : Y ⟶ W)
    (x : GrassmannH (X.dg.homComplex i j)) (y : GrassmannH (Y.dg.homComplex k l)) :
    GrassmannH.map (MarkedDG.Hom.map (f ⊗ₘ g) (i := (i, k)) (j := (j, l))) (GrassmannH.pair x y) =
      GrassmannH.pair (GrassmannH.map f.map x) (GrassmannH.map g.map y) := by
  erw [← GrassmannH.post_product, ← GrassmannH.post_product]
  apply GrassmannH.post_nat
  exact MarkedDG.tensor_pair f g

lemma Diagram.send_pair (x : QuiverEvaluation.Diagram R A) (y : QuiverEvaluation.Diagram R B)
    (f : A.marked ⟶ C.marked) (g : B.marked ⟶ D.marked) :
    (x.pair y).send (f ⊗ₘ g) = (x.send f).pair (y.send g) :=
  ext (fun _ => rfl) (fun e =>
    congrArg (BundledGrassmannHom.put (A := C ⊗ D)) (tensor_bi f g (x.bundledHom e).val (y.bundledHom e).val))

lemma right_unit (u : BundledGrassmannHom A) :
    (u.pair (BundledGrassmannHom.one (A := 𝟙_ DGCat) ())).map (ρ_ A).hom = u := by
  have g : GrassmannH.ident (𝟙_ DGCat) () = GrassmannH.unitVec :=
    (GrassmannH.represents_one (Morita.IndexedCategory.ofCategory (𝟙_ DGCat)) ()).unique GrassmannH.represents_unitVec
  refine congrArg (BundledGrassmannHom.put (A := A)) ?_
  change GrassmannH.via (ρ_ A).hom (a := (u.src, ())) (b := (u.dst, ()))
    (GrassmannH.pair u.val (GrassmannH.ident (𝟙_ DGCat) ())) = u.val
  rw [g]
  exact GrassmannH.arrow_rightUnitor _

lemma right_unit_inv (u : BundledGrassmannHom A) :
    u.map (ρ_ A).inv = u.pair (BundledGrassmannHom.one (A := 𝟙_ DGCat) ()) := by
  nth_rw 1 [← right_unit u]
  rw [← BundledGrassmannHom.map_comp, Iso.hom_inv_id, BundledGrassmannHom.map_id]

lemma run_rightPt (u : BundledGrassmannHom A) (b : B.Obj) :
    u.map (DGCat.rightPt A b) = u.pair (.one b) := by
  rw [DGCat.rightPt, BundledGrassmannHom.map_comp, right_unit_inv, BundledGrassmannHom.map_pair,
      BundledGrassmannHom.map_id, BundledGrassmannHom.map_one]
  rfl

lemma Diagram.run_right (x : QuiverEvaluation.Diagram R A) (b : B.Obj) :
    x.run (DGCat.rightPt A b) = x.pair (freeze b) :=
  ext (fun _ => rfl) (fun _ => run_rightPt ..)

def MapsTo (x : QuiverEvaluation.Diagram R A) (y : QuiverEvaluation.Diagram R B)
    (f : A.marked ⟶ B.marked) :
    Prop :=
  Isomorphic (x.send f) y

def Reaches (x : QuiverEvaluation.Diagram R A) (y : QuiverEvaluation.Diagram R B) : Prop :=
  ∃ f, MapsTo x y f

lemma Isomorphic.id (p : Isomorphic x y) : MapsTo x y (𝟙 _) := by
  unfold MapsTo
  rw [Diagram.send_id]
  exact p

lemma Isomorphic.reaches (p : Isomorphic x y) : Reaches x y :=
  ⟨_, p.id⟩

variable {b b' : QuiverEvaluation.Diagram R B} {c : QuiverEvaluation.Diagram R C}
  {d : QuiverEvaluation.Diagram R D}
  {f : A.marked ⟶ B.marked}

lemma MapsTo.isomorphic (p : MapsTo x b f) (q : Isomorphic b b') :
    MapsTo x b' f :=
  Isomorphic.trans p q

lemma MapsTo.run (p : MapsTo x b f) (g : B ⟶ C) :
    MapsTo x (b.run g) (f ≫ strict g) := by
  unfold MapsTo
  rw [Diagram.send_comp, Diagram.send_strict]
  exact Isomorphic.run p g

lemma MapsTo.of_run {g : B ⟶ C} (ff : DGCat.QuasiFullyFaithful g)
    (p : MapsTo x (b.run g) (f ≫ strict g)) :
    MapsTo x b f := by
  unfold MapsTo at p
  rw [Diagram.send_comp, Diagram.send_strict] at p
  exact p.of_run ff

lemma Reaches.isomorphic (p : Reaches x b) (q : Isomorphic b b') :
    Reaches x b' :=
  let ⟨_, u⟩ := p; ⟨_, u.isomorphic q⟩

lemma Reaches.pair (p : Reaches x b) (q : Reaches c d) :
    Reaches (x.pair c) (b.pair d) := by
  obtain ⟨h, u⟩ := p; obtain ⟨k, v⟩ := q
  refine ⟨h ⊗ₘ k, ?_⟩
  unfold MapsTo
  rw [Diagram.send_pair]
  exact Isomorphic.pair u v

lemma Reaches.freeze (x : QuiverEvaluation.Diagram R A) (a : B.Obj) :
    Reaches x (x.pair (.freeze a)) := by
  refine ⟨strict (DGCat.rightPt A a), ?_⟩
  unfold MapsTo
  rw [Diagram.send_strict, Diagram.run_right]
  exact Isomorphic.refl _

/-- Fully faithful and surjective on objects. -/
structure SurjectiveEquivalence (g : B ⟶ C) : Prop where
  ff : DGCat.QuasiFullyFaithful g
  surj : Surjective g.obj

lemma SurjectiveEquivalence.lift {g : B ⟶ C} (t : SurjectiveEquivalence g)
    (h : A.marked ⟶ C.marked) :
    ∃ k : A.marked ⟶ B.marked, k ≫ strict g = h := by
  choose z hz using t.surj
  obtain ⟨k, _, e⟩ := ((MarkedDG.qff_strict g).mpr t.ff).lift_exists h
    (fun i => z (h.obj i)) (fun _ => (hz _).symm)
  exact ⟨k, e⟩

lemma Reaches.of_run {g : B ⟶ C} (t : SurjectiveEquivalence g)
    (p : Reaches x (b.run g)) : Reaches x b := by
  obtain ⟨h, q⟩ := p
  obtain ⟨k, rfl⟩ := t.lift h
  exact ⟨k, q.of_run t.ff⟩

structure LiftedDiagram (R : Shape) (S : SectionSystem SiteContexts) (x : SiteContexts) where
  entry : R.Vert → S.LiftedObject x
  morphism : R.Edge → S.LiftedArrow x
  left (e) : S.src (morphism e) = entry (R.left e)
  right (e) : S.dst (morphism e) = entry (R.right e)

namespace LiftedDiagram

variable {S : SectionSystem SiteContexts} {r s t : SiteContexts}

def diagram (a : LiftedDiagram R S r) : QuiverEvaluation.Diagram R (S.dgFiber r) where
  val i := S.objectVal (a.entry i)
  bundledHom e := S.arrowVal (a.morphism e)
  src e := by rw [S.arrowVal_src,a.left]
  dst e := by rw [S.arrowVal_dst,a.right]

def push (a : LiftedDiagram R S r) (f : r ⟶ s) : LiftedDiagram R S s where
  entry i := S.push (a.entry i) f
  morphism e := S.send (a.morphism e) f
  left e := by rw [S.send_src,a.left]
  right e := by rw [S.send_dst,a.right]

def atArrow (a : LiftedDiagram R S r) (f : r ⟶ s) : QuiverEvaluation.Diagram R (S.dgFiber s) :=
  (a.push f).diagram

lemma atArrow_active (a : LiftedDiagram R S r) {f : r ⟶ s} (h : Active f) :
    a.atArrow f = a.diagram.run (S.activeMap h) :=
  Diagram.ext (fun _ => S.push_objectVal _ h) (fun _ => S.send_arrowVal _ h)

lemma atArrow_comp (a : LiftedDiagram R S r) (f : r ⟶ s) (g : s ⟶ t) :
    a.atArrow (f ≫ g) = (a.push f).atArrow g :=
  Diagram.ext (fun _ => congrArg S.objectVal (S.push_comp ..))
    (fun _ => congrArg S.arrowVal (S.send_comp ..))

lemma atArrow_id (a : LiftedDiagram R S r) :
    a.atArrow (𝟙 r) = a.diagram :=
  Diagram.ext (fun _ => congrArg S.objectVal (S.push_id ..))
    (fun _ => congrArg S.arrowVal (S.send_id ..))

end LiftedDiagram

variable {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

namespace LiftedDiagram

variable {S : SectionSystem SiteContexts}

abbrev slot (a : LiftedDiagram R S (inputContext t)) (i : Fin n) :
    QuiverEvaluation.Diagram R (categoryAt S (t i)) :=
  a.atArrow (slotAt t i)

lemma array (b : ∀ i, QuiverEvaluation.Diagram R (categoryAt S (t i))) :
    ∃ a : LiftedDiagram R S (inputContext t), ∀ i, a.slot i = b i := by
  choose entry val using fun j => Realization.enter S t (fun i => (b i).val j)
  choose strum left right strike using fun e =>
    Realization.lift_inputs S t (entry (R.left e)) (entry (R.right e))
      (fun i => (b i).bundledHom e)
      (fun i => ((b i).src e).trans (val _ _).symm)
      (fun i => ((b i).dst e).trans (val _ _).symm)
  exact ⟨⟨entry, strum, left, right⟩, fun i =>
    Diagram.ext (fun j => val j i) (fun e => strike e i)⟩

variable {L : Fin (n+1) → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

abbrev tail (a : LiftedDiagram R S (inputContext t)) :=
  a.push (farEdge t)

lemma slot_tail (a : LiftedDiagram R S (inputContext t)) (i) :
    a.tail.slot i = a.slot i.succ := by
  unfold slot tail
  rw [← a.atArrow_comp, projection_slotAt]

end LiftedDiagram

lemma Isomorphic.of {x y : QuiverEvaluation.Diagram R A} (m : R.Vert → BundledGrassmannHom A)
    (h : ∀ i, IsoFromTo (m i) (x.val i) (y.val i))
    (w : ∀ e, (m (R.left e)).compTotal (y.bundledHom e) = (x.bundledHom e).compTotal
        (m (R.right e))) :
    Isomorphic x y :=
  ⟨m, h, fun e =>
    ⟨(h _).src.trans (x.src e).symm, (h _).dst.trans (y.src e).symm,
      (h _).src.trans (x.dst e).symm, (h _).dst.trans (y.dst e).symm, w e⟩⟩

variable (d : RealizationHypotheses G) {r s u : SiteContexts} {p : r ⟶ s} {q : r ⟶ u}

abbrev split (d : RealizationHypotheses G) (cuts : Cuts p q) :
    d.evaluator.dgFiber r ⟶ d.evaluator.dgFiber s ⊗ d.evaluator.dgFiber u :=
  (RealizationHypotheses.sitePresheaf G).split cuts

lemma surjectiveEquivalence_split (cuts : Cuts p q) : SurjectiveEquivalence (split d cuts) :=
  ⟨(d.fuel cuts).1, d.completeSegal.split_surj
      (Realization.project.strictOnSlots.preservesSlots.cuts cuts)⟩

namespace LiftedDiagram

lemma peelAux {S : SectionSystem SiteContexts} (a : LiftedDiagram R S r)
    {f : S.dgFiber r ⟶ S.dgFiber s ⊗ S.dgFiber u}
    (g : SectionSplit S p q f (𝟙 _)) :
    Isomorphic (a.diagram.run f) ((a.atArrow p).pair (a.atArrow q)) := by
  refine Isomorphic.of (fun i => g.splitIso (a.entry i))
    (fun _ => ⟨g.src _, g.dst _, g.invertible _⟩) (fun e => ?_)
  have w := g.square (a.morphism e)
  rw [BundledGrassmannHom.map_id, a.left, a.right] at w
  exact w.symm

lemma peel (a : LiftedDiagram R d.evaluator r) (cuts : Cuts p q) :
    Isomorphic (a.diagram.run (split d cuts))
      ((a.atArrow p).pair (a.atArrow q)) :=
  peelAux a (sectionSplit d.fuel cuts)

lemma peel_head {L : Fin (n+1) → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
    (a : LiftedDiagram R d.evaluator (inputContext t)) :
    Isomorphic (a.diagram.run (split d (headTail t)))
      ((a.slot 0).pair a.tail.diagram) :=
  a.peel d (headTail t)

lemma exists_constant (a : LiftedDiagram R d.evaluator (inputContext t))
    (slots : ∀ i, ∃ v, Isomorphic (.freeze v) (a.slot i)) :
    ∃ v, Isomorphic (.freeze v) a.diagram := by
  induction n with
  | zero =>
    let : Unique (d.evaluator.dgFiber (inputContext t)).Obj :=
      (unique_obj (x := Realization.project.totalMap.obj (inputContext t)) G
        (inferInstanceAs (IsEmpty (Fin 0)))).some
    refine ⟨default, ?_⟩
    have fr : a.diagram = .freeze default := by
      refine Diagram.ext (fun _ => Subsingleton.elim ..) (fun e => ?_)
      exact (d.evaluator.blank (a.morphism e) (inferInstanceAs (IsEmpty (Fin 0)))).trans
        (congrArg BundledGrassmannHom.one (Subsingleton.elim ..))
    rw [fr]
    exact Isomorphic.refl _
  | succ n ih =>
    obtain ⟨b, h⟩ := slots 0
    obtain ⟨c, k⟩ := ih a.tail (fun i => by rw [slot_tail]; exact slots i.succ)
    obtain ⟨v, hv⟩ := (surjectiveEquivalence_split d (headTail t)).surj (b, c)
    refine ⟨v, Isomorphic.of_run (surjectiveEquivalence_split d (headTail t)).ff ?_⟩
    rw [Diagram.freeze_run, hv, ← Diagram.freeze_pair]
    exact (h.pair k).trans (a.peel_head d).symm

lemma reaches_of_one_variable {L : Fin (n+1) → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)}
    (a : LiftedDiagram R d.evaluator (inputContext t))
    (slots : ∀ i : Fin n, ∃ v, Isomorphic (.freeze v) (a.slot i.succ)) :
    Reaches (a.slot 0) a.diagram := by
  obtain ⟨v, k⟩ := a.tail.exists_constant d (fun i => by rw [slot_tail]; exact slots i)
  exact Reaches.of_run (surjectiveEquivalence_split d (headTail t))
    ((Reaches.freeze _ v).isomorphic
      (((Isomorphic.refl _).pair k).trans (a.peel_head d).symm))

lemma reaches_of_two_variables {L : Fin (n+2) → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)}
    (a : LiftedDiagram R d.evaluator (inputContext t))
    (slots : ∀ i : Fin n, ∃ v, Isomorphic (.freeze v) (a.slot i.succ.succ)) :
    Reaches ((a.slot 0).pair (a.slot (Fin.succ 0))) a.diagram := by
  have p := a.tail.reaches_of_one_variable d (fun i => by rw [slot_tail]; exact slots i)
  rw [slot_tail] at p
  exact Reaches.of_run (surjectiveEquivalence_split d (headTail t))
    (((Isomorphic.refl _).reaches.pair p).isomorphic (a.peel_head d).symm)

lemma tie (a : LiftedDiagram R d.evaluator r) (cuts : Cuts p q)
    (h : (d.evaluator.dgFiber s ⊗ d.evaluator.dgFiber u).marked ⟶ (d.evaluator.dgFiber r).marked)
    (sec : h ≫ strict (split d cuts) = 𝟙 _) :
    MapsTo ((a.atArrow p).pair (a.atArrow q)) a.diagram h := by
  apply MapsTo.of_run (surjectiveEquivalence_split d cuts).ff
  rw [sec]
  exact (a.peel d cuts).symm.id

end LiftedDiagram

variable {S : SectionSystem SiteContexts} {X : Labels} {E : TermEvaluation S X}
  {W : ContextAction E.interpretation}
  {q : OperationEvaluation E True} {s : Site M} {u : Site N}

abbrev contextArrow {x y : ClosedTerm X True u}
    (W : ContextAction E.interpretation) (A : Context X True u s)
    (z : GrassmannH (E.interpretation.complex x y)) :
    BundledGrassmannHom (categoryAt S s) :=
  mapBundled (A := categoryAt S s)
    (x := E.eval (A.fill x)) (y := E.eval (A.fill y)) (W.act (x := x) (y := y) A) z

structure OperationDiagram (W : ContextAction E.interpretation) (aside : StationaryOp t s)
    (script : R.Vert → ∀ i, ClosedTerm X True (t i))
    (input : ∀ i, QuiverEvaluation.Diagram R (categoryAt S (t i)))
    (output : QuiverEvaluation.Diagram R (categoryAt S s)) : Prop where
  hasFiniteFibers (j i) : (script j i).HasFiniteFibers True
  entry (i j) : (input i).val j = E.eval (script j i)
  collisionMap (j) : E.eval (aside.join (script j)) = output.val j
  edge (e : R.Edge) : ∃ i : aside.dom,
    (∀ k, k ≠ i.val →
      script (R.left e) k = script (R.right e) k ∧
      (input k).bundledHom e = .one ((input k).val (R.left e))) ∧
    ∃ z : GrassmannH (E.interpretation.complex (script (R.left e) i) (script (R.right e) i)),
      (input i).bundledHom e = E.bundledHom _ _ z ∧
      contextArrow W (aside.partialContext (script (R.left e)) i) z = output.bundledHom e

variable {aside : StationaryOp t s} {script : R.Vert → ∀ i, ClosedTerm X True (t i)}
  {input : ∀ i, QuiverEvaluation.Diagram R (categoryAt S (t i))} {output :
      QuiverEvaluation.Diagram R (categoryAt S s)}

lemma OperationDiagram.comparable (cert : OperationDiagram W aside script input output)
    (v : q.Valid W) (a : LiftedDiagram R S (inputContext t))
    (slots : ∀ i, a.slot i = input i) :
    Isomorphic (a.atArrow aside.arrow) output := by
  have all := funext slots
  subst input
  let leg j i := BundledGrassmannHom.one ((a.slot i).val j)
  have up j : E.Up True (script j) (a.entry j) (leg j) := by
    refine ⟨cert.hasFiniteFibers j, fun i => ?_⟩
    rw [← cert.entry]
    exact IsoFromTo.one _
  refine ⟨fun j => q.opIso aside (script j) (a.entry j) (leg j), ?_, ?_⟩
  · intro j
    rw [← cert.collisionMap]
    exact q.isoFromTo aside (up j)
  intro e
  obtain ⟨i, fix, z, note, out⟩ := cert.edge e
  dsimp only
  rw [← a.left e, ← a.right e, ← out]
  refine v aside i (fun k ne => (fix k ne).1)
    (a.morphism e) (by rw [a.left]; exact up _) (by rw [a.right]; exact up _)
    ?_ z ?_
  · intro k ne
    change CommSquare ((a.slot k).bundledHom e) (.one ((a.slot k).val (R.left e)))
      (.one _) (.one _)
    nth_rw 1 [← (fix k ne).2]
    rw [← (a.slot k).src e, ← (a.slot k).dst e]
    exact CommSquare.verticalId _
  · change CommSquare ((a.slot i).bundledHom e) (E.bundledHom _ _ z)
      (.one ((a.slot i).val (R.left e))) (.one ((a.slot i).val (R.right e)))
    rw [← note, ← (a.slot i).src e, ← (a.slot i).dst e]
    exact CommSquare.verticalId _

lemma OperationDiagram.comparableResolvedTangle (cert : OperationDiagram W aside script input
      output)
    (v : q.Valid W) (full : ∀ i, i ∈ aside.dom) (a : LiftedDiagram R S (inputContext t))
    (slots : ∀ i, a.slot i = input i) :
    Isomorphic (a.diagram.run (S.activeMap (aside.active full))) output := by
  rw [← a.atArrow_active]
  exact cert.comparable v a slots

end QuiverEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.Realization
