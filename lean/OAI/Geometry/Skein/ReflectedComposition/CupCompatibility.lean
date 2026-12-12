import OAI.Geometry.Skein.ReflectedComposition.GradedComposition

/-!
Evaluation of a symmetric triple compares the cup of a composite with the nested cups of its two
factors. The comparison gives the cup laws for reflected composition.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism}
open MirrorComparison SpatialAlgebra CupCap CylinderReparam
open scoped OAI.CategoryTheory.DG.GrassmannH
attribute [local instance] DGCat.relativeDK

open SpatialAlgebra.Index

lemma operations_eq {x y : Index (allSignatures h)} {f g : x ⟶ y}
    (e : f = g) (i : y.Pos) :
    HEq (operations f i) (operations g i) := by cases e; rfl

lemma spot_operation {x y : Index (allSignatures h)} (f : x ⟶ y) (i : y.Pos) (o : Fin 1) :
    operations (f ≫ projectComponent y i) o = operations f i :=
  Operation.var_sub i _ (Index.disjointUses f)

lemma unused_of_empty_support {x y : Index (allSignatures h)} (f : x ⟶ y)
    (hf : live f = ∅) (i j) :
    i ∉ (operations f j).used := by
  intro w
  have v : i ∈ live f := ⟨j, (Index.routes f i j).mpr w⟩
  rwa [hf] at v

namespace ComposablePair
variable (s : ComposablePair h Y P)

abbrev innerContext := direct.obj (singletonTest s.leftColor).tgt

abbrev outerContext := direct.obj s.outerPair

abbrev tripleContext := direct.obj s.triple

abbrev receiver := boundaryColor Y s.i (.unit s.right.tgt)

private def emptyInclusion : Fin 0 → Fin 1 := Fin.elim0

private lemma strictly : StrictMono emptyInclusion := fun i => Fin.elim0 i

abbrev emptyContext := s.innerContext.pickTo emptyInclusion

lemma blank_emptyContext : IsEmpty (Slot s.emptyContext) :=
  inferInstanceAs (IsEmpty (Fin 0))

abbrev discardInner : s.innerContext ⟶ s.emptyContext :=
  s.innerContext.pick emptyInclusion strictly.injective

lemma discardInner_live : live s.discardInner = ∅ :=
  Set.eq_empty_of_forall_notMem (fun _ ⟨i, _⟩ => Fin.elim0 i)

lemma discardInner_cut : Cuts (𝟙 _) s.discardInner :=
  ⟨proj_id _, s.innerContext.projects_pick emptyInclusion
      strictly, by rw [live_id, discardInner_live, Set.compl_univ]⟩

variable (n : ObjectTuple s.outerContext)

def chooseOuter : s.emptyContext ⟶ s.outerContext :=
  event (𝟙 _) (fun i => Operation.null _ (n i)) (fun _ _ i => Fin.elim0 i)

lemma chooseOuter_active : Active (s.chooseOuter n) := fun i => Fin.elim0 i

abbrev chooseOuterOperation (j : Fin 2) := operations (s.discardInner ≫ s.chooseOuter n) j

abbrev insertOperations :
    (j : Fin 3) → SpatialAlgebra.Operation s.innerContext.colors (s.tripleContext.colors j)
  | 0 => s.chooseOuterOperation n 0
  | 1 => Operation.var _ (0 : Fin 1)
  | 2 => s.chooseOuterOperation n 1

lemma insertOperations_index {j : Fin 3} {i} (h : i ∈ (s.insertOperations n j).used) : j = 1 := by
  have v : live (s.discardInner ≫ s.chooseOuter n) = ∅ := by
    rw [(s.chooseOuter_active n).live_comp, discardInner_live]
  fin_cases j
  · exact False.elim (unused_of_empty_support _ v i (0 : Fin 2) h)
  · rfl
  · exact False.elim (unused_of_empty_support _ v i (1 : Fin 2) h)

def insertOuter : s.innerContext ⟶ s.tripleContext :=
  event (𝟙 _) (s.insertOperations n)
    (fun _ _ _ h h' => (s.insertOperations_index n h).trans (s.insertOperations_index n h').symm)

lemma insertOuter_active : Active (s.insertOuter n) :=
  (Index.active_iff _).mpr (fun i => ⟨(1 : Fin 3), show i = (0 : Fin 1) from
    Subsingleton.elim (α := Fin 1) _ _⟩)

lemma insertOuter_projectInner : s.insertOuter n ≫ direct.map s.projectInner = 𝟙 _ := by
  rw [projectInner, direct_slice]
  refine Index.ext rfl ?_
  intro i; cases Subsingleton.elim (α := Fin 1) i 0
  exact spot_operation (s.insertOuter n) _ _

private lemma slot_of_projection {u : Index (allSignatures h)} {x y : SpacedBoundaries h Y}
    (f : u ⟶ direct.obj x) (p : x ⟶ y) (i : ReflectedComposition.Pos y)
    {q : x ⟶ ReflectedComposition.singleton y i} (e : p ≫ slice y i = q) :
    HEq (operations (f ≫ direct.map p) i)
      (operations (f ≫ direct.map q) (0 : Fin 1)) := by
  refine (heq_of_eq (spot_operation (f ≫ direct.map p) i (0 : Fin 1)).symm).trans ?_
  exact operations_eq (by rw [← e, Functor.map_comp, direct_slice, Category.assoc]) _

private lemma direct_operation {u : Index (allSignatures h)} {x : SpacedBoundaries h Y}
    (f : u ⟶ direct.obj x) (i : ReflectedComposition.Pos x) :
    HEq (operations (f ≫ direct.map (slice x i)) (0 : Fin 1)) (operations f i) :=
  (operations_eq (congrArg (f ≫ ·) (direct_slice _ _)) _).trans
    (heq_of_eq (spot_operation _ _ _))

lemma insertOuter_projectOuter :
    s.insertOuter n ≫ direct.map s.projectOuter = s.discardInner ≫ s.chooseOuter n := by
  refine Index.ext rfl ?_
  intro i; change Fin 2 at i
  fin_cases i
  · exact eq_of_heq ((slot_of_projection (s.insertOuter n) s.projectOuter
          (0 : Fin 2) s.projectOuter_emptyContext).trans
      (direct_operation (s.insertOuter n) (0 : Fin 3)))
  · exact eq_of_heq ((slot_of_projection (s.insertOuter n) s.projectOuter
          (1 : Fin 2) s.projectOuter_one).trans
      (direct_operation (s.insertOuter n) (2 : Fin 3)))

abbrev outerSlotOperation : SpatialAlgebra.Operation s.tripleContext.colors s.receiver.x.color :=
  operations (direct.map s.contractTriple) (0 : Fin 1)

abbrev composeOperation :=
  s.outerSlotOperation.sub (operations (s.insertOuter n)) (Index.disjointUses _)

lemma outerSlot_operation :
    s.outerSlotOperation =
    s.triple_stack.operationFamily.operation s.tripleContext.colors id Function.injective_id :=
  s.triple_stack.operation

lemma outerSlot_used :
    (1 : Fin 3) ∈ s.outerSlotOperation.used := by
  rw [outerSlot_operation, OperationFamily.used_operation]
  exact ⟨_, rfl⟩

lemma outerSlot_leg (p : P) :
    s.outerSlotOperation.leg p s.outerSlot_used =
      s.triple_stack.operationFamily.leg p (1 : Fin 3) :=
  (Operation.leg_congr s.outerSlot_operation p _ _).trans
    (s.triple_stack.operationFamily.leg_operation s.tripleContext.colors id Function.injective_id p
        (1 : Fin 3))

lemma insertOuter_used :
    (0 : Fin 1) ∈ (operations (s.insertOuter n) (1 : Fin 3)).used := rfl

lemma compose_used :
    (0 : Fin 1) ∈ (s.composeOperation n).used :=
  ⟨⟨(1 : Fin 3), s.outerSlot_used⟩, s.insertOuter_used n⟩

lemma insertOuter_leg (p : P) :
    (operations (s.insertOuter n) (1 : Fin 3)).leg p (s.insertOuter_used n) = .id _ _ := rfl

lemma compose_leg (p : P) :
    (s.composeOperation n).leg p (s.compose_used n) =
      s.triple_stack.operationFamily.leg p (1 : Fin 3) :=
  (s.outerSlotOperation.leg_sub _ (Index.disjointUses (s.insertOuter n)) p s.outerSlot_used
      (s.insertOuter_used n)).trans
    ((congrArg (fun x => x.seq (s.outerSlotOperation.leg p s.outerSlot_used))
          (s.insertOuter_leg n p)).trans
      ((Leg.id_seq (s.outerSlotOperation.leg p s.outerSlot_used)).trans (s.outerSlot_leg p)))

lemma evaluate_exists :
    ∃ f : SpatialAlgebra.Unary (doubledColor s.leftColor).x.color s.receiver.x.color,
      f.toArrow = s.insertOuter n ≫ direct.map s.contractTriple ∧
      ∀ p, ((f.op p).placements ()).f = Prod.map id middle.bandMap := by
  obtain ⟨f, h⟩ := (s.composeOperation n).exists_unary (0 : Fin 1) (by
    ext i; cases Subsingleton.elim (α := Fin 1) i 0
    exact ⟨fun _ => rfl, fun _ => s.compose_used n⟩)
  refine ⟨f, Index.ext rfl ?_, ?_⟩
  · intro i; cases Subsingleton.elim (α := Fin 1) i 0; exact h
  · intro p
    have k := (Unary.leg_atInput (u := s.innerContext.colors) _ f p).symm.trans
      ((Operation.leg_congr h p _ _).trans (s.compose_leg n p))
    exact congrArg (fun l => l.embedding.f) k

/-! ## Reading the middle arc -/

variable {F : GlobalDiagram h}

lemma eq_of_split_send_eq (hf : IsLocal F) {x y z : SpacedBoundaries h Y}
    {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    {f g : GradedArrow ((framedDiagram Y F).obj x)}
    (e : GradedArrow.send ((framedDiagram Y F).split c) f =
         GradedArrow.send ((framedDiagram Y F).split c) g) :
    f = g :=
  let j := (actOnObjects_split ((contextProjection Y).cuts c)).1
  GradedArrow.send_ext (hf.labelledDiagram.segal ((contextProjection Y).cuts c)).1
    (j (congrArg GradedArrow.src e))
    (j (congrArg GradedArrow.tgt e)) e

lemma split_insertOuter (u : GradedArrow ((labelledDiagram F).obj s.innerContext)) :
    GradedArrow.send ((framedDiagram Y F).split s.triple_cuts)
      (GradedArrow.send ((labelledDiagram F).map (s.insertOuter_active n)) u) =
    GradedArrow.pair u (GradedArrow.one ((labelledDiagram F).obj s.outerContext) n) :=
  insert_pair ((contextProjection Y).cuts s.triple_cuts) s.discardInner_cut s.blank_emptyContext
    (s.insertOuter_active n) (s.chooseOuter_active n) (s.insertOuter_projectInner n)
      (s.insertOuter_projectOuter n)
    u

lemma evaluate_evaluation
    (f : SpatialAlgebra.Unary (doubledColor s.leftColor).x.color s.receiver.x.color)
    (h : f.toArrow = s.insertOuter n ≫ direct.map s.contractTriple)
    (p : P) :
    (labelledDiagram F).map (s.insertOuter_active n) ≫ (framedDiagram Y F).map
      s.active_contractTriple ≫
        evaluateSingleton s.receiver F p =
    evaluateSingleton (doubledColor s.leftColor) F p ≫ push F (f.op p) := by
  rw [evaluation_unary, ← Category.assoc]
  exact congrArg (· ≫ _) (ReflectedComposition.map_chain (labelledDiagram F) h.symm)

variable (t : ComparisonSpan (framedDiagram Y F)) (d : s.Input t)

abbrev rightLabel := label t s.outerPair (s.second t d)

private lemma evaluation_contractTriple {J : Type*} [Category* J] [HasProjections J]
    {F G : SplitDiagram J DGCat} (w : F ⟶ G)
    {x y z : J} {p : x ⟶ y} (a : Active p)
    {K L : DGCat} {g : GradedArrow (F.obj x)} {m : GradedArrow (F.obj z)}
    (plant : G.obj z ⟶ G.obj x)
    (left : G.obj z ⟶ K) (right : G.obj y ⟶ L) (push : K ⟶ L)
    (h : GradedArrow.send (w.app x) g = GradedArrow.send plant (GradedArrow.send (w.app z) m))
    (k : plant ≫ G.map a ≫ right = left ≫ push) :
    GradedArrow.send (w.app y ≫ right) (GradedArrow.send (F.map a) g) =
      GradedArrow.send push (GradedArrow.send (w.app z ≫ left) m) := by
  rw [GradedArrow.send_comp, send_pack, h, ← GradedArrow.send_comp, ← GradedArrow.send_comp,
    k, GradedArrow.send_comp, GradedArrow.send_comp]

namespace LiftsInnerHom
variable {s t d} {m : s.innerPointedHom t d} {g} (k : s.LiftsInnerHom t d m g)
include k

lemma read (hf : IsLocal F) :
    GradedArrow.send (t.main.app s.triple) g =
      GradedArrow.send ((labelledDiagram F).map (s.insertOuter_active (s.rightLabel t d)))
        (GradedArrow.send (t.main.app (singletonTest s.leftColor).tgt) (gradedArrow m)) :=
  eq_of_split_send_eq hf s.triple_cuts
    ((send_split_one t.main k.split).trans (s.split_insertOuter ..).symm)

lemma read_focused (hf : IsLocal F)
    (f : SpatialAlgebra.Unary (doubledColor s.leftColor).x.color s.receiver.x.color)
    (h : f.toArrow = s.insertOuter (s.rightLabel t d) ≫ direct.map s.contractTriple)
    (p : P) :
    GradedArrow.send (s.evaluateTarget t p) (s.packed t g) =
    GradedArrow.send (push F (f.op p))
      (GradedArrow.send (evaluatePair s.leftColor t.main p) (gradedArrow m)) :=
  evaluation_contractTriple t.main s.active_contractTriple _ _ _ _ (k.read hf)
    (s.evaluate_evaluation _ _ h p)

variable [IntervalOperations]

lemma read_source
    (b : MirrorPair s.rightColor t.main (s.second t d)) (p : P) :
    (GradedArrow.send (s.evaluateTarget t p) (s.packed t g)).src =
    cupTarget (secondValue s.rightColor t.main (s.second t d) p) outer :=
  (congrArg (s.evaluateTarget t p).obj k.packed_src).trans
    (orderedHeights_target t (outerOrderedHeights P) s.rightColor _ b p)

end LiftsInnerHom

variable [IntervalOperations] {r : Mirror F} (e : CupSystem r)
open CylinderMovie

private lemma concat_preserves_cup {Z : Manifold.Collars.OrientedManifold 2}
    {a b : Cylinder.Boundary h Z} (x : DecoratedTangle a.signature)
    (y : DecoratedTangle b.signature)
    (eq : a.tgt = b.src) {z : DecoratedTangle (a.seq b eq).signature}
    (hz : z = CylinderReparam.concat x y eq .half)
    (f : PhasedTangle.Unary (Boundary.unit b.src).signature (Boundary.unit a.src).signature)
    (place : (f.placements ()).f = Prod.map id middle.bandMap)
    {g : GradedArrow (actual F (Boundary.unit a.src).signature).toCategory}
    (source : g.src = cupTarget x outer)
    (read : g = GradedArrow.send (push F f) (GradedArrow.ofH (e.cup y .half))) :
    GradedArrow.Triangle (GradedArrow.ofH (e.cup x outer)) g (GradedArrow.ofH (e.cup z .half)) := by
  subst g
  have hf : f = enclose x eq :=
    Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun (place.trans (enclose_place x eq).symm))
      (fun _ => constantDecoration b.src) (source.trans (enclose_constantDecoration x eq).symm)
  subst z f
  exact factorization_gradedArrow e _ _ _

lemma cupTriangle (hf : IsLocal F) (p : P) :
    s.CupTriangle t e d p := by
  intro b c m hm g k
  obtain ⟨f, h, place⟩ := s.evaluate_exists (s.rightLabel t d)
  exact concat_preserves_cup e
    (secondValue s.rightColor t.main (s.second t d) p)
    (secondValue s.leftColor t.main (s.first t d) p) (s.seam p).symm
    (s.underlying_joint t d p hm.1 b c)
    (f.op p) (place p)
    (k.read_source b p)
    ((k.read_focused hf f h p).trans (congrArg (GradedArrow.send (push F (f.op p))) (hm.representsCup hf p)))

end ComposablePair

theorem cupLaws [IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
    (t : ComparisonSpan (framedDiagram Y F)) (e : CupSystem r)
    (hf : IsLocal F) (_seg : t.E.Segal) :
    CupLaws t e where
  paramChange a p := ⟨_, compatibleTransport_paramChange t a p e hf⟩
  unitDecoration i p := unital t e i p hf
  horizontal i j a s := ⟨_, compatibleTransport_horizontal t e hf i j a s⟩
  reanchor {_} i {_ _} w := ⟨_, compatibleTransport_phaseShift t e hf i w⟩
  stack {P} s := ⟨_, s.balanced t e hf P.point (fun d => s.cupTriangle t d e hf P.point)⟩

end

end OAI.Geometry.Skein.ReflectedComposition
