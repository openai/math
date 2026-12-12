import OAI.CategoryTheory.DG.LiftingActionClasses
import OAI.Geometry.Skein.SeamAction.GluingSquares

/-!
Evaluation of inserted pairs is natural in the seam diagram and compatible with its excision cocone.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing Collar
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.PathColor.SingleEdge

variable {h : PhaseMode} {E F : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {p : SurfacePoints h Y}

/-! ## The vertex -/

def reversedLabel (x : P.pieceLabel E p) : MarkedObject E (P.west p) :=
  (boundaryPieceReverse P true p x.closedExpression).markedObject E

private lemma reversedLabel_turn (m : Reflection E) (x : P.pieceLabel E p) :
    (m.activePlacementPage P p).obj (reversedLabel x).label = x.label := by
  rw [← x.label_eq]
  exact m.reflectionEquiv_closedExpression (boundaryPieceFlip P false p) _ _
    ((congrArg (ClosedExpression.switched · .minus)
      (eq_of_heq (boundaryPieceReverse_sq P true p x.closedExpression)).symm).trans (boundaryPieceReverse_switched ..))

namespace Cutting
variable (S : Cutting P Q)

/-- Pair the reversed label on the first piece with the label on the second. -/
def cutLabel (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    ((S.cutDiagram E).moduleDiagram.atVertex p).Obj :=
  (reversedLabel x).both y

private lemma compareModules_cutLabel (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (((S.pairedPieces h).compareModules (S.cutFamily.restrictedDiagram E)).atVertex p).obj
      (S.cutLabel x y) =
      (y.label, (reversedLabel x).label) := by
  have h := ((S.pairedPieces h).compareModules_vertex (S.cutFamily.restrictedDiagram E) p).trans
    (congrArg (· ≫ (β_ _ _).hom) ((S.cutAction h).rename.peel_pull E _ _))
  exact (DGCat.obj_congr h _).trans
    (congrArg Prod.swap ((reversedLabel x).peel_both y))

lemma excisionTransform_cutLabel (m : Reflection E) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    ((S.excisionTransform m).atVertex p).obj (S.cutLabel x y) = (y.label, x.label) := by
  refine (DGCat.obj_congr (S.excisionTransform_app m (one p)) _).trans ?_
  exact (congrArg (Prod.map id (m.activePlacementPage P p).obj) (S.compareModules_cutLabel x y)).trans
    (congrArg (fun z => (y.label, z)) (reversedLabel_turn m x))

lemma excisionTransform_bijective (m : Reflection E) (w : E.SplitsBijective) (t) :
    Function.Bijective ((S.excisionTransform m).app t).obj := by
  rw [excisionTransform_app, pairingDiagram]
  have := (S.cutFamily.identityOnMarks_exit E true () t).iso
  have := (S.cutFamily.identityOnMarks_exit E false () t).iso
  have := P.reversalIso_iso m t
  have r : (S.cutFamily.restrictedDiagram E).SplitsBijective := fun _ => w _
  have j := r ((S.pairedPieces h).moduleLeg_cuts t)
  exact (DGCat.obj_bijective
    ((S.cutFamily.exitMap E true ()).app t ⊗ₘ
      ((S.cutFamily.exitMap E false ()).app t ≫ (P.reversalIso m).app t))).comp j

end Cutting

/-! ## Naturality in the seam diagram -/

namespace CutFamily

abbrev mapRestricted (R : CutFamily Y) (f : E ⟶ F) :
    R.restrictedDiagram E ⟶ R.restrictedDiagram F :=
  ((R.cutAction h).rename.preservesSlots.toPreservesCuts.pull DGCat).map f

end CutFamily

abbrev BoundaryPiece.reverseMapThrough (P : BoundaryPiece Y) (f : E ⟶ F) (b : Bool)
    (t : VertexString (SurfacePoints h Y)) :
    (P.moduleAction E b).obj t ⟶ (P.moduleAction F b).obj t :=
  ((P.pieceAction h b).morphism f).app t

namespace Cutting
variable (S : Cutting P Q) (f : E ⟶ F)

abbrev cutDiagramMap : S.cutDiagram E ⟶ S.cutDiagram F :=
  ((S.pairedPieces h).preservesCuts.pull DGCat).map (S.cutFamily.mapRestricted f)

lemma cutDiagramMap_atVertex (p : SurfacePoints h Y) :
    (S.cutDiagramMap f).moduleMap.atVertex p = f.app ctx⟦P.west p, Q.east p⟧ :=
  rfl

end Cutting

private lemma identityOnMarks_square
    {J : Type*} [Category* J] [HasProjections J] {X Y : SplitDiagram J DGCat}
    (f : X ⟶ Y) {x y : J} (e : x = y)
    {g : X.obj x ⟶ X.obj y} {g' : Y.obj x ⟶ Y.obj y}
    (b : IsEqToHom g) (b' : IsEqToHom g') :
    g ≫ f.app y = f.app x ≫ g' := by
  subst y
  rw [b.unique (.id _), b'.unique (.id _), id_comp, comp_id]

namespace Cutting
variable (S : Cutting P Q) (f : E ⟶ F)

private lemma splitDiagram_sideChamber (z : OrderedContext (PathColor (SurfacePoints h Y))) :
    (S.cutAction h).rename.functor.obj ((S.pairedPieces h).viaSeam.obj z) =
      (markingDiagram id).obj z :=
  (congrArg (fun r => (S.cutAction h).rename.functor.obj (r.obj z))
    (S.pairedPieces h).viaSeam_eq).trans
    (congrArg (fun r => r.obj z) (S.cutAction h).chord_square)

lemma restrictionMap_natural (z : OrderedContext (PathColor (SurfacePoints h Y))) :
    (S.restrictionMap E).app z ≫ f.app ((markingDiagram id).obj z) =
      (S.cutDiagramMap f).app ((PathColor.seam _).obj z) ≫ (S.restrictionMap F).app z :=
  identityOnMarks_square f (S.splitDiagram_sideChamber z) (S.identityOnMarks_restrictionMap E z)
    (S.identityOnMarks_restrictionMap F z)

end Cutting

private abbrev componentMap {d : SplitSeam.{0}} {X Y : SplitDiagram (TermContext d.Slot) DGCat}
    (f : X ⟶ Y) (b : Bool) (i : d.SideIndex b) (t : VertexString d.Node) :
    (X.part b i).obj t ⟶ (Y.part b i).obj t :=
  ((d.moduleIndex b i).morphism f).app t

private lemma exitMap_natural (R : CutFamily Y) (f : E ⟶ F)
    (b : Bool) (i : (R.splitDiagram h).SideIndex b) (t) :
    (R.exitMap E b i).app t ≫ (R.leaf b i).reverseMapThrough f b t =
      componentMap (R.mapRestricted f) b i t ≫ (R.exitMap F b i).app t := by
  rw [R.exit_eq, R.exit_eq]
  exact f.natural ((R.restriction b i).active t)

open OAI.CategoryTheory.DG.DGCat

variable {m : Reflection E} {n : Reflection F} {f : E ⟶ F}

private lemma rotate_reverseAction_natural (e : m.Keeps n f)
    {x y : TermContext (BoundaryColor h)} {r : x ⟶ (minus h).functor.obj y} (a : Active r) :
    rotate (reverseAction m a) ≫ opp.map (f.app y) =
      f.app x ≫ rotate (reverseAction n a) := by
  symm
  apply DGCat.rotate_sq
  rw [reverseAction, reverseAction, assoc, e.app, ← assoc, ← assoc,
    ← opp.map_comp, ← opp.map_comp, f.natural]

private lemma reversalIso_natural (P : BoundaryPiece Y) (e : m.Keeps n f) (t) :
    (P.reversalIso m).app t ≫ opp.map (P.reverseMapThrough f true t) =
      P.reverseMapThrough f false t ≫ (P.reversalIso n).app t := by
  rw [P.reversalIso_app, P.reversalIso_app]
  exact rotate_reverseAction_natural e _

namespace Cutting

variable (S : Cutting P Q)

private theorem tensor_comp_square
    {X X' A A' B B' C C' D D' Z Z' : DGCat}
    {f : X ⟶ X'} {s : X ⟶ A ⊗ B} {s' : X' ⟶ A' ⊗ B'}
    {a : A ⟶ A'} {b : B ⟶ B'}
    {c : C ⟶ C'} {d : D ⟶ D'} {z : Z ⟶ Z'}
    {i : A ⟶ C} {j : B ⟶ Z} {m : Z ⟶ D}
    {i' : A' ⟶ C'} {j' : B' ⟶ Z'} {m' : Z' ⟶ D'}
    (hs : f ≫ s' = s ≫ (a ⊗ₘ b))
    (hi : i ≫ c = a ≫ i')
    (hj : j ≫ z = b ≫ j')
    (hm : m ≫ d = z ≫ m') :
    (s ≫ (i ⊗ₘ (j ≫ m))) ≫ (c ⊗ₘ d) =
      f ≫ s' ≫ (i' ⊗ₘ (j' ≫ m')) := by
  rw [assoc, tensorHom_comp_tensorHom, hi, assoc, hm,
    ← assoc j z, hj, assoc b,
    ← assoc f, hs, assoc, tensorHom_comp_tensorHom]

lemma excisionTransform_natural (e : m.Keeps n f) (t) :
    (S.excisionTransform m).app t ≫
        (Q.reverseMapThrough f true t ⊗ₘ opp.map (P.reverseMapThrough f true t)) =
      (S.cutDiagramMap f).moduleMap.app t ≫ (S.excisionTransform n).app t := by
  exact tensor_comp_square ((S.cutFamily.mapRestricted f).split ((S.pairedPieces h).moduleLeg_cuts t))
    (exitMap_natural S.cutFamily f true () t)
    (exitMap_natural S.cutFamily f false () t)
    (reversalIso_natural P e t)

end Cutting

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem SeamGrammar.Inset
open _root_.CategoryTheory Category MonoidalCategory

/-! ## Inserting two constants -/

namespace LeftRightSquare

variable {C : Type*} [SubstitutionSystem C] {a d e : C}
    (m : Term ctx⟦⟧ d) (n : Term ctx⟦⟧ e)

private def toEmpty (x : TermContext C) : x ⟶ ctx⟦⟧ :=
  ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

/-- Insert both constants. -/
def insert (a : C) : BarGluing.ActiveMap ctx⟦a⟧ ctx⟦a, d, e⟧ :=
  BarGluing.fork (𝟙 _) (toEmpty _ ≫ constantPair m n) (by
    have h : toEmpty ctx⟦a⟧ = (ContextPartition.leftEmpty ctx⟦a⟧).fst :=
      TermContext.hom_ext fun i => Fin.elim0 i
    have t : Active (constantPair m n) :=
      Active.of_isEmpty (inferInstanceAs (IsEmpty (Fin 0)))
    rw [t.live_comp, h]
    exact (ContextPartition.leftEmpty ctx⟦a⟧).cuts.flip.compl)

variable (E : SplitDiagram (TermContext C) DGCat)

variable (a)

private abbrev emptySlots : IsEmpty (HasSlots.Slot (ctx⟦⟧ : TermContext C)) :=
  inferInstanceAs (IsEmpty (Fin 0))

lemma projection_insert :
    E.act (insert m n a) ≫ E.splitPartition (ContextPartition.first a ctx⟦d,e⟧) =
      DGCat.rightPt _ (E.nullaryObject emptySlots (constantPair m n)) := by
  let c := (ContextPartition.first a ctx⟦d,e⟧).cuts.flip
  let b := ContextPartition.leftEmpty ctx⟦a⟧
  have s : E.act (insert m n a) ≫ E.split c =
      DGCat.leftPt (E.nullaryObject emptySlots (constantPair m n)) _ := by
    have t : Active (constantPair m n) := Active.of_isEmpty emptySlots
    have l := E.natural b.cuts c (insert m n a).active t (Active.id _)
      ((BarGluing.fork_snd ..).trans (congrArg (· ≫ constantPair m n)
        (TermContext.hom_ext fun i => Fin.elim0 i)))
      ((BarGluing.fork_fst ..).trans (comp_id b.snd).symm)
    have point : (E.unit emptySlots).inv ≫ E.map t =
        DGCat.point (E.nullaryObject emptySlots (constantPair m n)) :=
      DGCat.unit_ext rfl
    have k := E.cons b.cuts rfl emptySlots
    rw [← tensorHom_id] at k
    refine l.trans ?_
    rw [E.map_id, DGCat.leftPt, ← point, ← k, assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id_assoc, id_comp]
  change _ ≫ E.split c.flip = _
  rw [E.flip c, ← assoc, s, DGCat.leftPt, assoc,
    BraidedCategory.braiding_naturality, leftUnitor_inv_braiding_assoc]; rfl

private lemma insert_right :
    (insert m n a).underlying ≫ (component a d e).snd = appendConstant a n :=
  TermContext.hom_ext (Fin.cases (substitute_var (0 : Fin 3) (insert m n a).underlying)
    (Fin.cases (substitute_var (2 : Fin 3) (insert m n a).underlying)
      (fun i => Fin.elim0 i)))

variable {a} {e' : C}

lemma insert_east (f : BarGluing.ActiveMap ctx⟦a, e⟧ ctx⟦e'⟧) :
    (insert m n a).underlying ≫ (east d f).underlying =
      appendConstant a n ≫ f.underlying ≫ prependConstant m e' := by
  rw [← assoc]
  refine TermContext.hom_ext (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · refine (BarGluing.fst_term (a := d) (y := ctx⟦e'⟧)
      ((insert m n a).underlying ≫ (east d f).underlying)).symm.trans ?_
    rw [assoc, east, BarGluing.splitMap_fst, ActiveCat.underlying_id, comp_id]
    have h := substitute_var (1 : Fin 3) (insert m n a).underlying
    exact h.trans
      (weakenClosed_substitute (appendConstant a n ≫ f.underlying) m).symm
  · refine (BarGluing.snd_term (a := d) (y := ctx⟦e'⟧)
      ((insert m n a).underlying ≫ (east d f).underlying) (0 : Fin 1)).symm.trans ?_
    rw [assoc, east, BarGluing.splitMap_snd, ← assoc, insert_right]
    exact (substitute_var (0 : Fin 1) (appendConstant a n ≫ f.underlying)).symm

end LeftRightSquare

/-! ## Splitting the loop and evaluating the cocone -/

open OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.PathColor.SingleEdge

private lemma loop_cycle {s : Seam.{0}} (p : s.Node) (o : s.Closed) :
    (loop p).cycle o = Seam.left p p p ≫ Seam.close p o := by
  have h : barMap ((loop p).vertex 0) = Seam.left p p p := by
    apply ActiveCat.Hom.ext
    apply WordGrammar.hom_ext
    intro i
    cases i using Fin.cases
    · funext e; cases e <;> rfl
    · exact Fin.elim0 ‹_›
  rw [← h, ← cycle_one]
  exact (comp_id _).symm.trans ((augmentation s o).naturality ((loop p).vertex 0)).symm

open EnhancedSewing Collar
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

section pair
variable {d : SplitSeam.{0}} (k : d.Pair) (p : d.Node)

private lemma loopSplit_seam (X : SplitDiagram (TermContext d.Slot) DGCat) :
    (k.seam X).loopSplit p =
      X.splitPartition (ContextPartition.first (SplitSeam.Slot.arrow p p) ctx⟦.west k.west p, .east k.east p⟧) := by
  refine X.cuts_arg
    (c := k.preservesCuts.cuts (GapEmbedding.cuts_edges_end (l := loop p) (q := p) ⟨rfl, rfl⟩))
    (c' := (ContextPartition.first (SplitSeam.Slot.arrow p p) ctx⟦.west k.west p, .east k.east p⟧).cuts)
    ?_ ?_
  · apply WordGrammar.hom_ext
    intro i
    refine Fin.cases ?_ (fun i => Fin.elim0 i) i
    funext e; cases e; rfl
  · apply WordGrammar.hom_ext
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) i <;>
      funext e <;> cases e <;> rfl

end pair

private lemma pullObj_splitPartition_first {C : Type*} {D : Type*}
    [SubstitutionSystem C] [SubstitutionSystem D]
    {j : C → D} (r : SubstitutionMap j) (E : SplitDiagram (TermContext D) DGCat) (a b c : C) :
    (r.preservesSlots.toPreservesCuts.pullObj E).splitPartition (ContextPartition.first a ctx⟦b,c⟧) =
      E.splitPartition (ContextPartition.first (j a) ctx⟦j b,j c⟧) :=
  E.cuts_arg
    (c := r.preservesSlots.cuts (ContextPartition.first a ctx⟦b,c⟧).cuts)
    (c' := (r.partition (ContextPartition.first a ctx⟦b,c⟧)).cuts)
    (r.partition_fst _).symm (r.partition_snd _).symm

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
namespace Cutting

variable (S : Cutting P Q)

private lemma loopSplit_cutDiagram (p : SurfacePoints h Y) :
    (S.cutDiagram E).loopSplit p =
      E.splitPartition (ContextPartition.first (intervalColor p p) ctx⟦P.west p,Q.east p⟧) :=
  (loopSplit_seam (S.pairedPieces h) p (S.cutFamily.restrictedDiagram E)).trans
    (pullObj_splitPartition_first (S.cutAction h).rename E _ _ _)

variable {p : SurfacePoints h Y} (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p))

private def insertSides :
    BarGluing.ActiveMap ctx⟦intervalColor p p⟧ ctx⟦intervalColor p p, P.west p, Q.east p⟧ :=
  LeftRightSquare.insert x.closedExpression.erase y.closedExpression.erase _

def insertedPair :
    (S.cutDiagram E).obj (GapEmbedding.edgeContext (loop p)) ⟶
      (S.cutDiagram E).barDiagram.obj (loop p) :=
  E.act (insertSides x y)

lemma insertedPair_loopSplit :
    S.insertedPair x y ≫ (S.cutDiagram E).loopSplit p =
      DGCat.rightPt _ (x.both y) := by
  rw [loopSplit_cutDiagram, x.both_stereo]
  exact LeftRightSquare.projection_insert (d := P.west p) (e := Q.east p) (intervalColor p p)
    x.closedExpression.erase y.closedExpression.erase E

lemma insertedPair_natural
    {F : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (u : E ⟶ F)
    {x' : MarkedObject F (P.west p)} {y' : MarkedObject F (Q.east p)}
    (l : x.closedExpression = x'.closedExpression) (r : y.closedExpression = y'.closedExpression) :
    S.insertedPair x y ≫ u.app ctx⟦intervalColor p p, P.west p, Q.east p⟧ =
      u.app ctx⟦intervalColor p p⟧ ≫ S.insertedPair x' y' := by
  have : insertSides x y = insertSides x' y' := by rw [insertSides,insertSides,l,r]
  rw [insertedPair, insertedPair, this]
  exact u.natural (insertSides x' y').active

private lemma twoSplitDiagrams_cycle {d : SplitSeam.{0}} (k : d.Pair) (R : CutAction h Y d)
    (o : d.Closed) (p : d.Node) (z : SeamNormalization.Depth) :
    (R.twoSplitDiagrams k).map ((loop p).cycle o) =
      LeftRightSquare.east ((R.west k.west).west (R.eye p))
        ((R.east k.east).eastMove (R.eye p) (R.eye p) (z.step true)) ≫
      (R.splitData k o).gluingSystemMove (R.eye p) := by
  rw [loop_cycle, Functor.map_comp, R.splitDiagrams_left k p p p (z.step true),
      R.splitDiagrams_close]

private def insertionMap (z : SeamNormalization.Depth) :
    BarGluing.ActiveMap ctx⟦intervalColor p p, P.west p, Q.east p⟧ ctx⟦S.wholeContext h⟧ :=
  LeftRightSquare.east (P.west p) (Q.eastMove p p (z.step true)) ≫ S.gluingSystemMove p

private lemma cocone_loop (z : SeamNormalization.Depth) :
    (S.cocone E).app (loop p) = E.act (S.insertionMap (p := p) z) :=
  congrArg E.act (twoSplitDiagrams_cycle (S.pairedPieces h) (S.cutAction h) trivial p z)

private lemma insertSides_comp_insertionMap (z : SeamNormalization.Depth) :
    (insertSides x y ≫ S.insertionMap z).underlying = S.inclusion x y z := by
  rw [ActiveCat.underlying_comp, insertSides, insertionMap, ActiveCat.underlying_comp, ← assoc,
      LeftRightSquare.insert_east, inclusion,
    BinaryExpression.erased_right, BinaryExpression.erased_left, assoc, assoc, assoc]
  rfl

lemma insertedPair_cocone (z : SeamNormalization.Depth) :
    S.insertedPair x y ≫ (S.cocone E).app (loop p) =
      E.map (S.inclusion_active x y z) := by
  rw [S.cocone_loop z, insertedPair, ← E.act_comp]
  let v : BarGluing.ActiveMap ctx⟦intervalColor p p⟧ ctx⟦S.wholeContext h⟧ :=
    ⟨_, S.inclusion_active x y z⟩
  exact congrArg E.act (show _ = v from ActiveCat.Hom.ext (S.insertSides_comp_insertionMap x y z))

end Cutting

end

end OAI.Geometry.Skein.SeamAction

/-! ## Lifting the insertion to the cut diagram -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing Collar PairingDescent
open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG.PathColor.SingleEdge

/-! ## Lifting the diagonal pair -/

private lemma transport_lifts_diagonal
    {V : Type} {X Y : PathColor.Diagram V} {A : AlgebraDiagram V DGCat}
    (r : PairedAction Y A) (c : PathColor.DiagramMap id X Y) (t : VertexString V)
    (isEqToHom : IsEqToHom (c.doubled.app t))
    {y : (((PathColor.double V).realize Y).obj t).Obj} {b : (A.obj t).Obj}
    (e : (r.pair.app t).obj y = (b, b)) :
    ∃ x, (c.doubled.app t).obj x = y ∧ ((r.transport c).pair.app t).obj x = (b, b) := by
  have := isEqToHom.iso
  have h : Commutes (r.transport c) r c A.refl :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (DGCat.obj_bijective (c.doubled.app t)).surjective y
  exact ⟨x, rfl, (congrArg (fun f => (f.app t).obj x) h.pair).trans e⟩

variable {h : PhaseMode} {E F : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  {Y : Manifold.Collars.OrientedManifold 2}
    {P Q : BoundaryPiece Y} {p q : SurfacePoints h Y}

namespace Cutting
variable (S : Cutting P Q) (m : Reflection E)

private lemma restrictionMap_lifts_pair (s : PathColor.SingleEdge (SurfacePoints h Y))
    (a : MarkedObject E (intervalColor s.tgt s.src)) (b : MarkedObject E
        (intervalColor s.src s.tgt))
    (l : b.closedExpression = cylinderReverse _ _ a.closedExpression) :
    ∃ x, ((S.restrictionMap E).doubled.app s.vertexString).obj x = a.both b ∧
      ((S.paired m).app s.vertexString).obj x = (b.label, b.label) :=
  transport_lifts_diagonal ((comparisonDiagram m).pairedAction Y) (S.restrictionMap E) s.vertexString
    (S.identityOnMarks_restrictionMap E _)
    (comparisonDiagram_both m s a b l)

private lemma tensor_op_split_injective {V : Type} {A B : AlgebraDiagram V DGCat}
    {X : ModuleDiagram A} {Y : ModuleDiagram B} {t : VertexString V}
    (x : Function.Injective (X.split (.finish t)).obj)
    (y : Function.Injective (Y.split (.finish t)).obj) :
    Function.Injective ((X.tensor Y.op).split (.finish t)).obj := by
  intro _ _ e
  exact Prod.ext (x (congrArg (fun a => (a.1.1, a.2.1)) e))
    (y (congrArg (fun a => (a.1.2, a.2.2)) e))

def HasInsertionLift (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (d : SeamNormalization.Depth)
    (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p)) : Prop :=
  (S.cutDiagram E).HasCompatibleLift (literal q p)
    (S.cutLabel x y) (S.cutLabel (x.one (P.attachEast b d)) (y.one (Q.attachEast b d)))
    ((S.excisionTransform m).app (literal q p).vertexString)
    (((edgeAttachments E).insertion Q d b y).entry, ((edgeAttachments E).insertion P d b x).entry)
    ((S.restrictionMap E).doubled.app (literal q p).vertexString) (a.both b)
    (S.insertedPair (reversedLabel x) y)

private lemma hasInsertionLift_of_splitsBijective (w : E.SplitsBijective)
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (d : SeamNormalization.Depth)
    (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p))
    (l : b.closedExpression = cylinderReverse _ _ a.closedExpression) :
    S.HasInsertionLift m x y d a b := by
  have h : (S.cutDiagram E).SplitsBijective := fun _ => w _
  exact SplitDiagram.hasCompatibleLift_of_splitsBijective h
    (S.excisionTransform m)
    (((edgeAttachments E).insertion Q d b y).tensor ((edgeAttachments E).insertion P d b x).op)
    (tensor_op_split_injective (w _).injective (w _).injective)
    (S.excisionTransform_cutLabel m _ _) (S.excisionTransform_cutLabel m _ _)
    (S.excisionTransform_bijective m w _).injective
    (S.restrictionMap_lifts_pair m (literal q p) a b l)
    (S.insertedPair_loopSplit (reversedLabel x) y)

/-! ## `MarkedObject` naturality -/

section
variable {m}
    (f : E ⟶ F)
    {x : P.pieceLabel E p} {x' : P.pieceLabel F p}

private lemma both_natural
    {i j : BoundaryColor h}
    {a : MarkedObject E i} {b : MarkedObject E j}
    {a' : MarkedObject F i} {b' : MarkedObject F j}
    (ea : a.closedExpression = a'.closedExpression) (eb : b.closedExpression =
        b'.closedExpression) :
    (f.app ctx⟦i, j⟧).obj (a.both b) = a'.both b' := by
  rw [MarkedObject.both, MarkedObject.both, SplitDiagram.nullaryObject_natural, ea, eb]

private lemma reversedLabel_congr (e : x.closedExpression = x'.closedExpression) :
    (reversedLabel x).closedExpression = (reversedLabel x').closedExpression :=
  congrArg (boundaryPieceReverse P true p) e

private lemma cutLabel_natural
    {y : Q.pieceLabel E p} {y' : Q.pieceLabel F p}
    (ex : x.closedExpression = x'.closedExpression) (ey : y.closedExpression =
        y'.closedExpression) :
    ((S.cutDiagramMap f).moduleMap.atVertex p).obj (S.cutLabel x y) = S.cutLabel x' y' := by
  rw [cutDiagramMap_atVertex]
  exact both_natural f (reversedLabel_congr ex) ey

variable (d : SeamNormalization.Depth) {b : MarkedObject E (intervalColor q p)}
  {b' : MarkedObject F (intervalColor q p)}
    (ex : x.closedExpression = x'.closedExpression) (eb : b.closedExpression = b'.closedExpression)
include ex eb

private lemma attachEast_congr :
    (x.one (P.attachEast b d)).closedExpression = (x'.one (P.attachEast b' d)).closedExpression :=
  congrArg₂ (fun u v => ((P.rightAttachment q p (d.step true)).left v).act u) ex eb

private lemma insertion_entry_natural :
    (P.reverseMapThrough f true (literal q p).vertexString).obj
      ((edgeAttachments E).insertion P d b x).entry =
      ((edgeAttachments F).insertion P d b' x').entry := by
  rw [edgeAttachments_entry, edgeAttachments_entry]
  exact both_natural f eb ex

end

private lemma hasInsertionLift_map {m : Reflection E} (f : E ⟶ F) {n : Reflection F} (e : m.Keeps n f)
    {x : P.pieceLabel E p} {y : Q.pieceLabel E p} {d : SeamNormalization.Depth}
    {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}
    {x' : P.pieceLabel F p} {y' : Q.pieceLabel F p}
    {a' : MarkedObject F (intervalColor p q)} {b' : MarkedObject F (intervalColor q p)}
    (ex : x.closedExpression = x'.closedExpression) (ey : y.closedExpression = y'.closedExpression)
    (ea : a.closedExpression = a'.closedExpression) (eb : b.closedExpression = b'.closedExpression)
    (lifted : S.HasInsertionLift m x y d a b) :
    S.HasInsertionLift n x' y' d a' b' :=
  SplitDiagram.HasCompatibleLift.send (S.cutDiagramMap f) lifted
    (Q.reverseMapThrough f true _ ⊗ₘ DGCat.opp.map (P.reverseMapThrough f true _))
    (f.app ctx⟦intervalColor p q, intervalColor q p⟧)
    (S.cutLabel_natural f ex ey)
    (S.cutLabel_natural f (attachEast_congr d ex eb) (attachEast_congr d ey eb))
    (congrArg₂ Prod.mk (insertion_entry_natural f d ey eb) (insertion_entry_natural f d ex eb))
    (both_natural f ea eb)
    (S.excisionTransform_natural e _)
    (S.restrictionMap_natural f _)
    (S.insertedPair_natural (reversedLabel x) y f (reversedLabel_congr ex) ey)

lemma hasInsertionLift_of_reverse
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (d : SeamNormalization.Depth)
    (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p))
    (l : b.closedExpression = cylinderReverse _ _ a.closedExpression) :
    S.HasInsertionLift m x y d a b := by
  obtain ⟨U, r, f, h, e⟩ := m.exists_labeled_reflection
  have lifted := S.hasInsertionLift_of_splitsBijective r h
    (x.closedExpression.markedObject U) (y.closedExpression.markedObject U) d
    (a.closedExpression.markedObject U) (b.closedExpression.markedObject U) l
  exact S.hasInsertionLift_map f e rfl rfl rfl rfl lifted

end Cutting

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.BarGluing.BundledGrassmannHom PairingDescent
open EnhancedSewing Collar Skein CylinderReparam PhasedTangle BallGerm CylinderMovie SpatialAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG.PathColor.SingleEdge

variable {h : PhaseMode} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {Y : Manifold.Collars.OrientedManifold 2} {K : PathRepFunctor} {B : BallOperations}

private lemma adjointPair_eq_unit (s : PathColor.SingleEdge (SurfacePoints h Y))
    (a : MarkedObject E (intervalColor s.tgt s.src)) (b : MarkedObject E
        (intervalColor s.src s.tgt))
    (d : (markedAction E Y).Adj a.mark b.mark) :
    put (adjointPair s a b d) = BundledGrassmannHom.plain d.η :=
  BundledGrassmannHom.ext (seed_pin s E) (inducedPair_eq_composite s a b) (heq_adjointPair s a b d)

variable (g : ActionAndDuality E K) [HasMovieOperations] [IntervalOperations]
  (T : MovieEvaluation B E)

private lemma restrictedComparison_lifts_unit
    {X : PathColor.Diagram (SurfacePoints h Y)}
    (c : PathColor.DiagramMap id X (actionDiagram id E))
    (hc : (K.map c).Quasi) (isEqToHom : ∀ z, IsEqToHom (c.app z))
    (hb : EvaluatesAllPairs g.reflection g.inducedMap T)
    (s : PathColor.SingleEdge (SurfacePoints h Y))
    (a : MarkedObject E (intervalColor s.tgt s.src)) (b : MarkedObject E
        (intervalColor s.src s.tgt))
    (e : b.closedExpression = cylinderReverse _ _ a.closedExpression) (C : T.DualityData a b) :
    (((comparisonDiagram g.reflection).restricted K (i := Y) c hc).diagonalComparison
        g.inducedMap).LiftsClass
      s (c.doubled.app s.vertexString) (a.both b)
      (GrassmannH.one (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
            (E.obj ctx⟦intervalColor s.src s.tgt⟧)) b.label)
      (c.positive.app (loop s.tgt)) (BundledGrassmannHom.plain C.adj.η) :=
  (comparisonDiagram g.reflection).preserves_restricted K (k := Y) c hc g.inducedMap (a := s)
    (a.both b)
    (adjointPair s a b C.adj) (dualPair g.reflection s a b e)
    (hb s a b e C) (isEqToHom _) (heq_dualPair g.reflection s a b e) (adjointPair_eq_unit s a b C.adj)

variable {D : PhasePair} {m : D.Reflection} (l : ReflectionData m E)

omit [HasMovieOperations] [IntervalOperations] in
private lemma prepend_identityOnMarks {A X : DGCat} {u : A ⟶ A}
    (b : IsEqToHom u) {f q : A ⟶ X} (e : f = q) :
    f = u ≫ q := by rw [b.unique (.id _),Category.id_comp,e]

omit [HasMovieOperations] [IntervalOperations] in
private lemma insertedPair_cocone_restriction
    {P Q : BoundaryPiece Y} (S : Cutting P Q)
    {p : SurfacePoints h Y} (x : P.pieceLabel E p) (y : Q.pieceLabel E p)
      (d : SeamNormalization.Depth) :
    S.insertedPair (reversedLabel x) y ≫ (S.cocone E).app (loop p) =
      (S.restrictionMap E).positive.app (loop p) ≫ E.map (S.inclusion_active
          (reversedLabel x) y d) :=
  prepend_identityOnMarks (S.identityOnMarks_restrictionMap E _) (S.insertedPair_cocone
      (reversedLabel x) y d)

theorem edgeAttachments_respectsAttachment (g : ActionAndDuality E K) (l : ReflectionData m E)
    (T : MovieEvaluation B E)
    (hs : g.cups.CompatibleAction) (hb : EvaluatesAllPairs g.reflection g.inducedMap T) :
    (edgeAttachments E).RespectsAttachment g l T := by
  intro Y P Q S p q x y d a b e C
  have h := restrictedComparison_lifts_unit g T (S.restrictionMap E) (g.quasi S)
    (S.identityOnMarks_restrictionMap E) hb (literal q p) a b e C
  exact Transposition.realizesAction_of_hits (S.cocone E) g.cups
    ((g.restriction S).diagonalComparison g.inducedMap) (S.excisionTransform g.reflection) (literal q p)
    ((edgeAttachments E).insertion Q d b y) ((edgeAttachments E).insertion P d b x)
    (GrassmannH.one (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (E.obj ctx⟦intervalColor q p⟧)) b.label)
    (E.map (S.inclusion_active (reversedLabel x) y d)) hs
    (S.hasInsertionLift_of_reverse g.reflection x y d a b e) h
    (S.insertedPair_loopSplit (reversedLabel x) y) (insertedPair_cocone_restriction S x y d)
    (bundledDGHom_degree _ _)

end

end OAI.Geometry.Skein.SeamAction
