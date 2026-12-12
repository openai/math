import OAI.CategoryTheory.DG.CoconeRestriction
import OAI.CategoryTheory.DG.Transposition
import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.SeamAction.ExcisionLaws
import OAI.Geometry.Skein.SeamAction.IncidenceOperations
import OAI.Geometry.Skein.SeamAction.JoiningPieces
import OAI.Geometry.Skein.SurfaceRepresentatives

/-!
A compatible seam action with cups supplies the pairing data for sewing.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option genInjectivity false
set_option genSizeOf false
set_option backward.isDefEq.respectTransparency false

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

namespace Cutting

variable (S : Cutting P Q) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

abbrev pairedPieces (h : PhaseMode) : (S.splitDiagram h).Pair :=
  ⟨(), (), fun _ => trivial⟩

abbrev cutDiagram : SplitDiagram (TermContext (incidenceDiagram h Y).Color) DGCat :=
  (S.pairedPieces h).seam (S.cutFamily.restrictedDiagram E)

abbrev cocone :
    (S.cutDiagram E).barDiagram ⟶
      (Functor.const _).obj (E.obj ctx⟦S.wholeContext h⟧) :=
  (S.cutDiagram E).joinCone trivial

def restrictionMap : PathColor.DiagramMap id (S.cutDiagram E).paths (actionDiagram id E) :=
  .vertical ((S.pairedPieces h).compareAlgebras (S.cutFamily.restrictedDiagram E) ≫
      S.cutFamily.cylinderComparison E)

theorem identityOnMarks_restrictionMap (x) : IsEqToHom ((S.restrictionMap E).app x) :=
  ((S.pairedPieces h).isEqToHom_compareAlgebras (S.cutFamily.restrictedDiagram E) x).comp
    (IsEqToHom.id _)

lemma segal_cofibrant {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (w : E.SegalCof) :
    (S.cutDiagram E).SegalCof :=
  (S.cutFamily.restrictedDiagram_ready w).pull _

end Cutting
end SeamAction

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

namespace Cutting

variable (S : Cutting P Q) (m : Reflection E)

abbrev pairingDiagram (x : VertexString (SurfacePoints h Y)) :
    ((S.cutDiagram E).moduleDiagram.obj x ⟶
      ((Q.moduleAction E true).tensor (P.moduleAction E true).op).obj x) :=
  ((S.pairedPieces h).compareModules (S.cutFamily.restrictedDiagram E)).app x ≫
    ((S.cutFamily.exitMap E true ()).app x ⊗ₘ
      ((S.cutFamily.exitMap E false ()).app x ≫ (P.reversalIso m).app x))

abbrev paired :=
  ((PathColor.unpair _).realize (S.cutDiagram E).paths).comp
    (((S.restrictionMap E).positive.comp ((PathColor.plus _).morphism
            (𝟙 (actionDiagram id E)))).tensor
      ((S.restrictionMap E).negative.comp (PathColor.opComparison (actionDiagramNegative id m))))

section
variable {V : Type} {A B C B' C' B'' C'' : AlgebraDiagram V DGCat}
  {b' : B'.Hom B''} {c' : C'.Hom C''}
  {X : ModuleDiagram A} {Y' : ModuleDiagram B'} {Z' : ModuleDiagram C'}
  {Y'' : ModuleDiagram B''} {Z'' : ModuleDiagram C''}

private def unpack (u : A.Hom (B.tensor C)) (b : B.Hom B') (c : C.Hom C')
    (f : ModuleDiagram.Map (u.comp (b.tensor c)) X (Y'.tensor Z'))
    (g : ModuleDiagram.Map b' Y' Y'') (h : ModuleDiagram.Map c' Z' Z'') :
    ModuleDiagram.Map (u.comp ((b.comp b').tensor (c.comp c'))) X (Y''.tensor Z'') :=
  (f.comp (g.tensor h)).adapt fun x =>
    congrArg (u.app x ≫ ·) (tensorHom_comp_tensorHom (b.app x) (c.app x) (b'.app x) (c'.app x))

end

section
open OAI.CategoryTheory.DG.PathColor
variable {V : Type} {A B C : PathColor.Diagram V}
    {R : ModuleDiagram ((double V).realize A)}
    {Ee : ModuleDiagram ((plus V).realize B)}
    {W : ModuleDiagram ((PathColor.minus V).realize B)}
    {F : ModuleDiagram ((plus V).realize C)}
    {G : ModuleDiagram ((PathColor.minus V).realize C)}
    {H : ModuleDiagram ((plus V).realize C).op}

private def project
    (u : A ⟶ B) (v : B ⟶ C)
    (d : ((PathColor.minus V).realize C).Hom ((plus V).realize C).op)
    (f : ModuleDiagram.Map (splitMap u) R (Ee.tensor W))
    (g : ModuleDiagram.Map ((plus V).morphism v) Ee F)
    (h : ModuleDiagram.Map ((PathColor.minus V).morphism v) W G)
    (j : ModuleDiagram.Map d G H) :
    ModuleDiagram.Map (((unpair V).realize A).comp
      (((DiagramMap.vertical (u ≫ v)).positive.comp ((plus V).morphism (𝟙 C))).tensor
        ((DiagramMap.vertical (u ≫ v)).negative.comp d))) R (F.tensor H) :=
  unpack ((unpair V).realize A) ((plus V).morphism u) ((PathColor.minus V).morphism u)
    f g (h.comp j)

end

def excisionTransform :
    ModuleDiagram.Map (S.paired m) (S.cutDiagram E).moduleDiagram
      ((Q.moduleAction E true).tensor (P.moduleAction E true).op) :=
  Cutting.project ((S.pairedPieces h).compareAlgebras (S.cutFamily.restrictedDiagram E))
    (S.cutFamily.cylinderComparison E) _
    ((S.pairedPieces h).compareModules _) (S.cutFamily.exitMap E true ())
    (S.cutFamily.exitMap E false ()) (P.reversalIso m)

lemma excisionTransform_app (x) : (S.excisionTransform m).app x = S.pairingDiagram m x := rfl

lemma excisionTransform_weak (w : E.Segal) : (S.excisionTransform m).Weak := by
  intro x
  rw [excisionTransform_app, pairingDiagram]
  have := (S.cutFamily.identityOnMarks_exit E true () x).iso
  have := (S.cutFamily.identityOnMarks_exit E false () x).iso
  have := P.reversalIso_iso m x
  have ready : (S.cutFamily.restrictedDiagram E).Segal := w.pull _
  exact WeakEq.comp ((S.pairedPieces h).compareModules_weak ready x) (WeakEq.iso _)

end Cutting
end SeamAction

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

private theorem pasteSq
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

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {j : SurfacePoints h Y → SurfacePoints h Y'}
    {S : Cutting P Q} {T : Cutting P' Q'}
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

namespace CutEmbeddingAt

variable (w : CutEmbedding k S T) (t : PushesMarkings k id id j)

def enter :
    SplitDiagram.BoundaryMap (w.step.change t).toChange (S.cutDiagram E) (T.cutDiagram E) :=
  (w.step.pass t E).boundaryMap (S.pairedPieces h) (fun _ => trivial)

private lemma quad
    {A B C A' B' C' : DGCat}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    {s : A ⟶ B} {m : B ⟶ C} {s' : A' ⟶ B'} {m' : B' ⟶ C'}
    (hs : s ≫ b = a ≫ s')
    (hm : m ≫ c = b ≫ m') :
    a ≫ s' ≫ m' = s ≫ m ≫ c :=
  (congrArg (· ≫ m') hs.symm).trans (congrArg (s ≫ ·) hm.symm)

theorem square :
    (w.enter E t).paths.comp (T.restrictionMap E) =
      (S.restrictionMap E).comp (t.move E) :=
  PathColor.DiagramMap.ext (funext fun x =>
    quad
      ((w.step.pass t E).compareAlgebras_natural (S.pairedPieces h) (fun _ => trivial) x)
      (w.step.cylinderComparison_nat t E x))

variable {E} (m : Reflection E)

theorem pairing (x) :
    (S.excisionTransform m).app x ≫
        (((w.east.moduleAction t E true).tensor (w.west.moduleAction t E true).op).app x) =
      (w.enter E t).moduleDiagram.app x ≫
        (T.excisionTransform m).app (x.relabel j) := by
  have h := pasteSq
    ((w.step.pass t E).compareModules_natural (S.pairedPieces h) (fun _ => trivial) x)
    (w.step.exit_nat t E true () x)
    (w.step.exit_nat t E false () x)
    (w.west.reversalIso_natural t m x)
  exact h

end CutEmbeddingAt
end SeamAction

namespace PairingDescent
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

variable {V W : Type} {j : V → W}
    {X X' : PathColor.Diagram V} {Y Y' : PathColor.Diagram W}
    {A : AlgebraDiagram V DGCat} {B : AlgebraDiagram W DGCat}

abbrev PairedAction.transport (r : PairedAction X' A) (c : PathColor.DiagramMap id X X') :
    PairedAction X A where
  pos := c.positive.comp r.pos
  neg := c.negative.comp r.neg

lemma Commutes.transport
    {r : PairedAction X' A} {s : PairedAction Y' B}
    {g : PathColor.DiagramMap j X' Y'} {a : AlgebraDiagram.Map j A B}
    (e : Commutes r s g a)
    (c : PathColor.DiagramMap id X X') (d : PathColor.DiagramMap id Y Y')
    (f : PathColor.DiagramMap j X Y)
    (w : f.comp d = c.comp g) :
    Commutes (r.transport c) (s.transport d) f a where
  pos x :=
    (congrArg (c.positive.app x ≫ ·) (e.pos x)).trans
      (congrArg (· ≫ s.pos.app (x.relabel j)) (congrArg (fun t => t.positive.app x) w.symm))
  neg x :=
    (congrArg (c.negative.app x ≫ ·) (e.neg x)).trans
      (congrArg (· ≫ s.neg.app (x.relabel j)) (congrArg (fun t => t.negative.app x) w.symm))

namespace ActionDiagram

variable {D : ColorQuiver} (P : ActionDiagram D) (K : PathRepFunctor)
    {i j : D.Index} {X : PathColor.Diagram (D.Colors i)} {Y : PathColor.Diagram (D.Colors j)}
    (c : PathColor.DiagramMap id X (P.pairedDiagram.obj i))

abbrev restricted (hc : (K.map c).Quasi) :
    Restriction P K ((P.pairedAction i).transport c) where
  index := i
  key := id
  actionEmbedding := {
    pathMap := c
    diagramMap := (P.actionDiagram.obj i).refl
    commutes := ⟨fun _ => rfl, fun _ => rfl⟩
    quasi := hc
    ff := fun _ => (DGCat.weakEq_morita _ |>.mp (WeakEq.id _)).1
  }

lemma compatible_restricted
    (hc : (K.map c).Quasi)
    (d : PathColor.DiagramMap id Y (P.pairedDiagram.obj j)) (hd : (K.map d).Quasi)
    (e : D.Edge i j)
    (f : PathColor.DiagramMap (D.mapColors e) X Y)
    (w : f.comp d = c.comp (P.pairedDiagram.map e)) :
    (P.restricted K c hc).Compatible (P.restricted K d hd) f (P.actionDiagram.map e) :=
  ⟨(P.commutes e).transport c d f w,
    e, ⟨.of_eq w, .refl⟩⟩

lemma heq_on
    {A B : DGCat} {f : A ⟶ B} (hf : IsEqToHom f)
    {x y : A.Obj} {u v : B.Obj}
    (r : f.obj x = u) (t : f.obj y = v) (a : GrassmannHomH A x y) :
    HEq a (GrassmannH.arrow (DGCat.on f r t) a) := by
  obtain ⟨rfl, rfl⟩ := hf
  subst u v
  exact heq_of_eq (GrassmannH.arrow_id a).symm

lemma send_trivial
    {U V : PointedTarget} (f : PointedTarget.Map U V) (hf : IsEqToHom f.tgt)
    {a : U.src.Obj} {b : V.src.Obj} (hab : f.src.obj a = b)
    (m : U.PointedHom a) :
    HEq m (f.send hab m) :=
  heq_on hf f.preservesPoint (f.dst hab) m

lemma exists_heq_of_trivial
    {U V : PointedTarget} (f : PointedTarget.Map U V) (hf : IsEqToHom f.tgt)
    {a : U.src.Obj} {b : V.src.Obj} (hab : f.src.obj a = b)
    (m' : V.PointedHom b) :
    ∃ m : U.PointedHom a, HEq m m' := by
  have := hf.iso
  obtain ⟨m, rfl⟩ := (f.send_bijective
    ((DGCat.weakEq_morita _).mp (WeakEq.iso _)).1 hab).surjective m'
  exact ⟨m, send_trivial f hf hab m⟩

variable (hc : (K.map c).Quasi)
  {s : PathColor.SingleEdge (D.Colors i)}
  {a : (s.pointedTarget X).src.Obj} {b : P.pairedDiagram.Source i s}

private lemma align {α : Type*} {x y : α} (w : x = y) (F : α → Type*)
    (d : F y) : ∃ d' : F x, HEq d' d := by
  subst y; exact ⟨d, .rfl⟩

include hc in
private theorem pair_point (hab : (c.compositionMap s).src.obj a = b) :
    ((((P.pairedAction i).transport c).pair.app s.vertexString).obj a) =
      ((P.pairedAction i).pair.app s.vertexString).obj b := by
  subst b
  have h :=
    congrArg (fun z => (z.app s.vertexString).obj a)
      (P.restricted K c hc).actionEmbedding.commutes.pair
  exact h

lemma eval_restricted (p : P.DescendedAction K)
    (hab : (c.compositionMap s).src.obj a = b)
    (hf : IsEqToHom (c.compositionMap s).tgt)
    {m : (s.pointedTarget X).PointedHom a} {m' : P.pairedDiagram.PointedHom i s b}
    {d' : (P.pairedAction i).Pairing s b}
    (hm : HEq m m')
    (shine : EvaluatesPair p i s b m' d') :
    ∃ d : ((P.pairedAction i).transport c).Pairing s a,
      HEq d d' ∧ (P.restricted K c hc).RepresentsPairing p s a m d := by
  obtain ⟨d, hd⟩ := align (pair_point P K c hc hab)
    (fun v => GrassmannHomH ((P.actionDiagram.obj i).obj s.vertexString) v.2 v.1) d'
  refine ⟨d, hd, ?_⟩
  have h : (c.compositionMap s).send hab m = m' :=
    eq_of_heq ((send_trivial (c.compositionMap s) hf hab m).symm.trans hm)
  exact ((P.restricted K c hc).receives_iff p hab h
    ((heq_of_eq (GrassmannH.via_id d)).trans hd)).mpr shine

end ActionDiagram
end PairingDescent

/-! A single assembly of the data for linear transposition across all spans and their changes. -/

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

open PairingDescent

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {K : PathRepFunctor}

/-- Input data across the whole atlas. -/
structure ActionAndDuality (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (K : PathRepFunctor) where
  cups : CoconeRestrictions K
  satisfiesExcision : ExcisionLaws E
  compatible : E.SegalCof
  reflection : Reflection E
  inducedMap : (comparisonDiagram reflection).DescendedAction K

namespace ActionAndDuality

variable (g : ActionAndDuality E K)
    (S : Cutting P Q)

abbrev comparison :=
  ((comparisonDiagram g.reflection).pairedAction Y).transport (S.restrictionMap E)

include g in
theorem quasi : (K.map (S.restrictionMap E)).Quasi :=
  K.quasi (S.segal_cofibrant g.compatible).paths (actionDiagram_ready g.compatible)
    (S.restrictionMap E)
    (fun x =>
      have := (S.identityOnMarks_restrictionMap E x).iso
      WeakEq.iso _)

abbrev restriction : Restriction (comparisonDiagram g.reflection) K (g.comparison S) :=
  (comparisonDiagram g.reflection).restricted K (S.restrictionMap E) (g.quasi S)

/-- Transposition input at a span. -/
def dualityTransposition :
    Transposition ((S.cutDiagram E).algebraRep K) (S.cutDiagram E).moduleDiagram
      (E.obj ctx⟦S.wholeContext h⟧) positiveCount
      (P.moduleAction E true) (Q.moduleAction E true) where
  cocone := g.cups.coaction (S.cocone E)
  diagonalComparison := (g.restriction S).diagonalComparison g.inducedMap
  split := S.excisionTransform g.reflection

theorem good : (g.dualityTransposition S).Hypotheses where
  equivalence :=
    g.cups.regular (c := S.cocone E)
      (S.segal_cofibrant g.compatible)
      (g.satisfiesExcision.rigid S.cutFamily (S.pairedPieces h))
      (g.satisfiesExcision.excises S.cutFamily (S.pairedPieces h))
  repSegal := K.segal (S.segal_cofibrant g.compatible).paths
  moduleSegal := (S.segal_cofibrant g.compatible).segal.moduleDiagram
  algebraSegal := (PathColor.plus (SurfacePoints h Y)).segal (actionDiagram_ready g.compatible).segal
  left := P.moduleAction_segal g.compatible.segal true
  right := Q.moduleAction_segal g.compatible.segal true
  split := S.excisionTransform_weak g.reflection g.compatible.segal

variable {S} {T : Cutting P' Q'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
  {j : SurfacePoints h Y → SurfacePoints h Y'}
    (w : CutEmbedding k S T) (t : PushesMarkings k id id j)

lemma compatible_restrictions :
    (g.restriction S).Compatible (g.restriction T)
      (w.enter E t).paths (t.move E).positive :=
  (comparisonDiagram g.reflection).compatible_restricted K
    (S.restrictionMap E) (g.quasi S) (T.restrictionMap E) (g.quasi T)
    (⟨k, j, t⟩ : SurfaceMap h Y Y')
    (w.enter E t).paths (w.square E t)

lemma tracks :
    (w.enter E t).CompatibleLegs (S.cocone E) (T.cocone E)
      (E.map (w.route h).classArrow.active_singletonMap) :=
  SplitDiagram.BoundaryMap.compatibleLegs_join (w.enter E t) trivial

/-- Changing spans. -/
def change :
    Transposition.Change (E.map (w.route h).classArrow.active_singletonMap)
      (w.west.moduleAction t E true)
      (w.east.moduleAction t E true)
      (g.dualityTransposition S) (g.dualityTransposition T) where
  algebraMap := (w.enter E t).paths.doubled
  repMap := (w.enter E t).algebraRep K
  moduleMap := (w.enter E t).moduleDiagram
  cocone := g.cups.change (w.enter E t) (tracks w t)
  preservesShift := (g.compatible_restrictions w t).degree
  matched := (g.compatible_restrictions w t).diagonalComparison g.inducedMap
  split := w.pairing t g.reflection

end ActionAndDuality
end SeamAction

/-! ## Vertex formulas -/

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {K : PathRepFunctor}
    (S : Cutting P Q)

private lemma vertex_twist
    {A B C X : DGCat}
    (p : X ⟶ A ⊗ B) (p' : X ⟶ A ⊗ B) (f : A ⟶ C)
    (d : X ⟶ B ⊗ A)
    {e : B ⟶ B} {w : A ⟶ A} {i : A ⟶ C}
    (hd : d = p ≫ (β_ _ _).hom)
    (hp : p = p') (he : e = 𝟙 _) (hw : w = 𝟙 _) (hi : i = f) :
    d ≫ (e ⊗ₘ (w ≫ i)) =
      p' ≫ (f ⊗ₘ 𝟙 B) ≫ (β_ _ _).hom := by
  rw [he, hw, hi, id_comp, hd, hp, assoc, BraidedCategory.braiding_naturality]

namespace ActionAndDuality

variable (g : ActionAndDuality E K)

lemma splitFunctor (S : Cutting P Q) (p : SurfacePoints h Y) :
    (g.dualityTransposition S).split.atVertex p =
      E.splitPartition (ContextPartition.first (P.west p) ctx⟦Q.east p⟧) ≫
        (g.reflection.reflectionEquiv (boundaryPieceFlip P false p) ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom := by
  refine (S.excisionTransform_app g.reflection (VertexString.one p)).trans ?_
  exact vertex_twist _ _ (g.reflection.reflectionEquiv (boundaryPieceFlip P false p)) _
    ((S.pairedPieces h).compareModules_vertex (S.cutFamily.restrictedDiagram E) p)
    ((S.cutAction h).rename.peel_pull E _ _)
    (S.cutFamily.exit_east_vertex E () p)
    (S.cutFamily.exit_west_vertex E () p)
    (P.reversalIso_vertex g.reflection p)

private lemma map_congr
    {x y : TermContext (BoundaryColor h)} {f g : x ⟶ y}
    (a : Active f) (b : Active g) (e : f = g) :
    E.map a = E.map b := by
  cases e
  rfl

private lemma gluedMap {d : SplitSeam.{0}}
    (R : CutAction h Y d) (k : d.Pair) (p : d.Node) (h : d.Closed) :
    ((R.rename.preservesSlots.toPreservesCuts.pullObj E).act
      (k.preservesCuts.activeCat.map (Seam.close p h))) =
        E.map ((R.cutting (k.opens h)).pair (R.eye p)).erased := by
  rw [k.close]
  exact map_congr
    (R.rename.preservesSlots.active (SplitSeam.join p (k.opens h)).active)
    ((R.cutting (k.opens h)).pair (R.eye p)).erased
    (R.map_enterZ p (k.opens h))

lemma gluingFunctor (S : Cutting P Q) (p : SurfacePoints h Y) :
    (g.dualityTransposition S).cocone.leg p = E.map (S.pair p).erased :=
  ((S.cutDiagram E).leg_joinCone trivial p).trans
    (gluedMap (S.cutAction h) (S.pairedPieces h) p trivial)

end ActionAndDuality
end SeamAction

namespace SeamAction
open EnhancedSewing PhasedTangle Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Category MonoidalCategory

open PairingDescent

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
    {S : Cutting P Q} {T : Cutting P' Q'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
      {j : SurfacePoints h Y → SurfacePoints h Y'}
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) {K : PathRepFunctor}

namespace CutEmbeddingAt

variable (w : CutEmbedding k S T) (t : PushesMarkings k id id j)

private lemma map_congr
    {x y : TermContext (BoundaryColor h)} {f g : x ⟶ y}
    (a : Active f) (b : Active g) (e : f = g) :
    E.map a = E.map b := by
  cases e; rfl

private lemma baseline
    {s t : CategoryTheory.DG.Seam} {j : s.Change t} {X : SplitDiagram (TermContext s.Color) DGCat}
      {Y : SplitDiagram (TermContext t.Color) DGCat}
    (f : SplitDiagram.BoundaryMap j X Y) (p : s.Node) :
    f.moduleDiagram.atVertex p = f.app ctx⟦.bimodule p p⟧ :=
  rfl

private lemma through
    {d e : SplitSeam} {P : SplitDiagram (TermContext d.Slot) DGCat}
      {Q : SplitDiagram (TermContext e.Slot) DGCat}
    {j : d.Change e} (u : SplitDiagram.SeamMap j P Q) (k : d.Pair) (a)
    (p : d.Node) :
    (u.boundaryMap k a).app ctx⟦.bimodule p p⟧ =
      u.app ctx⟦.west k.west p, .east k.east p⟧ :=
  rfl

private lemma via (p : SurfacePoints h Y) :
    (w.step.pass t E).app ctx⟦.west () p, .east () p⟧ =
      E.map ((w.west.route false (t p)).classArrow.active_pair (w.east.route true
            (t p)).classArrow) :=
  map_congr E (w.step.carry_active t ctx⟦.west () p, .east () p⟧)
    _ (UnaryTerm.Natural.natTransComp_pair (w.step.compatible t) _ _)

set_option maxHeartbeats 450000 in
lemma enter_vertex (p : SurfacePoints h Y) :
    (w.enter E t).moduleDiagram.atVertex p =
      E.map ((w.west.route false (t p)).classArrow.active_pair (w.east.route true
            (t p)).classArrow) :=
  ((baseline (w.enter E t) p).trans
    (through (w.step.pass t E) (S.pairedPieces h) (fun _ => trivial) p)).trans
    (via E w t p)

end CutEmbeddingAt

lemma ActionAndDuality.change_vertex {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (g : ActionAndDuality E K) (w : CutEmbedding k S T)
    (t : PushesMarkings k id id j) (p : SurfacePoints h Y) :
    (g.change w t).moduleMap.atVertex p =
      E.map ((w.west.route false (t p)).classArrow.active_pair (w.east.route true
            (t p)).classArrow) :=
  w.enter_vertex E t p

end SeamAction

end

end OAI.Geometry.Skein
