import OAI.Geometry.Skein.CupCap.Mates
import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Inclusion into the actual cylinder action respects stacking, reversal and passage to mates.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.DGCat OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.TangleCategory OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CupCap
open DG.MarkedDG (strict)
open OAI.Geometry.LittleDisks OAI.Geometry.Skein.CylinderReparam

variable {h : PhaseMode} {M N : Geometry.Manifold.Collars.CollaredPiece 2}
  {D : Bool → Geometry.Manifold.Collars.CollaredPiece 2}
variable {Y : Geometry.Manifold.Collars.OrientedManifold 2} {S : PhasePair} (F : GlobalDiagram h)
variable {b b' : Background h M} {c c' : Background h N} {u u' : (i : Bool) → Background h (D i)}

def reindex (hb : b = b') :
    (actual F b).toCategory ⟶ (actual F b').toCategory :=
  liftToInduced (A := (actual F b').toCategory) id
    (eqToHom (congrArg (fun x => (actual F x).toCategory) hb)) (DecoratedTangle.retag hb)
    (by subst b'; intro; rfl)

instance (hb : b = b') : IsIso (MarkedRepresentation.reindex F hb) := by
  subst b'; change IsIso (𝟙 _); infer_instance

@[reassoc] lemma reindex_push (hb : b = b') (hc : c = c')
    (f : Geometry.Skein.PhasedTangle.Unary b c) :
    push F (f.retag (fun _ => hb) hc) ≫ MarkedRepresentation.reindex F hc.symm =
      MarkedRepresentation.reindex F hb.symm ≫ push F f := by
  subst b'; subst c'; exact (comp_id _).trans (id_comp _).symm

variable {F}

@[reassoc] lemma reindex_unflip (r : Mirror F) (hb : b = b') :
    r.unflip b ≫ opp.map (MarkedRepresentation.reindex F hb) =
      MarkedRepresentation.reindex F (congrArg Background.opposite hb) ≫ r.unflip b' := by
  subst b'
  exact (comp_id _).trans (id_comp _).symm

@[reassoc] lemma reindex_pair (s : IsLocal F) (hu : ∀ i, u i = u' i)
    (hb : b = b') (f : Insertion u b) :
    s.pair (f.retag hu hb) ≫ strict (MarkedRepresentation.reindex F hb.symm) =
      (strict (MarkedRepresentation.reindex F (hu false).symm) ⊗ₘ strict
          (MarkedRepresentation.reindex F (hu true).symm)) ≫
        s.pair f := by
  subst b'; cases funext hu
  change s.pair f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ s.pair f
  rw [id_tensorHom_id, id_comp, comp_id]

@[reassoc] lemma enter_twoAt (R : S.Reflection) (z : Bool → PhasedSite h) {w : PhasedSite h}
    (f : BinaryOp (z false) (z true) w) :
    (R.diskAction.binaryOp f).markedMap ≫ strict (enterPhasedFiber (S.globalDiagram h) w) =
      (strict (enterPhasedFiber (S.globalDiagram h) (z false)) ⊗ₘ strict
          (enterPhasedFiber (S.globalDiagram h) (z true))) ≫
        (S.isLocal h).pair (twoAt z f) := by
  obtain ⟨a, b, rfl⟩ := pairAt_ex z
  rw [R.diskAction_binary_markedMap, (S.isLocal h).phasedBinary_enter]; rfl

variable (R : S.Reflection) (p q r : SurfacePoints h Y)

def enter :
    (labelOperations.cylinderCategory R.diskAction p q).toCategory ⟶
      (actual (S.globalDiagram h) (label p q).signature).toCategory :=
  enterPhasedFiber (S.globalDiagram h) _ ≫ MarkedRepresentation.reindex _ (label_signature p q).symm

instance : IsIso (MarkedRepresentation.enter R p q) := by
  unfold MarkedRepresentation.enter; infer_instance

lemma enter_straight :
    (MarkedRepresentation.enter R p p).obj (labelOperations.straight p) = constantDecoration
      (boundaryOfBeads p) := rfl

def reflection :
    (labelOperations.cylinderCategory R.diskAction p q).toCategory ⟶
      opp.obj (labelOperations.cylinderCategory R.diskAction q p).toCategory :=
  Geometry.Skein.SpatialAlgebra.phasedUnary (S.globalDiagram h) (labelOperations.backtrack p q) ≫
    (R.mirror h).unrev _

lemma reflection_obj : (MarkedRepresentation.reflection R p q).obj = labelOperations.bar := rfl

lemma mirror :
    (labelOperations.mirror R.diskAction p q).markedMap =
      strict (MarkedRepresentation.reflection R p q) := by
  unfold MarkedRepresentation.reflection CylinderOps.mirror
  rw [MarkedDG.marked_comp, R.diskAction_unary_markedMap, R.diskAction_unrev_markedMap, MarkedDG.strict_comp]

lemma reflect (m : Mirror F) (e : Geometry.Skein.Cylinder.Boundary h Y) :
    push F e.unflip ≫ m.unflip e.rev.signature = CupSystem.reflectFun m e :=
  m.unflip_push (c := e.rev.signature) e.unflip

@[reassoc] lemma reflection_enter :
    MarkedRepresentation.reflection R p q ≫ opp.map (MarkedRepresentation.enter R q p) =
      MarkedRepresentation.enter R p q ≫ CupSystem.reflectFun (R.mirror h) (label p q) := by
  unfold MarkedRepresentation.reflection MarkedRepresentation.enter
  erw [opp.map_comp, assoc, Mirror.unrev_enter_assoc, reindex_unflip,
    OAI.Geometry.Skein.SpatialAlgebra.phasedUnary_enter_assoc, labelOperations_backtrack]
  unfold reverseLabels
  erw [reindex_push_assoc _ (label_signature p q) (congrArg Background.opposite
        (label_signature q p))
    (label p q).unflip]
  refine Eq.trans ?_ (assoc _ _ _).symm
  exact congrArg _ (congrArg _ (MarkedRepresentation.reflect (R.mirror h) (label p q)))

lemma enter_mirror (a : labelOperations.cylinderTangle p q) :
    (MarkedRepresentation.enter R q p).obj (labelOperations.bar a) =
      ((MarkedRepresentation.enter R p q).obj a).mirror :=
  DGCat.obj_congr (reflection_enter R p q) a

abbrev chord :=
  (OrderedStack.join (a := label p q) (b := label q r) rfl .half).op

@[reassoc] lemma enter_mul :
    (labelOperations.mul R.diskAction p q r).markedMap ≫ strict (MarkedRepresentation.enter R p r) =
      (strict (MarkedRepresentation.enter R p q) ⊗ₘ strict (MarkedRepresentation.enter R q r)) ≫
        (S.isLocal h).pair (chord p q r) := by
  unfold MarkedRepresentation.enter
  simp only [MarkedDG.strict_comp]
  erw [enter_twoAt_assoc R (composableLabels p q r) (labelOperations.stack p q r),
      labelOperations_stackFamily,
    MarkedRepresentation.reindex_pair (S.isLocal h) (composableLabels_signature p q r) (label_signature p r) (chord p q r),
    ← tensorHom_comp_tensorHom]
  exact (assoc _ _ _).symm

lemma enter_stack [IntervalOperations] (a : labelOperations.cylinderTangle p q)
    (b : labelOperations.cylinderTangle q r) :
    (MarkedRepresentation.enter R p r).obj ((labelOperations.stack p q r).obj a b) =
      Geometry.Skein.CylinderReparam.concat ((MarkedRepresentation.enter R p q).obj a)
        ((MarkedRepresentation.enter R q r).obj b) rfl .half := by
  have h := congrArg (fun u => MarkedDG.Hom.obj u (a, b)) (enter_mul R p q r)
  refine h.trans ((S.isLocal _).pair_obj (chord p q r)
    ((MarkedRepresentation.enter R p q).obj a) ((MarkedRepresentation.enter R q r).obj b) |>.trans ?_)
  rw [concat_orderedStack]
  rfl

lemma enter_mate [IntervalOperations] (a : labelOperations.cylinderTangle p q) :
    (MarkedRepresentation.enter R p p).obj ((labelOperations.stack p q p).obj a
        (labelOperations.bar a)) =
      cupTarget ((MarkedRepresentation.enter R p q).obj a) .half := by
  rw [enter_stack, enter_mirror]

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
