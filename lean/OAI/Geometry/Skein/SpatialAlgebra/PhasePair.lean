import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases
import OAI.Geometry.Skein.SpatialAlgebra.BinaryAction
import OAI.Geometry.Skein.SpatialAlgebra.Reflection

/-!
Spatial actions on chambers descend to unphased data and transport across orientation reversal.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie TangleCategory
open OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)
variable {A B C : Site} {s t u : PhasedSite h}

/-- Representative with given object function. -/
def toArrowWithObjects {X Y : MarkedDG} (m : X ⟶ Y) (f : X.Obj → Y.Obj)
    (e : ∀ i, m.obj i = f i) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor X.dg Y.dg f :=
  (funext e) ▸ m.rep

lemma toArrowWithObjects_named {X Y : MarkedDG} (m : X ⟶ Y) (f : X.Obj → Y.Obj)
    (e : ∀ i, m.obj i = f i) :
    (toArrowWithObjects m f e).markedMap = m := by
  obtain rfl := funext e
  exact MarkedDG.rep_marked m

def fieldGraph {A B : DGCat} (a : A ⟶ B) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor A.marked.dg B.marked.dg a.obj :=
  CategoryTheory.BigradedDG.Morita.toQuasiFunctor (toFun a)

lemma fieldGraph_ff {A B : DGCat} (a : A ⟶ B) [IsIso a] :
    (fieldGraph a).FullyFaithful :=
  MarkedDG.qff_of_iso (strict a)

section Place

variable (F : GlobalDiagram .bare)

/-- Dg category on site objects (raw tangles). -/
def bareFiber (A : Site) : CategoryTheory.BigradedDG.Morita.IndexedCategory A.obj :=
  (actual F (unphased A)).restrict (unphasedDecoratedTangle (unphased A))

def enterBareFiber (A : Site) :
    (bareFiber F A).toCategory ⟶ (actual F (unphased A)).toCategory :=
  inducedInclusion (A := (actual F (unphased A)).toCategory) (unphasedDecoratedTangle (unphased A))

lemma bareAct_bijective (b : Background .bare M) :
    Function.Bijective (unphasedDecoratedTangle b) :=
  ⟨fun _ _ e => congrArg DecoratedTangle.tangle e,
    fun x => ⟨x.tangle, DecoratedTangle.unphased_ext rfl⟩⟩

instance (A : Site) : IsIso (enterBareFiber F A) :=
  iso_inducedInclusion (A := (actual F (unphased A)).toCategory) _ (bareAct_bijective (unphased A))

def bareUnary (p : UnaryPlacement A B) :
    (bareFiber F A).toCategory ⟶ (bareFiber F B).toCategory :=
  liftToInduced (A := (actual F (unphased B)).toCategory) (unphasedDecoratedTangle (unphased B))
    (enterBareFiber F A ≫ push F (ordinaryUnary p)) p.obj
    (fun _ => rfl)

@[reassoc] lemma bareUnary_enter (p : UnaryPlacement A B) :
    bareUnary F p ≫ enterBareFiber F B =
      enterBareFiber F A ≫ push F (ordinaryUnary p) := rfl

namespace IsLocal
variable {F} (g : IsLocal F)

def bareBinary (p : BinaryPlacement A B C) :
    (bareFiber F A).indexed ⊗ (bareFiber F B).indexed ⟶ (bareFiber F C).indexed :=
  pairAtFiber (g.pair (ordinaryBinary p))
    (enterBareFiber F A) (enterBareFiber F B) (enterBareFiber F C)

@[reassoc] lemma bareBinary_enter (p : BinaryPlacement A B C) :
    g.bareBinary p ≫ strict (enterBareFiber F C) =
      (strict (enterBareFiber F A) ⊗ₘ strict (enterBareFiber F B)) ≫
        g.pair (ordinaryBinary p) :=
  pairAtFiber_comp ..

lemma bareBinary_obj (p : BinaryPlacement A B C) (x : A.obj) (y : B.obj) :
    (g.bareBinary p).obj (x, y) = p.obj x y := by
  unfold bareBinary
  apply pairAtFiber_obj
  exact g.pair_obj (ordinaryBinary p) (unphasedDecoratedTangle (unphased A) x)
    (unphasedDecoratedTangle (unphased B) y)

def places : TangleCategories where
  C := bareFiber F
  one p := fieldGraph (bareUnary F p)
  binaryOp p := toArrowWithObjects (g.bareBinary p) (Function.uncurry p.obj)
    (fun _ => g.bareBinary_obj ..)

lemma places_one (p : UnaryPlacement A B) :
    (g.places.one p).markedMap = strict (bareUnary F p) := rfl

lemma places_two (p : BinaryPlacement A B C) :
    (g.places.binaryOp p).markedMap = g.bareBinary p :=
  toArrowWithObjects_named (g.bareBinary p) (Function.uncurry p.obj) (fun _ => g.bareBinary_obj ..)

end IsLocal
end Place

section PhasedFibers
variable (F : GlobalDiagram h)

/-- Dg category on wires. -/
def phasedFiber (s : PhasedSite h) : CategoryTheory.BigradedDG.Morita.IndexedCategory s :=
  (actual F (site s)).restrict decoratedTangle

def enterPhasedFiber (s : PhasedSite h) :
    (phasedFiber F s).toCategory ⟶ (actual F (site s)).toCategory :=
  inducedInclusion (A := (actual F (site s)).toCategory) decoratedTangle

instance (s : PhasedSite h) : IsIso (enterPhasedFiber F s) :=
  iso_inducedInclusion (A := (actual F (site s)).toCategory) _ (basedTangleEquiv s).bijective

def phasedUnary (p : UnaryOp s t) :
    (phasedFiber F s).toCategory ⟶ (phasedFiber F t).toCategory :=
  liftToInduced (A := (actual F (site t)).toCategory) decoratedTangle
    (enterPhasedFiber F s ≫ push F (PhasedTangle.phasedUnary p)) p.obj
    (fun _ => rfl)

@[reassoc] lemma phasedUnary_enter (p : UnaryOp s t) :
    SpatialAlgebra.phasedUnary F p ≫ enterPhasedFiber F t =
      enterPhasedFiber F s ≫ push F (PhasedTangle.phasedUnary p) := rfl

namespace IsLocal
variable {F} (g : IsLocal F)

def phasedBinary (p : BinaryOp s t u) :
    (phasedFiber F s).indexed ⊗ (phasedFiber F t).indexed ⟶ (phasedFiber F u).indexed :=
  pairAtFiber (g.pair (PhasedTangle.phasedBinary p))
    (enterPhasedFiber F s) (enterPhasedFiber F t) (enterPhasedFiber F u)

@[reassoc] lemma phasedBinary_enter (p : BinaryOp s t u) :
    g.phasedBinary p ≫ strict (enterPhasedFiber F u) =
      (strict (enterPhasedFiber F s) ⊗ₘ strict (enterPhasedFiber F t)) ≫
        g.pair (PhasedTangle.phasedBinary p) :=
  pairAtFiber_comp ..

lemma phasedBinary_obj (p : BinaryOp s t u) (x : EnhancedSewing.PhasedTangle s)
    (y : EnhancedSewing.PhasedTangle t) :
    (g.phasedBinary p).obj (x, y) = p.obj x y := by
  unfold IsLocal.phasedBinary
  apply pairAtFiber_obj
  exact g.pair_obj _ _ _

end IsLocal

variable {F}
namespace Mirror
variable (m : Mirror F)

def rev (s : PhasedSite h) :
    (phasedFiber F s).toCategory ⟶ opp.obj (phasedFiber F s.minus).toCategory :=
  liftToInduced (A := opp.obj (actual F (site s.minus)).toCategory) decoratedTangle
    (enterPhasedFiber F s ≫ m.flip (site s)) PhasedTangle.minus
    (fun _ => rfl)

@[reassoc] lemma rev_enter (s : PhasedSite h) :
    m.rev s ≫ opp.map (enterPhasedFiber F s.minus) =
      enterPhasedFiber F s ≫ m.flip (site s) := rfl

instance (s : PhasedSite h) : IsIso (m.rev s) := by
  have : IsIso (m.rev s ≫ opp.map (enterPhasedFiber F s.minus)) := by
    rw [m.rev_enter]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (opp.map (enterPhasedFiber F s.minus))

end Mirror
end PhasedFibers

namespace ForgetPhase
variable {F : GlobalDiagram h} {G : GlobalDiagram .bare} (e : ForgetPhase F G)

def lower (s : PhasedSite h) :
    (phasedFiber F s).toCategory ⟶ (bareFiber G s.site).toCategory :=
  liftToInduced (A := (actual G (unphased s.site)).toCategory) (unphasedDecoratedTangle
      (unphased s.site))
    (enterPhasedFiber F s ≫ e.forgetPhase (site s)) PhasedTangle.tangle
    (fun _ => rfl)

@[reassoc] lemma lower_enter (s : PhasedSite h) :
    e.lower s ≫ enterBareFiber G s.site =
      enterPhasedFiber F s ≫ e.forgetPhase (site s) := rfl

@[reassoc] lemma lower_uno (p : UnaryOp s t) :
    SpatialAlgebra.phasedUnary F p ≫ e.lower t =
      e.lower s ≫ bareUnary G p.underlying := by
  erw [← cancel_mono (enterBareFiber G _), assoc, assoc, lower_enter,
    bareUnary_enter, phasedUnary_enter_assoc, forgetPhase_push, lower_enter_assoc]
  rfl

@[reassoc] lemma lower_two (g : IsLocal F) (k : IsLocal G) (p : BinaryOp s t u) :
    g.phasedBinary p ≫ strict (e.lower u) =
      (strict (e.lower s) ⊗ₘ strict (e.lower t)) ≫
        k.bareBinary p.underlying :=
  pairAtFiber_natural _ _ _ _ (e.lower_enter s) (e.lower_enter t)
    (e.lower_enter u) (e.pair g k (phasedBinary p))

end ForgetPhase

namespace PhasePair
variable (S : PhasePair)

abbrev places := (S.isLocal .bare).places

abbrev lower (s : PhasedSite h) := (S.erasing h).lower s

instance (s : PhasedSite .bare) : IsIso (S.lower s) := by
  have : IsIso (S.lower s ≫ enterBareFiber _ s.site) := by
    erw [ForgetPhase.lower_enter]
    change IsIso (enterPhasedFiber _ s ≫ S.forgetPhaseBackground (site s))
    infer_instance
  exact IsIso.of_isIso_comp_right _ (enterBareFiber _ s.site)

namespace Reflection
variable {S} (R : S.Reflection)

def diskAction : PhasedCategories where
  emptyBoundaryOps := emptyInsertions
  C := phasedFiber (S.globalDiagram _)
  one p := fieldGraph (SpatialAlgebra.phasedUnary _ p)
  binaryOp p := toArrowWithObjects ((S.isLocal _).phasedBinary p) (Function.uncurry p.obj)
    (fun _ => (S.isLocal _).phasedBinary_obj ..)
  rev s := fieldGraph ((R.mirror _).rev s)
  revFF s := fieldGraph_ff ((R.mirror _).rev s)

lemma diskAction_unary_markedMap (p : UnaryOp s t) :
    (R.diskAction.one p).markedMap = strict (SpatialAlgebra.phasedUnary (S.globalDiagram _) p) :=
      rfl

lemma diskAction_binary_markedMap (p : BinaryOp s t u) :
    (R.diskAction.binaryOp p).markedMap = (S.isLocal _).phasedBinary p :=
  toArrowWithObjects_named ((S.isLocal _).phasedBinary p) (Function.uncurry p.obj)
    (fun _ => (S.isLocal _).phasedBinary_obj ..)

lemma diskAction_rev_markedMap (s : PhasedSite h) :
    (R.diskAction.rev s).markedMap = strict ((R.mirror _).rev s) := rfl

def drop (s : PhasedSite h) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.diskAction.C s)
      (S.places.C s.site) PhasedTangle.tangle :=
  fieldGraph (S.lower s)

lemma drop_named (s : PhasedSite h) : (R.drop s).markedMap = strict (S.lower s) := rfl

lemma drop_ff (s : PhasedSite .bare) :
    (R.drop s).FullyFaithful :=
  fieldGraph_ff (S.lower s)

def forgetUnary (p : UnaryOp s t) :
    ((R.diskAction.one p).compose (R.drop t)).MarkedIso
      ((R.drop s).compose (S.places.one p.underlying)) := by
  apply Classical.choice
  apply MarkedDG.marked_eq.mp
  exact (strict_comp _ _).symm.trans
    ((congrArg strict ((S.erasing h).lower_uno p)).trans (strict_comp _ _))

def forgetBinary (p : BinaryOp s t u) :
    ((R.diskAction.binaryOp p).compose (R.drop u)).MarkedIso
      (((R.drop s).tensor (R.drop t)).compose (S.places.binaryOp p.underlying)) := by
  apply Classical.choice
  apply MarkedDG.marked_eq.mp
  erw [MarkedDG.marked_comp, MarkedDG.marked_comp, MarkedDG.marked_box, diskAction_binary_markedMap,
      IsLocal.places_two]
  exact (S.erasing h).lower_two (S.isLocal h) (S.isLocal .bare) p

structure GaugeDecomposition : Prop where
  orbit (s : PhasedSite .lifted) : NoCompactInteriorComponent s.piece → PhaseDecomposition (R.drop s)
  compress (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    e.Compresses → (R.diskAction.unaryPlacementAction h M N e).FullyFaithful

def reflectionData (v : R.GaugeDecomposition) : PhaseLift S.places where
  phased := R.diskAction
  drop := R.drop
  bare := R.drop_ff
  phaseDecomposition := v.orbit
  forget_unary := R.forgetUnary
  forget_binary := R.forgetBinary
  compress := v.compress

end Reflection
end PhasePair

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {F : GlobalDiagram h}

namespace InverseReflection
variable (F) (r : OrientationChoice)

def restoreOrientation (e : r = givenOrientation) (b : Background h M) :
    (actual F (background r b)).toCategory ⟶ (actual F b).toCategory :=
  liftToInduced (A := (actual F b).toCategory) id
    (eqToHom (congrArg (fun y : Σ M, Background h M => (actual F y.2).toCategory)
          (background_eq r e b)))
    (unact r) (by subst r; intro; rfl)

lemma snap_eq (e : r = givenOrientation) (b : Background h M) :
    restoreOrientation F r e b =
      eqToHom (congrArg (fun y : Σ M, Background h M => (actual F y.2).toCategory)
          (background_eq r e b)) := by
  subst r; rfl

instance (e : r = givenOrientation) (b : Background h M) :
    IsIso (restoreOrientation F r e b) := by rw [snap_eq]; infer_instance

def snapTarget (e : r = givenOrientation) {b : Background h M} {c : Background h N}
    (f : PhasedTangle.Unary b (background r c)) :
    PhasedTangle.Unary b c where
  placements i := ⟨(f.placements i).f, by subst r; exact (f.placements i).preservesOrientation, (f.placements i).inj⟩
  disjoint_ranges := f.disjoint_ranges
  insertRaw x := unraw r (f.insertRaw x)
  pull_insertRaw := f.pull_insertRaw
  insertRaw_eq_off := f.insertRaw_eq_off
  gauges := f.gauges
  gaugeOn := f.gaugeOn
  insert x := unact r (f.insert x)
  underlying_insert _ := congrArg (unraw r) (f.underlying_insert _)
  pull_insert := f.pull_insert
  insert_eq_off := f.insert_eq_off

lemma push_snap (e : r = givenOrientation) {b : Background h M} {c : Background h N}
    (f : PhasedTangle.Unary b (background r c)) :
    push F f ≫ restoreOrientation F r e c = push F (snapTarget r e f) := by
  subst r
  exact comp_id _

abbrev reorientSite (s : PhasedSite h) : PhasedSite h := s.orient (r s.piece)

def backWire (s : PhasedSite h) (x : EnhancedSewing.PhasedTangle (reorientSite r s)) :
    EnhancedSewing.PhasedTangle s :=
  ⟨⟨x.tangle.w, x.tangle.neat, x.tangle.collar, x.tangle.relCompact⟩, x.phase, x.compatiblePhase,
      x.collar, x.compactSupport⟩

def snapPhasedFiber (e : r = givenOrientation) (s : PhasedSite h) :
    (phasedFiber F (reorientSite r s)).toCategory ⟶ (phasedFiber F s).toCategory :=
  liftToInduced (A := (actual F (site s)).toCategory) decoratedTangle
    (enterPhasedFiber F (reorientSite r s) ≫ restoreOrientation F r e (site s))
    (backWire r s) (fun _ => rfl)

instance (e : r = givenOrientation) (s : PhasedSite h) :
    IsIso (snapPhasedFiber F r e s) := by
  subst r
  change IsIso (𝟙 (phasedFiber F s).toCategory)
  infer_instance

end InverseReflection

open InverseReflection hiding act

namespace Mirror
variable (u : Mirror F)

private lemma exchange {A B : DGCat} (f : A ⟶ opInvolution.R.obj B)
    (g : B ⟶ opInvolution.R.obj A) [IsIso g]
    (fg : f ≫ opInvolution.R.map g = opInvolution.step A) :
    g ≫ opInvolution.R.map f = opInvolution.step B := by
  rw [← cancel_mono (opInvolution.R.map (opInvolution.R.map g)), assoc,
    ← opInvolution.R.map_comp, fg, opInvolution.map_step, opInvolution.natural]

def unflip (b : Background h M) :
    (actual F b.opposite).toCategory ⟶ opp.obj (actual F b).toCategory :=
  u.flip b.opposite ≫ opp.map (restoreOrientation F twiceReversed twiceReversed_eq b)

instance (b : Background h M) : IsIso (u.unflip b) := by
  unfold unflip; infer_instance

@[reassoc] lemma flip_unflip (b : Background h M) :
    u.flip b ≫ opp.map (u.unflip b) = opInvolution.step (actual F b).toCategory := by
  unfold unflip
  erw [opp.map_comp, flip_sq_assoc, snap_eq]
  simp only [eqToHom_map, eqToHom_trans, eqToHom_refl, comp_id]

@[reassoc] lemma unflip_push {b : Background h M} {c : Background h N}
    (f : PhasedTangle.Unary b c.opposite) :
    push F f ≫ u.unflip c =
      u.flip b ≫ opp.map (push F (snapTarget twiceReversed twiceReversed_eq
            (c := c) f.opposite)) := by
  unfold unflip
  rw [flip_push_assoc]
  erw [← opp.map_comp, push_snap]

def unrev (s : PhasedSite h) :
    (phasedFiber F s.minus).toCategory ⟶ opp.obj (phasedFiber F s).toCategory :=
  u.rev s.minus ≫ opp.map (snapPhasedFiber F twiceReversed twiceReversed_eq s)

@[reassoc] lemma unrev_enter (s : PhasedSite h) :
    u.unrev s ≫ opp.map (enterPhasedFiber F s) =
      enterPhasedFiber F s.minus ≫ u.unflip (site s) := rfl

instance (s : PhasedSite h) : IsIso (u.unrev s) := by
  unfold unrev; infer_instance

@[reassoc] lemma rev_unrev (s : PhasedSite h) :
    u.rev s ≫ opp.map (u.unrev s) = opInvolution.step (phasedFiber F s).toCategory := by
  rw [← cancel_mono (opp.map (opp.map (enterPhasedFiber F s))), assoc,
    ← opp.map_comp, unrev_enter, opp.map_comp, rev_enter_assoc, flip_unflip]
  exact opInvolution.natural _

@[reassoc] lemma unrev_rev (s : PhasedSite h) :
    u.unrev s ≫ opp.map (u.rev s) = opInvolution.step (phasedFiber F s.minus).toCategory :=
  exchange _ _ (u.rev_unrev s)

end Mirror

namespace PhasePair.Reflection

private abbrev unrevType (R : PhasePair) (s : PhasedSite h)
    (d : Manifold.Cutting.Orientation.Field s.piece.body.inner.domain) :=
  CategoryTheory.BigradedDG.Morita.QuasiFunctor (phasedFiber (R.globalDiagram h) s.minus)
    (phasedFiber (R.globalDiagram h) (s.minus.orient d)).op (PhasedTangle.orient (s := s.minus) d)

private lemma unrev_transport (R : PhasePair) (s : PhasedSite h) (r : OrientationChoice)
    (e : r = givenOrientation)
    (f : (phasedFiber (R.globalDiagram h) s.minus).toCategory ⟶
      opp.obj (phasedFiber (R.globalDiagram h) (reorientSite r s)).toCategory)
    (a : unrevType R s (r s.piece))
    (ha : a.markedMap = MarkedDG.strict f) :
    (Eq.mp (congrArg (unrevType R s) (congrFun e s.piece)) a).markedMap =
      MarkedDG.strict (f ≫ opp.map (snapPhasedFiber (R.globalDiagram h) r e s)) := by
  subst r
  exact ha

lemma diskAction_unrev_markedMap {S : PhasePair} (R : S.Reflection) (s : PhasedSite h) :
    (R.diskAction.unrev s).markedMap = MarkedDG.strict ((R.mirror h).unrev s) :=
  unrev_transport S s twiceReversed twiceReversed_eq ((R.mirror h).rev s.minus)
    (R.diskAction.rev s.minus) (R.diskAction_rev_markedMap s.minus)

end PhasePair.Reflection

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie TangleCategory
open OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} (S : PhasePair) {M N : Manifold.Collars.CollaredPiece 2}
variable {s t u : PhasedSite h}

/-- Erase wires strictly. -/
def down (s : PhasedSite h) :
    (phasedFiber (S.globalDiagram h) s).toCategory ⟶
      (phasedFiber (S.globalDiagram .bare) s.forget).toCategory :=
  liftToInduced (A := (actual (S.globalDiagram .bare) (site s.forget)).toCategory) decoratedTangle
    (enterPhasedFiber _ s ≫ S.forgetPhaseBackground (site s))
    PhasedTangle.forget (fun _ => rfl)

@[reassoc] lemma down_enter (s : PhasedSite h) :
    S.down s ≫ enterPhasedFiber _ s.forget =
      enterPhasedFiber _ s ≫ S.forgetPhaseBackground (site s) := rfl

@[reassoc] lemma down_lower (s : PhasedSite h) :
    S.down s ≫ S.lower s.forget = S.lower s := by
  erw [← cancel_mono (enterBareFiber _ s.site), assoc,
    ForgetPhase.lower_enter, down_enter_assoc]
  change _ ≫ _ ≫ S.forgetPhaseBackground (site s).forget = _
  rw [S.forgetPhaseBackground_forget (site s)]
  exact ((S.erasing h).lower_enter s).symm

instance (s : PhasedSite .bare) : IsIso (S.down s) := by
  have : IsIso (S.down s ≫ S.lower s.forget) := by
    rw [down_lower]; infer_instance
  exact IsIso.of_isIso_comp_right _ (S.lower s.forget)

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)

namespace Reflection
variable {S} (R : S.Reflection)

def forgetfulTransport : PhaseErasure R.diskAction where
  forgetPhase s := fieldGraph (S.down s)

lemma forgetfulTransport_named (s : PhasedSite .lifted) :
    (R.forgetfulTransport.forgetPhase s).markedMap = strict (S.down s) := rfl

@[reassoc] lemma forgetfulTransport_drop (s : PhasedSite .lifted) :
    (R.forgetfulTransport.forgetPhase s).markedMap ≫ (R.drop s.forget).markedMap =
      (R.drop s).markedMap := by
  erw [forgetfulTransport_named, drop_named, drop_named, ← strict_comp, S.down_lower]

def forgetfulTransport_drop_path (s : PhasedSite .lifted) :
    ((R.forgetfulTransport.forgetPhase s).compose (R.drop s.forget)).MarkedIso (R.drop s) :=
  (MarkedDG.marked_eq.mp ((MarkedDG.marked_comp (R.forgetfulTransport.forgetPhase s)
          (R.drop s.forget)).trans
    (R.forgetfulTransport_drop s))).some

lemma forgetfulTransport_drop_h (s : PhasedSite .lifted) {i j : EnhancedSewing.PhasedTangle s}
    (x : (R.diskAction.C s).cohomHom i j) :
    (R.drop s.forget).mapCohomology ((R.forgetfulTransport.forgetPhase s).mapCohomology x) =
      (R.drop s).mapCohomology x :=
  ((R.forgetfulTransport.forgetPhase s).compose_h _ x).symm.trans
    ((R.forgetfulTransport_drop_path s).map x)

end Reflection

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair
