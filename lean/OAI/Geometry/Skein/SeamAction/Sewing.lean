import OAI.CategoryTheory.DG.GrassmannH.PairingIdentities
import OAI.CategoryTheory.DG.KernelCorrespondence.Basic
import OAI.CategoryTheory.DG.SegalKernel.DerivedPairings
import OAI.Geometry.Skein.SeamAction.ReflectionData
import OAI.Geometry.Skein.SeamAction.SideActions

/-!
Sewing actions compose vertically and admit comparison with an identity cylinder.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.ShiftedBarComparison

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

abbrev BoundaryPiece.front {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y)
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  P.moduleAction E true

abbrev Cutting.WholeModule {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
    (S : Cutting P Q) (r : PhasedCategories) (h : PhaseMode) :=
  CategoryTheory.BigradedDG.Morita.LeftModule (r.closedCategory h S.whole)

structure SewingAction (m : D.Reflection) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) extends ReflectionData m E where
  segal {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) : (P.front E).Segal
  pairingData {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q) :
    KernelCorrespondence (m.diskAction.closedCategory h S.whole) positiveCount (P.front E) (Q.front E)
  test {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q) {p : SurfacePoints h Y}
      (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (z : MarkedObject E (S.wholeContext h))
      (eq : toReflectionData.joint S x y = z) :
    (pairingData S).FiberMark p z.wire (y.label, x.label)
  jointAction {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)
      {M : S.WholeModule m.diskAction h} {U : SegalKernel (Q.front E) (P.front E)}
      (s : (pairingData S).Corresponds M U) (p : SurfacePoints h Y) :
    FiberComparison (toReflectionData.indexedModule S p) (positiveCount p) (SegalKernel.bimoduleAt U (.one p)) M
  announced {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)
      {M : S.WholeModule m.diskAction h} {U : SegalKernel (Q.front E) (P.front E)}
      (s : (pairingData S).Corresponds M U) {p : SurfacePoints h Y}
      (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (jointAction S s p).fiberMap x y = s.alpha (test S x y _ rfl)

  link {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
      {S : Cutting P Q} {T : Cutting P' Q'} (w : CutEmbedding k S T) {j : SurfacePoints h Y → SurfacePoints h Y'}
      (t : PushesMarkings k id id j) :
    KernelCorrespondence.BaseChange (pairingData S) (pairingData T) (w.inducedGluingMap m.diskAction h).bimodule
      (w.west.moduleAction t E true) (w.east.moduleAction t E true)
  adapt {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
      {S : Cutting P Q} {T : Cutting P' Q'} (w : CutEmbedding k S T) {j : SurfacePoints h Y → SurfacePoints h Y'}
      (t : PushesMarkings k id id j) {p : SurfacePoints h Y}
      {x : P.pieceLabel E p} {y : Q.pieceLabel E p} {z : MarkedObject E (S.wholeContext h)}
      {x' : P'.pieceLabel E (j p)} {y' : Q'.pieceLabel E (j p)} {z' : MarkedObject E (T.wholeContext h)}
      {q : (w.inducedGluingMap m.diskAction h).bimodule.grassmannH z.wire z'.wire}
      (e : toReflectionData.joint S x y = z) (e' : toReflectionData.joint T x' y' = z')
      (hx : w.west.mapLabel (t p) x = x')
      (hy : w.east.mapLabel (t p) y = y')
      (hq : HEq ((w.inducedGluingMap m.diskAction h).grassmannMark z.wire) q) :
    (link w t).CompatibleMarks (test S x y z e) (test T x' y' z' e') q

variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

namespace SewingAction

variable (r : SewingAction m E)

variable (S : Cutting P Q) {p : SurfacePoints h Y}
  {M N : S.WholeModule m.diskAction h} {U V : SegalKernel (Q.front E) (P.front E)}
  (s : (r.pairingData S).Corresponds M U) (o : (r.pairingData S).Corresponds N V)
  (x : P.pieceLabel E p) (y : Q.pieceLabel E p)

abbrev pairLabel :=
  r.test S x y _ rfl

abbrev evaluatePair (a : SegalKernel.VertexClass U p y.label x.label) :
    M.grassmannH (gluingSystem.join S.split p (P.shiftWest x.wire) y.wire) () :=
  s.toModuleClass (r.pairLabel S x y) a

lemma jointAction_sp (a : SegalKernel.VertexClass U p y.label x.label) :
    (r.jointAction S s p).grassmann x y a = r.evaluatePair S s x y a := by
  unfold FiberComparison.grassmann
  rw [r.announced]
  rfl

lemma evaluatePair_bij : Function.Bijective (r.evaluatePair S s x y) :=
  s.toModuleClass_bij _

lemma evaluatePair_exchange (f : DerivedHom M N) (a : SegalKernel.VertexClass U p y.label x.label) :
    DerivedHom.mapGrassmannH f (r.evaluatePair S s x y a) =
      r.evaluatePair S o x y (SegalKernel.mapVertexClass (s.homEquiv o f) a) :=
  s.toModuleClass_homEquiv _ o f a

lemma evaluatePair_test
    (a : SegalKernel.VertexClass U p y.label x.label)
    (z : MarkedObject E (S.wholeContext h)) (e : r.toReflectionData.joint S x y = z) :
    HEq (r.evaluatePair S s x y a) (s.toModuleClass (r.test S x y z e) a) := by
  subst z
  rfl

abbrev vacuum :
    (r.pairingData S).FiberMark 0 emptyTangle ((Q.vacuum E).label, (P.vacuum E).label) :=
  r.test S (P.vacuum E) (Q.vacuum E) (S.vacuum E) (r.toReflectionData.joint_vacuum S)

lemma evaluatePair_vacuum (a : SegalKernel.VertexClass U 0 (Q.vacuum E).label (P.vacuum E).label) :
    HEq (r.evaluatePair S s (P.vacuum E) (Q.vacuum E) a) (s.toModuleClass (r.vacuum S) a) :=
  r.evaluatePair_test S s (P.vacuum E) (Q.vacuum E) a (S.vacuum E)
    (r.toReflectionData.joint_vacuum S)

end SewingAction

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.ShiftedBarComparison

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

open Manifold.TangentOrientation

@[elab_as_elim]
def casesOfNegativeBoundaryOrientation
    {motive : (Y : Manifold.Collars.OrientedManifold 2) →
        (M : Manifold.Collars.OrientedBody Y.toOpenManifold) →
      Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg → Sort*}
    {Y : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
      (e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg)
    (side : ∀ {b : OpenManifold 2} (N : Manifold.Collars.OrientedBody b),
        motive N.frame N N.side.boundaryOrientation) :
    motive Y M e := by
  cases Y with
  | mk B k =>
    change Manifold.Collars.OrientedBody B at M
    have h : (Orientation.boundary M.toRegionOver M.orientation).neg = k :=
      (congrArg AtlasOrientation.neg e).trans (AtlasOrientation.neg_neg _)
    subst k
    exact side M

variable {Y : Manifold.Collars.OrientedManifold 2} {b : OpenManifold 2}

namespace SewingAction

variable (r : SewingAction m E)

/-- Diagonal linear kernel. -/
abbrev identityAction (P : BoundaryPiece Y) :=
  SegalKernel.identity (r.segal P)

section

variable {P : BoundaryPiece Y}
    (S : Cutting P P) {M : S.WholeModule m.diskAction h}
    (s : (r.pairingData S).Corresponds M (r.identityAction P))
    (p : SurfacePoints h Y)

private def identityComparison :
    FiberComparison (r.toReflectionData.indexedModule S p) (positiveCount p)
      (r.toReflectionData.comparisonFamily P p).dg.diagonal M :=
  let i := asIso (SegalKernel.unitComparison (r.segal P) (.one p))
  (r.jointAction S s p).precomp i

private lemma identityComparison_sp (x y : P.pieceLabel E p)
    (a : (r.toReflectionData.comparisonFamily P p).dg.diagonal.grassmannH y.label x.label) :
    (r.identityComparison S s p).grassmann x y a = r.evaluatePair S s x y a := by
  rw [identityComparison, FiberComparison.precomp_grassmann]
  have h :=
    SegalKernel.grassmann_unitComparison (r.segal P) (x := .one p) (a := y.label) (a' := x.label) a
  exact (congrArg (r.jointAction S s p |>.grassmann x y) h).trans (r.jointAction_sp S s x y a)

private theorem identityComparison_cap :
    ∃ e : CapCompare (r.toReflectionData.indexedModule S p) (positiveCount p) M,
      ∀ (x y : P.pieceLabel E p) (a : (m.diskAction.C (endAt P.cell p)).grassmannHom x.wire y.wire),
        mapCap e (P.shiftWest x.wire) y.wire a =
          r.evaluatePair S s x y (GrassmannH.map (r.modelComparison.transferHomology x y) a) := by
  obtain ⟨e, he⟩ := (r.identityComparison S s p).cap_exists
  refine ⟨e, fun x y a => (he x y a).trans ?_⟩
  rw [r.toReflectionData.kappa_cast]
  exact r.identityComparison_sp S s p x y _

end

private def IdentityComparisonExists
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
      {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
    (S : Cutting (BoundaryPiece.ofEast M e) (BoundaryPiece.ofEast M e))
    (d : DoubleModule m.diskAction gluingSystem S.split h) :=
  ∃ s : (r.pairingData S).Corresponds d.prism (r.identityAction (BoundaryPiece.ofEast M e)),
    ∀ (p : SurfacePoints h Y) (x y : (BoundaryPiece.ofEast M e).pieceLabel E p)
      (a : (m.diskAction.C (endAt M p)).grassmannHom x.wire y.wire),
      d.doubleMapSp x.wire.minus y.wire a =
        r.evaluatePair S s x y (GrassmannH.map (r.modelComparison.transferHomology x y) a)

private theorem cap_exists {M : Manifold.Collars.OrientedBody b}
    {Z : Manifold.Collars.OrientedManifold 3}
    (u : Manifold.Collars.OrientedCut Z M.neg M) :
    ∃ d : DoubleModule m.diskAction gluingSystem u h, r.IdentityComparisonExists u.capSpan d := by
  let s := (r.pairingData u.capSpan).moduleOfKernelIso (r.identityAction M.side)
  have k := r.identityComparison_cap u.capSpan s
  exact ⟨⟨_, fun p => (k p).choose⟩, s, fun p x y a => (k p).choose_spec x y a⟩

def cap {M : Manifold.Collars.OrientedBody b} {Z : Manifold.Collars.OrientedManifold 3}
    (u : Manifold.Collars.OrientedCut Z M.neg M) :
    DoubleModule m.diskAction gluingSystem u h :=
  (r.cap_exists u).choose

variable {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
    (S : Cutting (BoundaryPiece.ofEast M e) (BoundaryPiece.ofEast M e))

private theorem identityComparisonExists : r.IdentityComparisonExists S (r.cap S.split) := by
  cases e using casesOfNegativeBoundaryOrientation
  exact (r.cap_exists S.split).choose_spec

def identityIntertwiner :
    (r.pairingData S).Corresponds (r.cap S.split).prism (r.identityAction
        (BoundaryPiece.ofEast M e)) :=
  (r.identityComparisonExists S).choose

lemma doubleMapSp_eq_evaluatePair {p : SurfacePoints h Y} (x y : (BoundaryPiece.ofEast M e).pieceLabel E p)
    (a : (m.diskAction.C (endAt M p)).grassmannHom x.wire y.wire) :
    (r.cap S.split).doubleMapSp x.wire.minus y.wire a =
      r.evaluatePair S (r.identityIntertwiner S) x y (GrassmannH.map
          (r.modelComparison.transferHomology x y) a) :=
  (r.identityComparisonExists S).choose_spec p x y a

end SewingAction

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.ShiftedBarComparison

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

open Manifold.TangentOrientation

variable {Y : Manifold.Collars.OrientedManifold 2} {b : OpenManifold 2} {P Q R : BoundaryPiece Y}

def dualityLaws (r : PhasedCategories) : GluingAdjoints r where
  gluing := gluingSystem
  rightAdjoint s := (r.unrev s).rightAdjointData
  reversalAdjoint s := (r.rev s).rightAdjointData

/-- `CutTriple` from three spans. -/
def seamStitch
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
      {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
    (S : Cutting P (BoundaryPiece.ofEast M e)) (T : Cutting (BoundaryPiece.ofEast M e) R)
    (D : Cutting P R) :
    CutTriple S.whole T.whole D.whole P.neg M R.cell :=
  ⟨S.split, T.split, D.split⟩

namespace SewingAction

variable (r : SewingAction m E)
open OAI.CategoryTheory.DG.SegalKernel

abbrev composeActions (U : SegalKernel (Q.front E) (P.front E))
    (V : SegalKernel (R.front E) (Q.front E)) :=
  compose (r.segal Q) V U

section

variable (S : Cutting P Q) (T : Cutting Q R) (W : Cutting P R)
    {M : S.WholeModule m.diskAction h} {N : T.WholeModule m.diskAction h}
      {H : W.WholeModule m.diskAction h}
    {U : SegalKernel (Q.front E) (P.front E)}
    {V : SegalKernel (R.front E) (Q.front E)}
    (s : (r.pairingData S).Corresponds M U)
    (t : (r.pairingData T).Corresponds N V)
    (w : (r.pairingData W).Corresponds H (r.composeActions U V))
    (p : SurfacePoints h Y)

private def both :
    FiberComparison (r.toReflectionData.indexedModule W p) (positiveCount p)
      (bimoduleAt V (.one p) ⊚ bimoduleAt U (.one p)) H :=
  let i := asIso (compComparison (r.segal Q) V U (.one p))
  (r.jointAction W w p).precomp i

private lemma both_sp (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (z : R.pieceLabel E p)
    (a : VertexClass U p y.label x.label) (b : VertexClass V p z.label y.label) :
    (r.both W w p).grassmann x z (image b ⋈ₕ image a) =
      r.evaluatePair W w x z (pairVertexClasses (r.segal Q) b a) := by
  rw [both, FiberComparison.precomp_grassmann]
  exact r.jointAction_sp W w x z (pairVertexClasses (r.segal Q) b a)

private theorem both_bridge (d : CategoryTheory.BigradedDG.Morita.RightAdjoint
      (Q.reversePiece m.diskAction p)) :
    ∃ e : SeamCompare (r.toReflectionData.indexedModule S p) (r.toReflectionData.indexedModule T p)
        (r.toReflectionData.indexedModule W p) (positiveCount p) d M N H,
      ∀ (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (z : R.pieceLabel E p)
        (a : VertexClass U p y.label x.label) (b : VertexClass V p z.label y.label),
        mapSeam e (P.shiftWest x.wire) (Q.shiftWest y.wire) z.wire
          (r.evaluatePair S s x y a) (r.evaluatePair T t y z b) =
        r.evaluatePair W w x z (pairVertexClasses (r.segal Q) b a) := by
  obtain ⟨e, he⟩ :=
    FiberComparison.seamEquiv_exists (r.jointAction S s p) (r.jointAction T t p) (r.both W w p) d
      (Q.reversePiece_dk p m).1 (fun _ gen z => gen (Q.shiftWest z))
  refine ⟨e, fun x y z a b => ?_⟩
  rw [← r.jointAction_sp, ← r.jointAction_sp T, ← r.both_sp W w p x y z a b]
  exact he x y z a b

end

section

variable {U V : SegalKernel (Q.front E) (P.front E)}
    {S : Cutting P Q} {M : S.WholeModule m.diskAction h}
    (s : (r.pairingData S).Corresponds M U)
    {p : SurfacePoints h Y} (x : P.pieceLabel E p) (y : Q.pieceLabel E p)

lemma evaluatePair_plan (a : VertexClass U p y.label x.label) :
    r.evaluatePair S s x y a =
      r.evaluatePair S ((r.pairingData S).kernelIso M) x y (mapVertexClass s.iso.inv a) := by
  have k := r.evaluatePair_exchange S s ((r.pairingData S).kernelIso M) x y (𝟙 _) a
  rw [DerivedHom.mapGrassmannH_id, KernelCorrespondence.Corresponds.homEquiv_eq,
      CategoryTheory.Functor.map_id, Category.id_comp] at k
  let i := s.iso.inv
  change _ = r.evaluatePair S _ x y (mapVertexClass (i ≫ 𝟙 _) a) at k
  rw [Category.comp_id] at k
  exact k

lemma evaluatePair_also_inv (i : U ≅ V) (a : VertexClass V p y.label x.label) :
    r.evaluatePair S (s.postIso i) x y a = r.evaluatePair S s x y (mapVertexClass i.inv a) := by
  have hi : (s.postIso i).homEquiv s (𝟙 _) = i.inv := by
    rw [KernelCorrespondence.Corresponds.homEquiv_eq, CategoryTheory.Functor.map_id,
        Category.id_comp]
    change (i.inv ≫ s.iso.inv) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have k := r.evaluatePair_exchange S (s.postIso i) s x y (𝟙 _) a
  rw [DerivedHom.mapGrassmannH_id, hi] at k
  exact k

end

private def stackIso
    {U U' : SegalKernel (Q.front E) (P.front E)}
    {V V' : SegalKernel (R.front E) (Q.front E)}
    (i : U ≅ U') (j : V ≅ V') :
    r.composeActions U V ≅ r.composeActions U' V' where
  hom := horizComp (r.segal Q) j.hom i.hom
  inv := horizComp (r.segal Q) j.inv i.inv
  hom_inv_id := by rw [← horizComp_comp, Iso.hom_inv_id, Iso.hom_inv_id, horizComp_id]
  inv_hom_id := by rw [← horizComp_comp, Iso.inv_hom_id, Iso.inv_hom_id, horizComp_id]

variable {A : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary A.toRegionOver A.orientation = Y.orientation.neg}
    (S : Cutting P (BoundaryPiece.ofEast A e)) (T : Cutting (BoundaryPiece.ofEast A e) R)
      (W : Cutting P R)
    (M : S.WholeModule m.diskAction h) (N : T.WholeModule m.diskAction h)

private abbrev compositeAction :=
  r.composeActions ((r.pairingData S).kernel M) ((r.pairingData T).kernel N)

private def CompositeComparisonExists (J : SewnModule (dualityLaws m.diskAction)
      (seamStitch S T W) M N) :=
  ∃ w : (r.pairingData W).Corresponds J.paste (r.compositeAction S T M N),
    ∀ (p : SurfacePoints h Y) (x : P.pieceLabel E p) (y : (BoundaryPiece.ofEast A e).pieceLabel E p)
      (z : R.pieceLabel E p)
      (a : VertexClass ((r.pairingData S).kernel M) p y.label x.label)
      (d : VertexClass ((r.pairingData T).kernel N) p z.label y.label),
      J.pairingSp (P.shiftWest x.wire) z.wire y.wire
        (r.evaluatePair S ((r.pairingData S).kernelIso M) x y a)
        (r.evaluatePair T ((r.pairingData T).kernelIso N) y z d) =
      r.evaluatePair W w x z (pairVertexClasses (r.segal (BoundaryPiece.ofEast A e)) d a)

section

variable {I J Z : Manifold.Collars.OrientedManifold 3} {L C R' : Manifold.Collars.OrientedBody b}
    (u : CutTriple I J Z L C R')
    (M₁ : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h I))
      (N₁ : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h J))

private theorem compositeModule_exists :
    ∃ p : SewnModule (dualityLaws m.diskAction) u M₁ N₁,
      r.CompositeComparisonExists u.pairL u.pairR u.pair M₁ N₁ p := by
  let s := (r.pairingData u.pairL).kernelIso M₁
  let t := (r.pairingData u.pairR).kernelIso N₁
  let w := (r.pairingData u.pair).moduleOfKernelIso (r.compositeAction u.pairL u.pairR M₁ N₁)
  have k :=
    fun p => r.both_bridge u.pairL u.pairR u.pair s t w p ((dualityLaws m.diskAction).rightAdjoint
        (endAt C p))
  exact ⟨⟨_, fun p => (k p).choose⟩, w, fun p x y z a d => (k p).choose_spec x y z a d⟩

def compositeModule : SewnModule (dualityLaws m.diskAction) u M₁ N₁ :=
  (r.compositeModule_exists u M₁ N₁).choose

end

private theorem compositeComparisonExists :
    r.CompositeComparisonExists S T W M N (r.compositeModule (seamStitch S T W) M N) := by
  cases e using casesOfNegativeBoundaryOrientation
  cases P using BoundaryPiece.casesWest
  cases R using BoundaryPiece.casesEast
  exact (r.compositeModule_exists (seamStitch S T W) M N).choose_spec

variable {M N}
    {U : SegalKernel ((BoundaryPiece.ofEast A e).front E) (P.front E)}
    {V : SegalKernel (R.front E) ((BoundaryPiece.ofEast A e).front E)}
    (s : (r.pairingData S).Corresponds M U) (t : (r.pairingData T).Corresponds N V)

def compositeIntertwiner :
    (r.pairingData W).Corresponds (r.compositeModule (seamStitch S T W) M N).paste
      (r.composeActions U V) :=
  (r.compositeComparisonExists S T W M N).choose.postIso (r.stackIso s.iso t.iso)

lemma coupleSp {p : SurfacePoints h Y} (x : P.pieceLabel E p)
    (y : (BoundaryPiece.ofEast A e).pieceLabel E p) (z : R.pieceLabel E p)
    (a : VertexClass U p y.label x.label) (d : VertexClass V p z.label y.label) :
    (r.compositeModule (seamStitch S T W) M N).pairingSp (P.shiftWest x.wire) z.wire y.wire
      (r.evaluatePair S s x y a) (r.evaluatePair T t y z d) =
    r.evaluatePair W (r.compositeIntertwiner S T W s t) x z (pairVertexClasses
        (r.segal (BoundaryPiece.ofEast A e)) d a) := by
  rw [r.evaluatePair_plan s, r.evaluatePair_plan t, compositeIntertwiner, r.evaluatePair_also_inv]
  have hd := mapVertexClass_horizComp (r.segal (BoundaryPiece.ofEast A e)) t.iso.inv s.iso.inv d a
  exact ((r.compositeComparisonExists S T W M N).choose_spec p x y z _ _).trans
    (congrArg (r.evaluatePair W (r.compositeComparisonExists S T W M N).choose x z) hd.symm)

end SewingAction

structure SewingOperations (m : D.Reflection) where
  diagram (h : PhaseMode) : SplitDiagram (TermContext (BoundaryColor h)) DGCat
  sewingAction (h : PhaseMode) : SewingAction m (diagram h)

def SewingOperations.sewing (C : SewingOperations m) : Sewing m.diskAction where
  toGluingAdjoints := dualityLaws _
  doubleModule u h := (C.sewingAction h).cap u
  sewModules u := (C.sewingAction _).compositeModule u

end

end OAI.Geometry.Skein.SeamAction

/-! Vertical change of paste with its entrance formula. -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.ShiftedBarComparison

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

namespace SewingAction

open OAI.CategoryTheory.DG.SegalKernel

variable {b : OpenManifold 2} {I J W : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
    (r : SewingAction m E) (v : CutTriple I J W L M N)

variable {A A' : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h I)}
  {B B' : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h J)}

private abbrev leftIntertwiner (D : CategoryTheory.BigradedDG.Morita.LeftModule
      (m.diskAction.closedCategory h I)) :=
  (r.pairingData v.pairL).kernelIso D

private abbrev rightIntertwiner (D : CategoryTheory.BigradedDG.Morita.LeftModule
      (m.diskAction.closedCategory h J)) :=
  (r.pairingData v.pairR).kernelIso D

private abbrev compositeIntertwinerOfPair (C : CategoryTheory.BigradedDG.Morita.LeftModule
      (m.diskAction.closedCategory h I)) (D : CategoryTheory.BigradedDG.Morita.LeftModule
      (m.diskAction.closedCategory h J)) :=
  r.compositeIntertwiner v.pairL v.pairR v.pair (r.leftIntertwiner v C) (r.rightIntertwiner v D)

variable (f : DerivedHom A A') (g : DerivedHom B B')

private def form :=
  horizComp (r.segal M.side)
    ((r.rightIntertwiner v _).homEquiv (r.rightIntertwiner v _) g)
    ((r.leftIntertwiner v _).homEquiv (r.leftIntertwiner v _) f)

def vertical :
    DerivedHom (r.compositeModule v A B).paste (r.compositeModule v A' B').paste :=
  ((r.compositeIntertwinerOfPair v A B).homEquiv (r.compositeIntertwinerOfPair v A' B')).symm
    (r.form v f g)

private lemma vertical_ex :
    (r.compositeIntertwinerOfPair v A B).homEquiv (r.compositeIntertwinerOfPair v A' B')
      (r.vertical v f g) = r.form v f g :=
  Equiv.apply_symm_apply ..

variable {p : SurfacePoints h M.frame}

private lemma compositeIntertwinerOfPair_sp
    (x : v.leftPage.pieceLabel E p) (y : M.side.pieceLabel E p) (z : v.rightPage.pieceLabel E p)
    (a : VertexClass ((r.pairingData v.pairL).kernel A) p y.label x.label)
    (b : VertexClass ((r.pairingData v.pairR).kernel B) p z.label y.label) :
    (r.compositeModule v A B).pairingSp (v.leftPage.shiftWest x.wire) z.wire y.wire
      (r.evaluatePair v.pairL (r.leftIntertwiner v A) x y a)
      (r.evaluatePair v.pairR (r.rightIntertwiner v B) y z b) =
    r.evaluatePair v.pair (r.compositeIntertwinerOfPair v A B) x z
      (pairVertexClasses (r.segal M.side) b a) :=
  r.coupleSp v.pairL v.pairR v.pair (r.leftIntertwiner v A) (r.rightIntertwiner v B) x y z a b

private lemma atSee
    (x : v.leftPage.pieceLabel E p) (y : M.side.pieceLabel E p) (z : v.rightPage.pieceLabel E p)
    (a : A.grassmannH (gluingSystem.join v.left p (v.leftPage.shiftWest x.wire) y.wire) ())
    (b : B.grassmannH (gluingSystem.join v.right p y.wire.minus z.wire) ()) :
    DerivedHom.mapGrassmannH (r.vertical v f g)
      ((r.compositeModule v A B).pairingSp (v.leftPage.shiftWest x.wire) z.wire y.wire a b) =
    (r.compositeModule v A' B').pairingSp (v.leftPage.shiftWest x.wire) z.wire y.wire
      (DerivedHom.mapGrassmannH f a) (DerivedHom.mapGrassmannH g b) := by
  obtain ⟨a, rfl⟩ := (r.evaluatePair_bij v.pairL (r.leftIntertwiner v A) x y).surjective a
  obtain ⟨b, rfl⟩ := (r.evaluatePair_bij v.pairR (r.rightIntertwiner v B) y z).surjective b
  rw [r.compositeIntertwinerOfPair_sp v x y z a b,
    r.evaluatePair_exchange v.pair (r.compositeIntertwinerOfPair v A B) (r.compositeIntertwinerOfPair v A' B') x z (r.vertical v f g),
    r.vertical_ex, form, mapVertexClass_horizComp]
  rw [r.evaluatePair_exchange v.pairL (r.leftIntertwiner v A) (r.leftIntertwiner v A') x y f a,
    r.evaluatePair_exchange v.pairR (r.rightIntertwiner v B) (r.rightIntertwiner v B') y z g b,
    r.compositeIntertwinerOfPair_sp]

variable (l : EnhancedSewing.PhasedTangle (endAt L p)) (n : EnhancedSewing.PhasedTangle (endAt N p))
  (u : EnhancedSewing.PhasedTangle (endAt M p))

lemma vertical_sp
    (a : A.grassmannH (gluingSystem.join v.left p l u) ())
    (b : B.grassmannH (gluingSystem.join v.right p u.minus n) ()) :
    DerivedHom.mapGrassmannH (r.vertical v f g) ((r.compositeModule v A B).pairingSp l n u a b) =
    (r.compositeModule v A' B').pairingSp l n u (DerivedHom.mapGrassmannH f a)
      (DerivedHom.mapGrassmannH g b) :=
  r.atSee v f g
    (MarkedObject.ofWire E _ (v.leftPage.shiftEast l))
    (MarkedObject.ofWire E _ u) (MarkedObject.ofWire E _ n) a b

lemma vertical_h
    (a : A.cohomology (gluingSystem.join v.left p l u) ())
    (b : B.cohomology (gluingSystem.join v.right p u.minus n) ()) :
    DerivedHom.fiberH (r.vertical v f g) ((r.compositeModule v A B).pairing l n u a b) =
    (r.compositeModule v A' B').pairing l n u (DerivedHom.fiberH f a) (DerivedHom.fiberH g b) :=
  CompatiblePairing.square
    ((r.compositeModule v A B).gradedPairing l n u) ((r.compositeModule v A' B').gradedPairing l n
        u)
    (CompatibleMap.linear (DerivedHom.fiberH f)) (CompatibleMap.linear (DerivedHom.fiberH g))
    (CompatibleMap.linear (DerivedHom.fiberH (r.vertical v f g)))
    (r.vertical_sp v f g l n u)
    a b

end SewingAction

end

end OAI.Geometry.Skein.SeamAction
