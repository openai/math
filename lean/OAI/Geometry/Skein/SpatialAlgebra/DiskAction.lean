import OAI.CategoryTheory.DeterminationOnCohomology
import OAI.Geometry.Skein.CouponArray.LocalEquivalences
import OAI.Geometry.Skein.Cylinder.OperationFamilies
import OAI.Geometry.Skein.DiskEnhancement.GeometricComparison
import OAI.Geometry.Skein.SpatialAlgebra.Envelope
import OAI.Geometry.Skein.SpatialAlgebra.PlacementIsotopy

/-!
Grid evaluations and rigidity of vertical stacking give the required action laws on disks.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  ExoticSphere.Decomposition EnhancedSewing PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

open Cylinder CylinderReparam DiskEnhancement CouponArray CylinderMovie

private theorem bare_join_uniq {Y : Manifold.Collars.OrientedManifold 2}
    {a b : Cylinder.Boundary .bare Y}
    {e : a.tgt = b.src} {f g : JoinOp e} {r : OrderedPair}
    (h : JoinSpec r f) (k : JoinSpec r g) : f = g := by
  apply Insertion.unphased_ext
  · rintro (_|_)
    · rw [h.placeL, k.placeL]
    · rw [h.placeR, k.placeR]
  funext x
  let A := unphasedDecoratedTangle a.signature (x false)
  let B := unphasedDecoratedTangle b.signature (x true)
  have u := defect_inj ((h.charge A B).trans (k.charge A B).symm)
  replace u := congrArg DecoratedTangle.tangle u
  rw [f.underlying_insert, g.underlying_insert] at u
  rw [show (fun i => (CylinderReparam.pair A B i).tangle) = x by funext i; cases i <;> rfl] at u
  exact u

lemma IsLocal.pair_rearg {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
    {X : Bool → Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.CollaredPiece 2}
    {a b : ∀ i, Background h (X i)} {c : Background h Y}
    (f : Insertion a c) (e : a = b) :
    HEq (s.pair (CylinderReparam.reindex f e)) (s.pair f) := by subst b; rfl

variable [IntervalOperations] {F : GlobalDiagram .bare} {s : IsLocal F}

lemma IsLocal.downtown_half (x y z : FrameRow) :
    geometricStack s x y z = s.half (boundaryPair x y) (boundaryPair y z) rfl := by
  unfold geometricStack
  rw [bare_join_uniq (joinSpec ..) (intervalActions.joinSpec ..)]
  exact eq_of_heq (s.pair_rearg (OrderedStack.join rfl .half).op both_eq_inputs)

open scoped MonoidalCategory

lemma IsLocal.bareStackRigid {C : CylinderAlgebra .bare} {A : (DiskEnhancement.point C).Lift}
    {l : DiskCohomologyMap C F}
    (u : StackComparison A s l) (r : A.Rigid) : s.BareStackRigid := by
  intro f d h
  let g (x y : FrameRow) : IdentityLift (GeometricCell F x y) := ⟨f (boundaryPair x y), d _⟩
  let v : StackComparison A s l := {
    step x y := (g x y).endo ≫ u.step x y
    «over» x y := by rw [comp_cohomology, (g x y).cohomology_id, id_comp, u.over]
    square x y z := by
      have k : geometricStack s x y z ≫ (g x z).endo =
          ((g x y).endo ⊗ₘ (g y z).endo) ≫ geometricStack s x y z := by
        rw [IsLocal.downtown_half]
        exact (h _ _ rfl).symm
      rw [← assoc, k, assoc, u.square, ← MonoidalCategory.tensorHom_comp_tensorHom, assoc]
    obj x y := by
      change (u.step x y).obj ∘ (g x y).endo.obj = _
      rw [u.obj, (g x y).obj]; rfl
    iso x y := by
      have := u.iso x y
      suffices ∀ a : IdentityLift (GeometricCell F x y), IsIso (a.endo ≫ u.step x y) from this _
      intro a
      infer_instance
  }
  let := StackComparison.unique (s := s) (l := l) r
  intro a
  obtain ⟨x, y, rfl⟩ : ∃ x y, boundaryPair x y = a :=
    ⟨a.s, a.t, Boundary.bare_ext rfl rfl⟩
  apply (cancel_mono (u.step x y)).mp
  rw [id_comp]
  exact congrArg (fun w => w.step x y) (Subsingleton.elim v u)

end Geometry.Skein.SpatialAlgebra

section
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

open OAI.Geometry.Skein.CouponArray OAI.Geometry.Skein.DiskEnhancement
  OAI.Geometry.Skein.SpatialAlgebra.IsLocal OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.CylinderReparam

variable {v : ArrayAction} {X : BarAlgebra v}
  {F : Geometry.Skein.SpatialAlgebra.GlobalDiagram .bare}
  {s : Geometry.Skein.SpatialAlgebra.IsLocal F}

theorem Geometry.Skein.SpatialAlgebra.RectangularAction.roll_test (k : FamilyComparison s X)
    {D : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop} (stock : DKInvariant D)
    {P : Topology.Prism} {a b} {f : BarFamily P a b} {x y}
    (e : v.Acts f x y) (j : Cell b) (p : P) :
    D (s.insertionMultimap ((v.induce e j).op p)).hom ↔ D (X.barAction e j).map := by
  rw [stock.supportedMap_sq (k.pose e j) (fun _ => dk_of_iso _) (dk_of_iso _),
    Geometry.Skein.SpatialAlgebra.Algebra.partialAction, stock.localize]
  exact s.insertionMultimap_at stock (forgetColors (v.induce e j)).operationFamily p

abbrev Geometry.Skein.SpatialAlgebra.RectangularAction.basepoint := Topology.Prism.unit.point

abbrev Geometry.Skein.SpatialAlgebra.RectangularAction.heightTuple :=
  HeightTuple Topology.Prism.unit

abbrev Geometry.Skein.SpatialAlgebra.RectangularAction.diskTuple (n) :=
  DiskTuple Topology.Prism.unit (Fin n)

abbrev Geometry.Skein.SpatialAlgebra.RectangularAction.edgeAt {a} (x : Layout Topology.Prism.unit a)
    (i : Cell a) :
    DiskEdge :=
  Boundary.bare ((x.frame.edge i).1.conf basepoint) ((x.frame.edge i).2.conf basepoint)

variable {n : ℕ}

structure Geometry.Skein.SpatialAlgebra.RectangularAction.RepresentsPlacement (v : ArrayAction)
    (d : diskTuple n) (f : DiskPlacement n) :
    Prop where
  edge {m} (b : heightTuple m) {x y} (e : v.Acts (d.hitBar b) x y) :
    edgeAt y (0, 0) = f.boundary (fun i =>
      Boundary.bare ((x.frame i 0).conf basepoint) ((x.frame i (Fin.last _)).conf basepoint))
  realizes_placement {m} (b : heightTuple m) {x y} (e : v.Acts (d.hitBar b) x y) :
    Geometry.Skein.Cylinder.Realizes (a := fun i : (v.induce e (0, 0)).used => edgeAt x i)
      (b := edgeAt y (0, 0))
      (fun i => ⟨f.e i.val.1, (b.get i.val.2).get basepoint⟩) 0
      ((v.induce e (0, 0)).op basepoint)

def Geometry.Skein.SpatialAlgebra.RectangularAction.Law (v : ArrayAction) : Prop :=
  ∀ n, ∃ (d : diskTuple n) (f : DiskPlacement n), RepresentsPlacement v d f

def Geometry.Skein.SpatialAlgebra.RectangularAction.ofGrid {m} (x : Fin n → Fin (m+1) →
      Geometry.Skein.TangleCategory.Configuration Geometry.Manifold.Collars.planeDisk)
    (w : ∀ i (j : Fin m), Geometry.Skein.SpatialAlgebra.hasField (Boundary.bare (x i j.castSucc)
          (x i j.succ))) :
    Layout Topology.Prism.unit (n, m) where
  frame i j := VertexLabel.stationary _ (x i j)
  feasible i _ := w i.1 i.2
  pp i := BackgroundPlot.const (Boundary.bare (x i.1 i.2.castSucc) (x i.1 i.2.succ)).signature

lemma Geometry.Skein.SpatialAlgebra.RectangularAction.RepresentsPlacement.reads {atom : Atom}
    {d : diskTuple n} {f : DiskPlacement n}
    (u : RepresentsPlacement v d f) (k : FamilyComparison s X) (t : LocalEquivalences atom X)
      (w : HorizontallyFullyFaithful X) :
    s.DetectsGridAction f where
  chart m x h g order I _ e a b r z play A B R := by
    let y := ofGrid x h
    let c : heightTuple m := OrderedTuple.stationary _ ⟨g, fun {_ _} => order _ _⟩
    have act : v.Acts (d.hitBar c) y _ := rfl
    let r' := v.induce act (0, 0)
    have full (i) : i ∈ r'.used := by
      rw [show r'.used = _ from v.used act (0, 0)]
      exact d.hit c i _
    let j : r'.used ≃ Fin n × Fin m :=
      ⟨Subtype.val, fun i => ⟨i, full i⟩, fun _ => rfl, fun _ => rfl⟩
    have equiv {D : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop} (p : DKInvariant D) :
        D (s.insertionMultimap z).hom ↔ D (X.barAction act (0, 0)).map := by
      rw [s.actOnObjects_change p play (u.realizes_placement c act) (j.trans e)
        (fun i => A i.val.1 i.val.2) (B.trans (u.edge c act).symm)
        (fun i => R i.val.1 i.val.2), roll_test k p]
    rw [equiv coherentEnd_invariant, equiv qff_invariant]
    refine ⟨t.barAction act _, ?_⟩
    rintro rfl
    exact w d c act

lemma CategoryTheory.DG.MarkedDG.coherentEnd_void {X Y : MarkedDG}
    (h : IsEmpty X.Obj) (a : X ⟶ Y) : CoherentEnd a :=
  coherentEnd_pure Height.cohomological a (s := id) (fun _ r => r)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)

theorem Geometry.Skein.SpatialAlgebra.RectangularAction.Law.existsFaithfulGrid {atom : Atom}
    (l : Law v)
    (k : FamilyComparison s X) (t : LocalEquivalences atom X) (w : HorizontallyFullyFaithful X) :
      s.ExistsFaithfulGrid := by
  intro n
  obtain ⟨d, f, u⟩ := l n
  exact ⟨f, (u.reads k t w).faithfulGrid coherentEnd_void⟩

end

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  ExoticSphere.Decomposition EnhancedSewing PhasedTangle

open IsLocal Cylinder

variable {h : PhaseMode} {F : GlobalDiagram h}

structure DiskActionLaws (s : IsLocal F) : Prop where
  respectsDiskTests : RespectsDiskTests F
  cover : CoverGeneratedLocal F
  fullyFaithfulPlacements : s.FullyFaithfulPlacements
  coherentDisjointPlacements : s.CoherentDisjointPlacements
  stackRigid : s.StackRigid
  places (n : ℕ) : Nonempty (DiskPlacement n)

theorem DiskActionLaws.into {s : IsLocal F} (u : DiskActionLaws s)
    (Y : Manifold.Collars.OrientedManifold 2) (r : DiskDecomposition Y) :
    Nonempty (Manifold.Collars.OrientedEmbedding Y Manifold.Collars.planeDisk) :=
  (u.places r.n).map r.place

theorem hasField_raise {b : DiskEdge} (c : hasField b) :
    ∃ a : Cylinder.Boundary h Manifold.Collars.planeDisk, a.forget = b ∧ hasField a := by
  cases h with
  | bare => exact ⟨b, Boundary.bare_ext rfl rfl, c⟩
  | lifted =>
    obtain ⟨a, g, e, _⟩ := c.some.flat.extend
    exact ⟨a, e, ⟨g.act⟩⟩

variable {S : PhasePair}

lemma PhasePair.DiskGenerated.equivalenceOnEdges (t : S.DiskGenerated) (h : PhaseMode) :
    (S.erasing h).EquivalenceOnEdges Manifold.Collars.planeDisk := by
  cases h with
  | bare =>
    intro a _
    change DKEquivalence (strict (S.forgetPhaseBackground a.signature))
    exact dk_of_iso _
  | lifted =>
    intro a d
    rw [dk_strict, (S.erasing .lifted).dk_forgetPhase (S.isLocal .lifted) (S.isLocal .bare)]
    let b : DiskTest .lifted := ⟨1, fun _ => a.signature, fun _ => d.some⟩
    exact t.forgetDiskEquivalence b.small

theorem PhasePair.diskActionLaws (t : S.DiskGenerated) (c : S.Covered)
    (n : (S.isLocal .bare).ExistsFaithfulGrid) (p : (S.isLocal .bare).BareStackRigid)
      (h : PhaseMode) :
    DiskActionLaws (S.isLocal h) :=
  have f : (S.isLocal .bare).FullyFaithfulPlacements := n.fullyFaithfulPlacements (c .bare)
  have k := t.equivalenceOnEdges h
  ⟨(t.full h).respectsDiskTests, c h,
    (S.erasing h).fullyFaithfulPlacements (S.isLocal h) (S.isLocal .bare) k f,
    (S.erasing h).coherentDisjointPlacements (S.isLocal h) (c h) (c .bare) k f n,
    (S.erasing h).stackRigid (S.isLocal h) p empty_ext k (fun _ => hasField_raise),
    fun m => ⟨(n m).choose⟩⟩

end Geometry.Skein.SpatialAlgebra

end

end OAI
