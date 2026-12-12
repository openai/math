import OAI.Geometry.Skein.Collar.BoundaryLabels
import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.SewingOperations

/-!
Two surface labels determine the boundary data for the cylinder and its collar placement.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X}
  {t : Set Q.X}
variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y Z : Manifold.Collars.OrientedManifold 2}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {D : Set E} {D' : Set F}

variable {A B : OpenManifold 2}

def labelDisjointPlacements (p : PhasedPoints h A) (q : PhasedPoints h B) :
    PhasedPoints h (A.sum B) where
  points := p.points.ends q.points
  phase := Sum.elim p.phase q.phase
  compatiblePhase := by
    have := A.atlas.I.t1Space A.X
    have := B.atlas.I.t1Space B.X
    have := (A.sum B).atlas.I.t1Space (A.sum B).X
    apply (compatibleField_one_iff (regularFrameAt_spot _)).mp
    let z := disjointUnion (boundaryOfBeads p) (boundaryOfBeads q)
    have eu : z.phase = Sum.elim p.phase q.phase :=
      disjointUnion_u (boundaryOfBeads p) (boundaryOfBeads q)
    have eL : z.phases = 1 := (disjointUnion_L ..).trans (funext fun x => by cases x <;> rfl)
    rw [← eu, ← eL]
    exact z.compatible
  compactSupport := by
    change IsCompact (closure (mulSupport (Sum.elim p.phase q.phase)))
    have e : mulSupport (Sum.elim p.phase q.phase) =
        Sum.inl '' mulSupport p.phase ∪ Sum.inr '' mulSupport q.phase := by
      apply Subset.antisymm
      · rintro (x|x) h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨x, h, rfl⟩
      · rintro _ (⟨_,h,rfl⟩ | ⟨_,h,rfl⟩) <;> exact h
    rw [e, closure_union,
      IsClosedEmbedding.inl.closure_image_eq, IsClosedEmbedding.inr.closure_image_eq]
    exact (p.compactSupport.image continuous_inl).union (q.compactSupport.image continuous_inr)
  emptyDecidable := Classical.propDecidable _

def labelPlus : PointUnionOp := ⟨labelDisjointPlacements⟩

theorem labelPlus_eq (p : PhasedPoints h A) (q : PhasedPoints h B) :
    labelPlus.disjointUnion p q = labelDisjointPlacements p q := by
  unfold PointUnionOp.disjointUnion
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact PhasedPoints.ext
      (spot_ext (by
        change (FramedPoints.empty _).w = ((FramedPoints.empty _).ends (FramedPoints.empty _)).w
        funext x
        simp [FramedPoints.w, FramedPoints.empty, FramedPoints.ends]))
      (funext fun x => by cases x <;> rfl)
  · rfl

def ends : PointUnion where
  toPointUnionOp := labelPlus
  rule p q := by rw [labelPlus_eq]; exact ⟨rfl,rfl⟩

theorem ends_p (p : PhasedPoints h A) (q : PhasedPoints h B) :
    (ends.toPointUnionOp.disjointUnion p q).points = p.points.ends q.points :=
  spot_ext (ends.rule p q).1

theorem ends_disjointUnion [T1Space A.X] [T1Space B.X] [T1Space (A.sum B).X]
    (p : PhasedPoints h A) (q : PhasedPoints h B) :
    boundaryOfBeads (ends.toPointUnionOp.disjointUnion p q) = disjointUnion (boundaryOfBeads p)
      (boundaryOfBeads q) := by
  refine PhasedTangle.Boundary.ext (Field.ext (ends.rule p q).1 ?_) ?_
  · exact (ends.rule p q).2.trans (disjointUnion_u (boundaryOfBeads p) (boundaryOfBeads q)).symm
  · rw [disjointUnion_L]; funext x; cases x <;> rfl

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting EnhancedSewing PhasedTangle

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev label (p q : SurfacePoints h Y) : Cylinder.Boundary h Y :=
  ⟨boundaryOfBeads p, boundaryOfBeads q, rfl⟩

theorem label_signature (p q : SurfacePoints h Y) :
    (label p q).signature = site (ends.atQ p q) := by
  refine Background.ext ?_ rfl
  have : T2Space (Y.toOpenManifold.sum Y.toOpenManifold).X := Y.cylinder.orientedBoundary.hausdorff
  exact (ends_disjointUnion p q).symm

variable {p q : SurfacePoints h Y}

abbrev ofLabel : DecoratedTangle (label p q).signature → DecoratedTangle (site (ends.atQ p q)) :=
  DecoratedTangle.retag (label_signature p q)

abbrev toLabel : DecoratedTangle (site (ends.atQ p q)) → DecoratedTangle (label p q).signature :=
  DecoratedTangle.retag (label_signature p q).symm

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing PhasedTangle FramedFamily

variable {n : ℕ} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

def bandRegion (Y : Manifold.Collars.OrientedManifold 2) : CollaredRegion where
  chamber := Y.cylinder
  surface := Y.toOpenManifold
  slot := id
  localDiffeo _ := localDiffeoAt_id
  inj := injective_id
  anchor _ _ := False
  proper d := by
    rw [Set.image_id, show freeInterior (fun _ : Y.X => fun _ => False) d = univ by
      ext; simp [freeInterior]]
    exact isClosed_univ
  sep := inferInstance

private theorem self_send {A : OpenManifold n} (x : A.X) (i : Fiber A) :
    send (localDiffeoAt_id (A := A) (x := x)) i = i := by
  have h := (localDiffeoAt_id (A := A) (x := x)).left
  exact (gaugePull_germ (fun _ => i) (g := 1) (g' := 1) h rfl).trans (congrFun (gaugePull_id _) x)

theorem intervalColor_step (a : Bool → SurfacePoints h Y) (z : (cylinder Y).X) :
    (bandRegion Y).baseline a z =
      gaugePull (cylinder Y) Prod.fst 1 (labelField (a (side z.2))) z := by
  rw [CollaredRegion.baseline, CollaredRegion.extendByZero]
  split
  next h =>
    have eq : h.choose = z := h.choose_spec
    exact (self_send (A := cylinder Y) h.choose _).trans (congrArg (fun w : (cylinder Y).X =>
      gaugePull (cylinder Y) Prod.fst 1 (labelField (a (side w.2))) w) eq)
  next h => exact (h ⟨z, rfl⟩).elim

theorem intervalColor_step_zero (p q : SurfacePoints h Y) (x : Y.X) (t : Band)
    (hp : labelField p x = 0) (hq : labelField q x = 0) :
    (bandRegion Y).baseline (fun b => cond b q p) (x, t) = 0 := by
  rw [intervalColor_step]
  refine (gaugePull_mono (c := 0) ?_).trans (congrFun (gaugePull_zero _) _)
  cases side (x, t).snd
  · exact hp
  · exact hq

theorem intervalColor_from_edge (p q : SurfacePoints h Y) (z : Y.cylinder.bd.X × OpenUnit) :
    MatchesBoundary Y.cylinder (labelField (Cylinder.ends.toPointUnionOp.disjointUnion p q))
      ((bandRegion Y).baseline (fun b => cond b q p)) z := by
  have : T2Space (Y.toOpenManifold.sum Y.toOpenManifold).X := Y.cylinder.orientedBoundary.hausdorff
  change MatchesBoundary Y.cylinder (boundaryOfBeads (Cylinder.ends.toPointUnionOp.disjointUnion p
        q)).field _ z
  rw [Cylinder.ends_disjointUnion]
  rcases z with ⟨x | x,t⟩
  · apply (Cylinder.fromBoundary_inl ..).mpr
    rw [intervalColor_step]
    have h : side (ClosedBand.innerLeft t) = false := by
      rw [side]
      exact decide_eq_false (not_le_of_gt (show t.val - 1 < 0 by linarith [t.property.2]))
    simp only [h]
    rfl
  · apply (Cylinder.fromBoundary_inr ..).mpr
    rw [intervalColor_step]
    have h : side (ClosedBand.innerRight t) = true := by
      rw [side]
      exact decide_eq_true (show 0 ≤ -(t.val - 1) by linarith [t.property.2])
    simp only [h]
    rfl

def intervalLabels (p q : SurfacePoints h Y) : BoundaryData h (bandRegion Y) where
  ends := Cylinder.ends.toPointUnionOp.disjointUnion p q
  sideLabels b := cond b q p
  vanishes_at_anchor _ _ h := h.elim
  small := Cylinder.atInfinity_cylinder.mpr <| by
    filter_upwards [(boundaryOfBeads p).trivialAtInfinity,
        (boundaryOfBeads q).trivialAtInfinity] with x hp hq t
    exact intervalColor_step_zero p q x t hp.2 hq.2
  collar := .of_forall (intervalColor_from_edge p q)

def intervalColor (p q : SurfacePoints h Y) : BoundaryColor h :=
  ⟨_, intervalLabels p q⟩

theorem intervalLabels_smoothFamily {P : OpenManifold n} {s : Set P.X}
    {p q : P.X → SurfacePoints h Y}
    (hp : BoundaryFamilyOn P s (fun x => boundaryOfBeads (p x))) (hq : BoundaryFamilyOn P s
        (fun x => boundaryOfBeads (q x))) :
    SmoothBoundaryData P s (fun x => intervalLabels (p x) (q x)) where
  background := by
    refine ⟨?_, .one, .of_forall (fun _ _ _ => rfl), .of_forall (fun _ _ _ => rfl)⟩
    have : T2Space (Y.toOpenManifold.sum Y.toOpenManifold).X :=
      Y.cylinder.orientedBoundary.hausdorff
    change BoundaryFamilyOn P s (fun x => boundaryOfBeads
        (Cylinder.ends.toPointUnionOp.disjointUnion (p x) (q x)))
    simp_rw [Cylinder.ends_disjointUnion]
    exact Cylinder.disjointUnion_family hp hq
  feet := by rintro (_|_); exact hp; exact hq
  small := Cylinder.atInfinity_cylinder.mpr <| by
    filter_upwards [hp.trivialAtInfinity, hq.trivialAtInfinity] with x hp hq t y hy
    exact intervalColor_step_zero _ _ x t (hp y hy).2 (hq y hy).2
  collar := .of_forall (fun _ _ _ => intervalColor_from_edge ..)

end

end OAI.Geometry.Skein.Collar
