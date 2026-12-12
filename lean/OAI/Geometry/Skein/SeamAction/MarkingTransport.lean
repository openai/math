import OAI.Geometry.Skein.Collar.FiberLabels
import OAI.Geometry.Skein.CollarWindows
import OAI.Geometry.Skein.Cylinder.BoundaryLabels

/-!
Transport of boundary markings under an embedding commutes with reversing the cylinder.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2}

structure PushesMarking (k : Manifold.Collars.OrientedEmbedding Y Y') (p : SurfacePoints h Y)
    (p' : SurfacePoints h Y') :
    Prop where
  enter (x) : labelField p' (k.f x) = send (A := Y.toOpenManifold) (B := Y'.toOpenManifold) (k.preservesOrientation.regular x) (labelField p x)
  outside (x) : x ∉ range k.f → labelField p' x = 0

theorem PushesMarking.zero (k : Manifold.Collars.OrientedEmbedding Y Y') :
    PushesMarking (h := h) k 0 0 :=
  ⟨fun _ => (send_zero _).symm, fun _ _ => rfl⟩

theorem PushesMarking.refl (p : SurfacePoints h Y) : PushesMarking (.refl Y) p p :=
  ⟨fun x => (send_id x _).symm, fun x h => (h ⟨x, rfl⟩).elim⟩

variable {k : Manifold.Collars.OrientedEmbedding Y Y'}
  {l : Manifold.Collars.OrientedEmbedding Y' Y''}
variable {p q : SurfacePoints h Y} {p' q' : SurfacePoints h Y'} {p'' : SurfacePoints h Y''}

theorem PushesMarking.thenP (h : PushesMarking k p p') (h' : PushesMarking l p' p'') :
    PushesMarking (k.comp l) p p'' where
  enter x := by
    change labelField p'' (l.f (k.f x)) = _
    rw [h'.enter, h.enter]
    exact send_comp _ _ _
  outside x hx := by
    by_cases hl : x ∈ range l.f
    · obtain ⟨y, rfl⟩ := hl
      rw [h'.enter, h.outside, send_zero]
      rintro ⟨z, rfl⟩
      exact hx ⟨z, rfl⟩
    · exact h'.outside _ hl

def slabPlace (k : Manifold.Collars.OrientedEmbedding Y Y') :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y'.cylinder.inside where
  f := Prod.map k.f id
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
      (Manifold.Orientation.withBand Y'.orientation) _
    rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withBand_eq]
    exact k.preservesOrientation.prod (.identity _)
  inj := k.inj.prodMap injective_id

def cylinderRoute (hp : PushesMarking k p p') (hq : PushesMarking k q q') :
    UnaryEmbedding (intervalColor p q) (intervalColor p' q') where
  ambient := slabPlace k
  core := fun _ hx => (hx ⟨_, rfl⟩).elim
  base := k.f
  localDiffeo := k.preservesOrientation.regular
  profile _ := .refl
  fin := finite_range_const
  slot _ _ := rfl
  anchor := by intros; contradiction
  inj := k.inj
  enter x s := by cases s; exact hp.enter x; exact hq.enter x
  outside x s := by cases s; exact hp.outside x; exact hq.outside x

theorem PushesMarking.sideMarking (h : PushesMarking k p p') (b s) :
    PushesMarking k (BoundaryPiece.sideMarking b p s) (BoundaryPiece.sideMarking b p' s) := by
  unfold BoundaryPiece.sideMarking
  split
  · exact .zero k
  exact h

variable {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'}

def PieceEmbeddingAt.route (u : PieceEmbedding k P P') (b) (hp : PushesMarking k p p') :
    UnaryEmbedding (P.markedBoundary b p) (P'.markedBoundary b p') where
  ambient := u.side b
  core := u.core b
  base := k.f
  localDiffeo := k.preservesOrientation.regular
  profile _ := .refl
  fin := finite_range_const
  slot := u.slot b
  anchor _ s h := by cases s <;> exact ⟨h,tendsto_id⟩
  inj := k.inj
  enter x s := by cases s <;> exact (hp.sideMarking b _).enter x
  outside x s := (hp.sideMarking b s).outside x

variable {S : Cutting P Q} {T : Cutting P' Q'}

def CutEmbeddingAt.route (w : CutEmbedding k S T) (h : PhaseMode) :
    UnaryEmbedding (S.wholeContext h) (T.wholeContext h) where
  ambient := w.place
  core := w.core
  base := k.f
  localDiffeo := k.preservesOrientation.regular
  profile _ := .refl
  fin := finite_range_const
  slot := w.slot
  anchor _ s _ := by cases s <;> exact ⟨trivial,tendsto_id⟩
  inj := k.inj
  enter _ _ := (send_zero _).symm
  outside _ _ _ := rfl

def flipReparametrization : BandEmbedding where
  mapBand := reverseBand
  localDiffeo := reflection.isLocalDiffeomorph
  rev := true
  strict := fun _ _ h => neg_lt_neg (show (_ : Band).val < _ from h)

theorem bounce_bounce (t) : reverseBand (reverseBand t) = t := Subtype.ext (neg_neg _)

theorem flipReparametrization_tendsto (s) :
    Tendsto reverseBand (endFilter s) (endFilter (!s)) := by
  have h : Antitone reverseBand := fun a b h => neg_le_neg (show a.val ≤ b.val from h)
  cases s
  · refine tendsto_atTop.2 (fun t => ?_)
    filter_upwards [eventually_le_atBot (reverseBand t)] with x hx
    simpa only [bounce_bounce] using h hx
  · refine tendsto_atBot.2 (fun t => ?_)
    filter_upwards [eventually_ge_atTop (reverseBand t)] with x hx
    simpa only [bounce_bounce] using h hx

def slabFlip (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside.neg where
  f := Prod.map id reverseBand
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
      (Manifold.Orientation.withBand Y.orientation).neg _
    rw [Manifold.Orientation.withBand_eq, ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod <| Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real (f := fun x => -x) (by fun_prop) (by simp)))
  inj := injective_id.prodMap flipReparametrization.inj

def cylinderFlip (p q : SurfacePoints h Y) :
    UnaryEmbedding (intervalColor p q) (intervalColor q p).minus where
  ambient := slabFlip Y
  core := fun _ hx => (hx ⟨_, rfl⟩).elim
  base := id
  localDiffeo _ := localDiffeoAt_id
  profile _ := flipReparametrization
  fin := finite_range_const
  slot _ _ := rfl
  anchor := by intros; contradiction
  inj := injective_id
  enter x s := by cases s <;> exact (send_id x _).symm
  outside x _ hx := (hx ⟨x, rfl⟩).elim

private theorem boundaryPiece_flip_slot (P : BoundaryPiece Y) (b : Bool) (x t) :
    (P.window b).slot (x, t) = (P.window (!b)).slot (x, reverseBand t) := by
  rw [BoundaryPiece.slot, BoundaryPiece.slot]
  change _ = P.collarMap (x, SeamGrammar.deep (!b) (Band.reflect t))
  rw [SeamGrammar.deep_reflect]

open Manifold.TangentOrientation in
def boundaryPieceFlip (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) :
    UnaryEmbedding (P.markedBoundary b p) (P.markedBoundary (!b) p).minus where
  ambient :=
    { f := id
      preservesOrientation := by
        cases b
        · change Manifold.Orientation.PreservesOrientation P.westDir P.cell.orientation.neg _
          rw [P.westEq]
          exact .identity _
        · change Manifold.Orientation.PreservesOrientation P.cell.orientation P.westDir.neg _
          rw [P.westEq, AtlasOrientation.neg_neg]
          exact .identity _
      inj := injective_id }
  core := by
    intro y hy
    rintro ⟨⟨x, t⟩, e⟩
    have hs := boundaryPiece_flip_slot P b x (reverseBand t)
    rw [bounce_bounce] at hs
    exact hy ⟨_, hs.trans e⟩
  base := id
  localDiffeo _ := localDiffeoAt_id
  profile _ := flipReparametrization
  fin := finite_range_const
  slot := boundaryPiece_flip_slot P b
  anchor x s hx := by
    change s = b at hx
    subst s
    cases b
    · exact ⟨rfl, flipReparametrization_tendsto false⟩
    · exact ⟨rfl, flipReparametrization_tendsto true⟩
  inj := injective_id
  enter x s := by cases b <;> cases s <;> exact (send_id x _).symm
  outside x _ hx := (hx ⟨x, rfl⟩).elim

def reverseFlip {a b : BoundaryColor h} (f : UnaryEmbedding a b.minus) :
    UnaryEmbedding a.minus b where
  ambient := ⟨f.ambient.f, Manifold.Orientation.PreservesOrientation.negL f.ambient.preservesOrientation, f.ambient.inj⟩
  core := f.core
  base := f.base
  localDiffeo := f.localDiffeo
  profile := f.profile
  fin := f.fin
  slot := f.slot
  anchor := f.anchor
  inj := f.inj
  enter := f.enter
  outside := f.outside

end

end OAI.Geometry.Skein.SeamAction
