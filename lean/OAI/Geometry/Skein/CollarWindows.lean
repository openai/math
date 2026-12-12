import OAI.Geometry.Skein.Collar.BoundaryOverlap
import OAI.Geometry.Skein.SeamAction.BoundaryPieces
import OAI.Geometry.Skein.SewingOperations

/-!
Collar windows identify the marked boundary data on each side with the corresponding cylinder data.
-/

/-! ## Panel windows and colors on pages and whole spans -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Filter Function _root_.Topology
open Skein.EnhancedSewing Skein.PhasedTangle Skein.FramedFamily Skein.Collar Skein.SeamGrammar
open Skein.SeamAction

variable {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'} {h : PhaseMode}

namespace Skein.SeamAction.BoundaryPiece

def window (P : BoundaryPiece Y) (b : Bool) : CollaredRegion :=
  boundaryCollar (P.sideChamber b) (fun _ => b) continuous_const

def cuff (P : BoundaryPiece Y) (b : Bool) : BoundaryOverlap (P.window b) :=
  boundaryCollarBoundaryOverlap _ _ continuous_const Y.toOpenManifold id
    (fun _ => localDiffeoAt_id) b (fun _ => rfl)

def sideMarking (b : Bool) (p : SurfacePoints h Y) (s : Bool) : SurfacePoints h Y :=
  if s = b then 0 else p

theorem sideMarking_free (b : Bool) (p : SurfacePoints h Y) : sideMarking b p (!b) = p := by
  cases b <;> rfl

theorem sideMarking_root (b : Bool) (p : SurfacePoints h Y) : sideMarking b p b = 0 :=
  ite_eq_left rfl

private theorem cuffed (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) :
    CompatibleEnds (P.window b) p (sideMarking b p) := by
  have hm : (P.cuff b).Match p (sideMarking b p) := by
    unfold BoundaryOverlap.Match
    rw [show (P.cuff b).endSide = b from rfl, sideMarking_free]
    rfl
  refine ⟨?_, fun x => ⟨_, hm, x, rfl⟩, fun x _ _ => ⟨_, hm, x, rfl⟩⟩
  intro x s hs
  rw [show s = b from hs, sideMarking_root]
  rfl

def boundaryData (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) :
    BoundaryData h (P.window b) :=
  (P.cuffed b p).boundaryData

def markedBoundary (P : BoundaryPiece Y) (b : Bool) (p : SurfacePoints h Y) : BoundaryColor h :=
  ⟨_, P.boundaryData b p⟩

abbrev west (P : BoundaryPiece Y) (p : SurfacePoints h Y) := P.markedBoundary false p

abbrev east (P : BoundaryPiece Y) (p : SurfacePoints h Y) := P.markedBoundary true p

theorem slot (P : BoundaryPiece Y) (b x t) :
    (P.window b).slot (x, t) = P.collarMap (x, deep b t) := rfl

theorem pos_slot (P : BoundaryPiece Y) (b : Bool) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
      (P.sideChamber b).inside.orientation (P.window b).slot := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
    (P.sideChamber b).inside.orientation (P.collarMap ∘ Prod.map id (deep b))
  cases b
  · have ht :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
          (Manifold.Orientation.withOpenInterval Y.orientation).neg (Prod.map id (deep false)) := by
      rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withOpenInterval_eq,
          ← Manifold.Orientation.rightFirst_neg_right]
      exact (Manifold.Orientation.PreservesOrientation.identity _).prod positive_deep_false
    change Manifold.Orientation.PreservesOrientation _ P.westDir _
    rw [P.westEq]
    exact ht.comp P.positive.neg
  · have ht :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
          (Manifold.Orientation.withOpenInterval Y.orientation) (Prod.map id (deep true)) := by
      rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withOpenInterval_eq]
      exact (Manifold.Orientation.PreservesOrientation.identity _).prod positive_deep_true
    exact ht.comp P.positive

end Skein.SeamAction.BoundaryPiece

namespace Skein.SeamGrammar

theorem contractProfile_range : range contractProfile.bandMap = {t | |t.val| < width.val} := by
  rw [CollarProfile.range_bandMap]
  ext t
  simp only [mem_ofPred, contractProfile_apply, abs_lt, mem_Ioo]
  rw [mul_neg_one, mul_one]
  rfl

theorem contractProfile_signed (b t) :
    contractProfile.bandMap ((halfProfile b).bandMap t) = signed b (deep b t) := by
  cases b
  · exact Subtype.ext (neg_neg _).symm
  · rfl

end Skein.SeamGrammar

namespace Manifold.Collars.InteriorCuts.OrientedBicollar

def shrink {n : ℕ} {Y : OrientedManifold n} {M : OrientedManifold (n+1)}
    (s : OrientedBicollar Y M) :
    OrientedBicollar Y M where
  band :=
    { f := s.band.f ∘ Prod.map id contractProfile.bandMap
      preservesOrientation := by
        have h :
            Orientation.PreservesOrientation (Orientation.withBand Y.orientation)
              (Orientation.withBand Y.orientation) (Prod.map id contractProfile.bandMap) := by
          rw [Orientation.withBand_eq]
          exact (Orientation.PreservesOrientation.identity _).prod contractProfile.bandMap_pos
        exact h.comp s.band.preservesOrientation
      inj := s.band.inj.comp (injective_id.prodMap contractProfile.bandMap_strict.injective) }
  proper d := by
    let e : Half := ⟨3/4*d.val, by constructor <;> linarith [d.2.1, d.2.2]⟩
    have h (t : Band) :
        |(contractProfile.bandMap t).val| ≤ e.val ↔ |t.val| ≤ d.val := by
      rw [CollarProfile.bandMap_val, contractProfile_apply, abs_mul,
          abs_of_pos (show (0 : ℝ) < 3/4 by norm_num)]
      exact mul_le_mul_iff_right₀ (by norm_num)
    convert s.proper e using 1
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩; exact ⟨(x, contractProfile.bandMap t), (h t).mpr ht, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      have hm : t ∈ range contractProfile.bandMap := by
        rw [contractProfile_range]
        change |t.val| ≤ 3/4*d.val at ht
        change |t.val| < 3/4
        linarith [d.2.2]
      obtain ⟨t, rfl⟩ := hm
      exact ⟨(x, t), (h t).mp ht, rfl⟩

end Manifold.Collars.InteriorCuts.OrientedBicollar

namespace Skein.SeamAction.Cutting

variable (S : Cutting P Q)

def window : CollaredRegion where
  chamber := S.whole.withoutBoundary
  surface := Y.toOpenManifold
  slot := S.splittingData.shrink.band.f
  localDiffeo := S.splittingData.shrink.band.preservesOrientation.regular
  inj := S.splittingData.shrink.band.inj
  anchor _ _ := True
  proper d := by
    suffices freeInterior (fun _ : Y.X => fun _ => True) d = {z | |z.2.val| ≤ d.val} by
      rw [this]
      exact S.splittingData.shrink.proper d
    ext z
    simp [freeInterior, toward, Bool.forall_bool, abs_le, neg_le]
  sep := Y.hausdorff

def wholeContext (h : PhaseMode) : BoundaryColor h :=
  ⟨S.window, 0⟩

theorem pos_slot :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
      S.whole.orientation S.window.slot :=
  S.splittingData.shrink.band.preservesOrientation

theorem slot (x t) : S.window.slot (x, t) = S.split.tube (x, contractProfile.bandMap t) :=
  rfl

theorem insert_slot (b x t) :
    (S.insert b).f (((S.boundaryPiece b).window b).slot (x, t)) =
    S.window.slot (x, (halfProfile b).bandMap t) := by
  rw [BoundaryPiece.slot, S.insert_collarMap, S.slot, contractProfile_signed]

theorem insert_core (b) :
    MapsTo (S.insert b).f ((S.boundaryPiece b).window b).core S.window.core := by
  intro z hz
  rintro ⟨⟨x, t⟩, e⟩
  rw [S.slot] at e
  obtain ⟨u, eu, rfl⟩ := S.insert_run e.symm
  have hd : u ∈ range (deep b) := by
    rw [range_deep]
    change u.val < width.val
    rw [← abs_signed b u, ← eu]
    have h := mem_range_self (f := contractProfile.bandMap) t
    rw [contractProfile_range] at h
    exact h
  obtain ⟨v, rfl⟩ := hd
  exact hz ⟨(x, v), rfl⟩

end Skein.SeamAction.Cutting

namespace Skein.SeamAction

variable {k : Manifold.Collars.OrientedEmbedding Y Y'}

theorem PieceEmbeddingAt.slot (u : PieceEmbedding k P P') (b x t) :
    u.place.f ((P.window b).slot (x, t)) =
    (P'.window b).slot (k.f x, t) :=
  u.map_collar x (deep b t) (deep_lt ..)

theorem PieceEmbeddingAt.core (u : PieceEmbedding k P P') (b) :
    MapsTo u.place.f (P.window b).core (P'.window b).core := by
  intro x hx
  rintro ⟨⟨y, t⟩, e⟩
  obtain ⟨z, rfl, _⟩ := (u.meets x y (deep b t) (deep_lt ..)).mp e.symm
  exact hx ⟨(z, t), rfl⟩

variable {S : Cutting P Q} {T : Cutting P' Q'}

private theorem girth_lt (t : Band) : |(contractProfile.bandMap t).val| < width.val :=
  show contractProfile.bandMap t ∈ _ from contractProfile_range ▸ mem_range_self t

theorem CutEmbeddingAt.slot (w : CutEmbedding k S T) (x t) :
    w.place.f (S.window.slot (x, t)) =
    T.window.slot (k.f x, t) :=
  w.run x (contractProfile.bandMap t) (girth_lt t)

theorem CutEmbeddingAt.core (w : CutEmbedding k S T) :
    MapsTo w.place.f S.window.core T.window.core := by
  intro x hx
  rintro ⟨⟨y, t⟩, e⟩
  obtain ⟨z, rfl, _⟩ := (w.meets x y (contractProfile.bandMap t) (girth_lt t)).mp e.symm
  exact hx ⟨(z, t), rfl⟩

end Skein.SeamAction

end

end OAI.Geometry
