import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramingClass
import OAI.Geometry.Skein.SewingOperations

/-!
Films entirely in the interior give morphisms from the empty diagram to itself.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein
open TangleCategory FramedFamily
open scoped _root_.Manifold ContDiff

variable {M N : Manifold.Collars.CollaredPiece 2} {K : BallOperations} {h : PhaseMode}

theorem CompatiblePhase.readBack {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
    {w : Frame B} {u : B.X → Circle} {s : Set B.X}
    (g : CompatiblePhase h w s u) (ok : ∀ x, RegularFrameAt B w x)
    {f : A.X → B.X} (r : ∀ x, LocalDiffeoAt A B f x) :
    CompatiblePhase h (pullFrame A f w) (f ⁻¹' s) (u ∘ f) := by
  cases h with
  | bare =>
    rw [compatiblePhase_bare_iff] at g ⊢
    rw [g]; rfl
  | lifted =>
    have n (x) := (r x).pull (ok (f x))
    rw [compatiblePhase_lit_iff (fun _ _ _ => ok _)] at g
    rw [compatiblePhase_lit_iff (fun _ _ _ => n _)]
    intro x hx
    rw [Topology.HermitianLine.Line.SectionWithinAt, ← (ok _).phaseLine_pull (r x).smoothAt
      (fun h => (n x).surjective ((r x).supp_iff.mpr h)) .rfl]
    exact (g _ hx).pull (r x).continuous.continuousWithinAt (fun _ => id)

structure CompactMovie (M : Manifold.Collars.CollaredPiece 2) (h : PhaseMode) where
  frame : Frame (interval M.inside).toOpenManifold
  phase : M.inside.X × OpenUnit → Circle
  regular : ∀ x, RegularFrameAt _ frame x
  compatiblePhase : CompatiblePhase h frame univ phase
  compactSupport : ∃ s, IsCompact s ∧ ∀ x ∉ s, ∀ t, frame (x, t) = 0 ∧ phase (x, t) = 1
  emptyNearEnds : ∃ d : OpenUnit, ∀ x t, t < d ∨ 1-t.val < d.val → frame (x, t) = 0 ∧ phase (x, t) = 1

namespace CompactMovie
variable (p : CompactMovie M h)

theorem ends :
    ∃ d : OpenUnit,
      (∀ x t, t < d ∨ 1-t.val < d.val → p.frame (x, t) = 0 ∧ p.phase (x, t) = 1) ∧
      (∀ z a t, a < d → p.frame (M.body.innerCollar (z, a), t) = 0 ∧
          p.phase (M.body.innerCollar (z, a), t) = 1) := by
  obtain ⟨s, c, sil⟩ := p.compactSupport
  obtain ⟨d, z⟩ := p.emptyNearEnds
  obtain ⟨e, away⟩ := M.avoid c
  refine ⟨min d e, fun x t h =>
    z _ _ (h.imp (fun ht => ht.trans_le (min_le_left ..))
      (fun ht => ht.trans_le (show min d e ≤ d from min_le_left ..))),
    fun y a t ha => sil _ (fun h => ?_) _⟩
  have h' := away _ h
  rw [M.interiorDepth_innerCollar] at h'
  exact (ha.trans_le (min_le_right ..)).not_gt h'

def phasedFilm (K : BallOperations) :
    PhasedFilm K (s := nil h M) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle where
  diagram := .plain _ p.frame (neat_of_regularFrameAt p.regular)
  phase := p.phase
  compatiblePhase := by
    simp only [Filling.exterior, Filling.plain, List.not_mem_nil, iUnion_of_empty,
      iUnion_empty, compl_empty]
    exact p.compatiblePhase
  collar := by
    obtain ⟨d, z, r⟩ := p.ends
    exact ⟨d, fun _ _ h => (z _ _ (.inl h)).2, fun _ _ h => (z _ _ (.inr h)).2,
      fun _ _ _ h => (r _ _ _ h).2⟩
  small := by
    obtain ⟨s, c, sil⟩ := p.compactSupport
    apply (c.image M.interiorInclusion_embedding.continuous).closure_of_subset
    refine image_mono ?_
    rintro _ ⟨⟨x, t⟩, ne, rfl⟩
    by_contra h
    exact ne (sil x h t).2
  strip := by
    constructor
    · obtain ⟨d, z, r⟩ := p.ends
      refine ⟨d, fun _ _ h => (z _ _ (.inl h)).1, fun _ _ h => (z _ _ (.inr h)).1,
        fun y a t h => ?_⟩
      rw [pullFrame_eq, pullFrame_eq]
      change (p.frame (M.body.innerCollar (y, a), t)).comp _ =
        ((FramedPoints.empty M.bd).w y).comp _
      rw [(r y a t h).1]
      simp [FramedPoints.w, FramedPoints.empty]
    simp only [Filling.exteriorSurface, Filling.exterior, Filling.plain, List.not_mem_nil,
        iUnion_of_empty,
      iUnion_empty, compl_empty, univ_inter]
    refine ⟨closed_of_regularFrameAt p.regular, ?_⟩
    obtain ⟨s, c, sil⟩ := p.compactSupport
    apply ((c.image M.interiorInclusion_embedding.continuous).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).closure_of_subset
    rintro _ ⟨⟨x, t⟩, ne, rfl⟩
    refine ⟨⟨x, ?_, rfl⟩, t.prop.1.le, t.prop.2.le⟩
    by_contra h
    exact ne (sil x h t).1

end CompactMovie

namespace PhasedFilm

def SupportedIn (p : PhasedFilm K (s := nil h N) EnhancedSewing.emptyTangle
      EnhancedSewing.emptyTangle) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Prop := p.diagram.list = [] ∧ ∃ s, IsCompact s ∧ s ⊆ range e.f ∧
      ∀ x ∉ s, ∀ t, p.diagram.w (x, t) = 0 ∧ p.phase (x, t) = 1

theorem place_here (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (z) :
    LocalDiffeoAt (interval M.inside).toOpenManifold (interval N.inside).toOpenManifold
      (Prod.map e.f id) z :=
  (e.preservesOrientation.regular.prod openUnitInterval.atlas.id_local) z

variable {p : PhasedFilm K (s := nil h N) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle} {e : Manifold.Collars.OrientedEmbedding M.inside N.inside}

lemma nice_plain (plain : p.diagram.list = []) :
    ∀ x, RegularFrameAt _ p.diagram.w x := by
  apply regularFrameAt_of_closed p.diagram.neat
  simpa [Filling.exteriorSurface, Filling.exterior, plain] using p.strip.2.1

namespace SupportedIn

def capture (c : p.SupportedIn e) : CompactMovie M h where
  frame := pullFrame _ (B := (interval N.inside).toOpenManifold) (Prod.map e.f id) p.diagram.w
  phase := p.phase ∘ Prod.map e.f id
  regular _ := (place_here e _).pull (nice_plain c.1 _)
  compatiblePhase := by
    simpa [Filling.exterior, c.1] using p.compatiblePhase.readBack (nice_plain c.1) (place_here e)
  compactSupport := by
    obtain ⟨s, cp, sub, sil⟩ := c.2
    refine ⟨e.f ⁻¹' s, e.embedding.isInducing.isCompact_iff.mpr ?_, fun x hx t => ?_⟩
    · rwa [image_preimage_eq_of_subset sub]
    · obtain ⟨a, b⟩ := sil (e.f x) hx t
      refine ⟨?_, b⟩
      change (p.diagram.w (e.f x, t)).comp _ = 0
      rw [a]; rfl
  emptyNearEnds := by
    obtain ⟨d, a, b, _⟩ := p.strip.1
    obtain ⟨r, f, g, _⟩ := p.collar
    refine ⟨min d r, fun x t h => ?_⟩
    change (p.diagram.w (e.f x, t)).comp _ = 0 ∧ _
    rcases h with h | h
    · rw [a _ _ (h.trans_le (min_le_left ..))]
      exact ⟨rfl, f _ _ (h.trans_le (min_le_right ..))⟩
    · rw [b _ _ (h.trans_le (show min d r ≤ d from min_le_left ..))]
      exact ⟨rfl, g _ _ (h.trans_le (show min d r ≤ r from min_le_right ..))⟩

variable (c : p.SupportedIn e)

def pull : PhasedFilm K (s := nil h M) EnhancedSewing.emptyTangle emptyTangle :=
  c.capture.phasedFilm K

lemma pull_list : c.pull.diagram.list = [] := rfl

lemma pull_supp (x : M.inside.X) (t : OpenUnit) :
    (x, t) ∈ TangleCategory.support c.pull.diagram.w ↔ (e.f x, t) ∈ TangleCategory.support p.diagram.w :=
  (place_here e (x, t)).supp_iff (b := p.diagram.w)

theorem mapsTo (pad : EmptyBoundaryOps) : (pad.one h M N e).MapsTo c.pull p := by
  unfold UnaryOp.MapsTo
  rw [(pad.unary_supported ..).1]
  refine ⟨⟨⟨?_, rfl⟩, rfl⟩, ?_⟩
  · rw [c.1]; exact List.Forall₂.nil
  obtain ⟨s, _, sub, sil⟩ := c.2
  exact ⟨fun _ h => (sil _ (fun k => h (sub k)) _).1,
         fun _ h => (sil _ (fun k => h (sub k)) _).2⟩

theorem eval {R : PhasedCategories} (Q : FilmEvaluation K R) :
    (R.post h M N e).mapCohomology (i := ()) (i' := ()) (Q.eval c.pull) = Q.eval p :=
  Q.mapsTo _ (R.emptyBoundaryOps.unary_empty ..) _ _ (c.mapsTo R.emptyBoundaryOps)

end SupportedIn
end PhasedFilm

end

end OAI.Geometry.Skein.EnhancedSewing
