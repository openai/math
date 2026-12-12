import OAI.Geometry.Skein.CylinderMovie.RestrictionToSlots
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation
import OAI.Geometry.Skein.SeamNormalization.BandReplacement

/-!
Rescaling splits an insertion into a cylinder contribution and a remainder obtained by closing a
pair of diagrams.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {q : SurfacePoints h Y} {r : ℝ}
variable {p p' : DecoratedTangle (site w)} {F : Movie K p p'}

lemma StationaryAtSeam.admitsRescaling (hF : StationaryAtSeam σ q r F)
    {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)}
    {f : Insertion b (site w)}
    (cover : (SeamNormalization.slab σ r)ᶜ ⊆ ⋃ i, range (f.placements i).f) (i) :
    CylinderMovie.UniformAtInfinity f i F := by
  obtain ⟨P, hP, off⟩ := mem_cocompact.mp (Movie.endCondition F).off
  let U := SeamNormalization.slab σ r ∪ ⋃ j ≠ i, range (f.placements j).f
  have hU : IsOpen U := (slab_open ..).union (isOpen_iUnion fun j =>
    isOpen_iUnion fun _ => (f.placements j).embedding.isOpen_range)
  have sub : P \ U ⊆ range (f.placements i).f := by
    rintro z ⟨_, hz⟩
    obtain ⟨j, h⟩ :=
      mem_iUnion.mp (cover (show z ∉ SeamNormalization.slab σ r from fun h => hz (.inl h)))
    by_cases e : j = i
    · exact e ▸ h
    exact (hz (.inr (mem_iUnion₂.mpr ⟨j, e, h⟩))).elim

  have hc : IsCompact ((f.placements i).f ⁻¹' (P \ U)) := by
    rw [(f.placements i).embedding.isEmbedding.isCompact_iff, image_preimage_eq_of_subset sub]
    exact hP.diff hU
  refine mem_cocompact.mpr ⟨_, hc, fun z hz t => ?_⟩
  by_cases s : (f.placements i).f z ∈ SeamNormalization.slab σ r
  · exact hF.static _ s t
  refine off (fun h => hz ⟨h, ?_⟩) t
  rintro (u|u)
  · exact s u
  obtain ⟨j, e, hj⟩ := mem_iUnion₂.mp u
  exact Set.disjoint_left.mp (f.disjoint_ranges e) hj ⟨z, rfl⟩

theorem StationaryAtSeam.unary [HasMovieOperations]
    {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {f : Unary b (site w)}
    {x y : DecoratedTangle b} {F : Movie K (applyUnary f x) (applyUnary f y)}
    (hF : StationaryAtSeam σ q r F)
    (cover : (SeamNormalization.slab σ r)ᶜ ⊆ range (f.placements ()).f) :
    ∃ G : Movie K x y, F = placeUnary f G := by
  apply from_placeUnary
  · exact hF.admitsRescaling (cover.trans (subset_iUnion (fun i => range (f.placements i).f) ())) _
  · exact fun z hz => (mem_slotImage ..).mpr (cover (hF.avoidsMarks _ hz))
  rintro ⟨z, t⟩ hz
  exact hF.static _ (by_contradiction fun h => hz ((mem_slotImage ..).mpr (cover h))) t

variable {M : Bool → Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)}
  {f : Insertion b (site w)}

theorem StationaryAtSeam.splitsPair {x y : ∀ i, DecoratedTangle (b i)}
    {F : Movie K (f.insert x) (f.insert y)}
    (hF : StationaryAtSeam σ q r F)
    (cover : (SeamNormalization.slab σ r)ᶜ ⊆ range (f.placements false).f ∪
        range (f.placements true).f) :
    SplitsPair f F := by
  have c (z) (hz : z.1 ∉ SeamNormalization.slab σ r) : z ∈ slotImage f false ∪ slotImage f true :=
    (cover hz).imp (mem_slotImage ..).mpr (mem_slotImage ..).mpr
  exact ⟨hF.admitsRescaling (cover.trans (fun _ h => mem_iUnion.mpr (h.elim
    (fun a => ⟨_, a⟩) (fun a => ⟨_, a⟩)))),
    fun z hz => c z (hF.avoidsMarks _ hz),
    fun z hz => hF.static z.1 (by_contradiction fun h => hz (c z h)) z.2⟩

variable [HasMovieOperations] {A : CylinderAlgebra h}
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {x y : DecoratedTangle (b false)} {u v : DecoratedTangle (b true)}

lemma arrange_eval (D : SkeinPresentation K A)
    (X : Movie K x y) (U : Movie K u v) :
    classOf (placeBinary f X U) = koszulSign (CylinderMovie.degree X) (CylinderMovie.degree U) •
      classOf (splice (placeBinary f (idle K y) U) (placeBinary f X (idle K u))) := by
  apply D.homologyEquiv.injective
  rw [map_smul, D.class_eq, D.class_eq, D.splice, D.pair, D.pair, D.pair, D.idle, D.idle,
    A.send₂_one, A.one_send₂, A.send₂_eq]
  exact A.exchange f (D.gr X) (D.gr U)

lemma eval_continue {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
    {x y z : DecoratedTangle c}
    (D : SkeinPresentation K A) (P : Movie K x y)
    {G H : Movie K y z} {s : ℂ} (he : classOf G = s • classOf H) :
    classOf (splice G P) = s • classOf (splice H P) := by
  apply D.homologyEquiv.injective
  rw [map_smul, D.class_eq, D.class_eq, D.splice, D.splice, ← D.class_eq G, he,
    map_smul, D.class_eq, map_smul, LinearMap.smul_apply]

theorem StationaryAtSeam.binary (D : SkeinPresentation K A)
    {G : Movie K (applyBinary f x u) (applyBinary f y v)}
    (hG : StationaryAtSeam σ q r G)
    (cover : (SeamNormalization.slab σ r)ᶜ ⊆ range (f.placements false).f ∪
        range (f.placements true).f) :
    ∃ (X : Movie K x y) (U : Movie K u v) (s : ℂ),
      classOf G = s • classOf (splice (placeBinary f (idle K y) U)
          (placeBinary f X (idle K u))) := by
  have split := hG.splitsPair cover
  let X : Movie K x y := split.portion false
  let U : Movie K u v := split.portion true
  let z := slotDegree f true G.val
  have e : classOf G = z • classOf (placeBinary f X U) := split.skeinClass
  exact ⟨X, U, z * koszulSign (CylinderMovie.degree X) (CylinderMovie.degree U),
    by rw [e,arrange_eval D,smul_smul]⟩

end

end OAI.Geometry.Skein.SeamNormalization
