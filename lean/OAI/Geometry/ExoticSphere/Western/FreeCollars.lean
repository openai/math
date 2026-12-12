import OAI.Geometry.ExoticSphere.Charge.Sewing
import OAI.Geometry.Skein.ThroughStrand.SlotCoordinates

/-!
The free ends give collar embeddings for the western gluing with one factor omitted.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.Channels
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition CollarSlots AnnularWords Skein.EnhancedSewing Skein.ThroughStrand
  Skein.ThroughStrand.Slot Sweep

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
local notation "bay" => SlotAction.Color.ambient false

def freeEnd (s : Incidence.Slot) : Bool :=
  if hi s = 3 then false else true

private lemma zone_subset (s) : zone (freeEnd s) ⊆ openSlot bay s := by
  change _ ⊆ Ioo (-collarLength) (if hi s = 3 then 1 else collarLength)
  unfold freeEnd
  split <;> exact Ioo_subset_Ioo (by norm_num [collarLength]) (by norm_num [collarLength])

variable (W : SlotAtlas O)

/-- No compactum approaches the loose endpoint. -/
private lemma exists_free_collar (s) (e : freeEnd s = false)
    (K : Set (chamberSpace O bay).X) (hK : IsCompact K) :
    ∃ a : ℝ, -1 < a ∧ a < 1 ∧ ∀ t ∈ Ioo a 1, ∀ z,
      W.tube bay s trivial (z, t) ∉ K := by
  let shore := (W.embed bay).f '' K
  have : T2Space r.Y.X := r.Y.hausdorff
  have closed : IsClosed shore :=
    (hK.image (W.embed bay).embedding.continuous).isClosed
  have one : (1:ℝ) ∈ full := by constructor <;> norm_num [collarLength]
  have out (z) : W.map s (z, 1) ∉ shore := by
    rintro ⟨x, -, h⟩
    have tag : W.pointLabel bay x = .tube s z 1 :=
      (congrArg W.label h).trans (W.name_map s z 1 one)
    have k := W.pointLabel_valid bay x
    rw [tag] at k
    have eq : hi s = 3 := by simpa [freeEnd] using e
    have g := k.2.2
    simp [right, eq] at g
  have top :
      univ ×ˢ {(1 : ℝ)} ⊆ interior (W.map s ⁻¹' shoreᶜ) := by
    rintro ⟨z, _⟩ ⟨-, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      ((W.regular s z 1 one).regular.contMDiffAt.continuousAt
        (closed.isOpen_compl.mem_nhds (out z)))
  obtain ⟨u, v, -, hv, hu, h, sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior top
  obtain ⟨l, d, ⟨less, more⟩, ok⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds (h (mem_singleton 1)))
  obtain ⟨a, ha, k⟩ := exists_between (max_lt less (show (-1 : ℝ) < 1 from by norm_num))
  obtain ⟨ha, g⟩ := max_lt_iff.mp ha
  refine ⟨a, g, k, fun t ht z p => ?_⟩
  have tag := W.pointLabel_tube (c := bay) (s := s) (hs := trivial)
    (slot_aperture false s ⟨g.trans ht.1, ht.2⟩) z
  have ht' : t ∈ v := ok ⟨ha.trans ht.1, ht.2.trans more⟩
  have no : W.map s (z, t) ∉ shore :=
    interior_subset (sub (show (z, t) ∈ u ×ˢ v from ⟨hu trivial, ht'⟩))
  exact no ⟨_, p, W.via_map tag⟩

variable {K : Skein.BallOperations} {l : Detection.TraceMovies K (s := r.positiveBoundary) emptyTangle} {M : Models}
    (w : Detection.SlotWindows M p l) (w' : Incidence.Slot → Tube M O.interior.withoutBoundary)
    (foot : ∀ s, O.inclusion.f ∘ (w' s).f = (w.window s).f)
include W w foot

def channelSystem : Coordinates p freeEnd w' where
  post := W.pointLabel bay
  chart s := W.tube bay s trivial
  coords s z _ h := W.pointLabel_tube (zone_subset s h) z
  pos s z _ h := W.tube_pos (zone_subset s h) z
  chart_eq s z t := O.inclusion.inj <|
    ((congrFun (W.slot_minus s) (z, t)).trans (W.slot_full s z t)).trans
      (((congrFun (foot s) (z, t)).trans (w.placement_eq s z t)).symm)
  escape := exists_free_collar W

theorem has_channels {Q : PhasedCategories} (b : CylinderOps)
    {A : Skein.CylinderMovie.CylinderAlgebra .lifted} (m : PhasedComparison Q A) :
    WidthReduction Q b w' :=
  (channelSystem W w w' foot).disjointExpansions.channels b (isotopyInvariant m)

end Western.Channels

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western

theorem omission_channels :
    Sweep.WidthReduction Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      Charge.chargeSewing.restrictedSlots :=
  Channels.has_channels (Q := Excision.phaseLift.phased) Charge.Sewing.atlas.toSlotAtlas
    (Annulus.TorusCharts.charts Annulus.parallelCores.models) Charge.chargeSewing.restrictedSlots
      Charge.chargeSewing.foot Excision.bandAdjunctions.cylinderOps
      (Excision.Chamber.reflection.cylinderRealization .lifted)

end Western

end

end OAI.Geometry.ExoticSphere
