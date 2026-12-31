module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# Seam laws pass to infinite epoch subsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set _root_.Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ α : Type}

omit [CompactSpace G] in
theorem MP.zoom_mapDomain (X : MP G ι) (σ : ι → κ) (z) :
    (X.mapDomain σ).zoom z = (X.zoom z).mapDomain σ := by
  induction X using Finsupp.induction with
  | zero => simp [zoom_zero]
  | single_add i p X _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, zoom_add, zoom_single,
      ih, zoom_add, zoom_single, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

theorem Knee.mapDomain {l : Filter α} {z m d e} {X Y : α → MP G ι} {X₀ Y₀}
    (k : Knee l z m d e X Y X₀ Y₀) (σ : ι → κ) :
    Knee l z m d e (fun a => (X a).mapDomain σ) (fun a => (Y a).mapDomain σ)
      (X₀.mapDomain σ) (Y₀.mapDomain σ) := by
  have c : LipschitzWith 1 (fun U : MP G ι => U.mapDomain σ) :=
    lipschitzWith_iff_dist_le_mul.mpr fun U V => by simpa using MP.dist_mapDomain_le U V σ
  constructor
  · exact (c.continuous.tendsto X₀).comp k.tendsto_left
  · exact (c.continuous.tendsto Y₀).comp k.tendsto_right
  · simpa using k.left
  · simpa using k.right

namespace Slots

variable {S : Space} {A : Slots G ι S} {σ : κ → ι} {P Q : Chart G κ}

namespace Generated

theorem tri_reindex (ha : A.Generated) [Infinite κ] (hσ : Function.Injective σ)
    (h : P.wire ≠ Q.wire) (f : Profile G) :
    (A.reindex σ).tri P Q f =
      A.tri (P.reindex σ) (Q.reindex σ) f := by
  rw [Slots.tri_reindex, ha.generate (P := P.reindex σ) (Q := Q.reindex σ) h _
    (infinite_range_of_injective hσ)]

theorem kernel_reindex (ha : A.Generated) [Infinite κ] (hσ : Function.Injective σ)
    (h : P.wire ≠ Q.wire) (f X Y) :
    (A.reindex σ).kernel P Q f X Y =
      A.kernel (P.reindex σ) (Q.reindex σ) f (X.mapDomain σ) (Y.mapDomain σ) := by
  rw [kernel, kernel, ha.tri_reindex hσ h, box_reindex,
    Chart.reindex_cut, Chart.reindex_cut]

theorem reindex (ha : A.Generated) (hσ : Function.Injective σ) :
    (A.reindex σ).Generated where
  mds := ha.mds.reindex hσ
  mobile := ha.mobile.reindex σ
  generate {P Q} h f {E} hE := by
    have : Infinite κ := infinite_univ_iff.mp (hE.mono (subset_univ _))
    rw [triOn_reindex, ha.tri_reindex hσ h]
    apply ha.generate
    · exact h
    · exact hE.image hσ.injOn

end Generated

namespace Seams

variable [Infinite κ]

private theorem reindex_size (ha : A.Seams) (hσ : Function.Injective σ)
    (h : P.wire ≠ Q.wire) (f) :
    ((A.reindex σ).box P Q).size ((A.reindex σ).tri P Q f) = A.number f P.width Q.width := by
  have h' : (P.reindex σ).wire ≠ (Q.reindex σ).wire := h
  rw [ha.tri_reindex hσ h, box_reindex, ha.size h', Chart.width_reindex, Chart.width_reindex]

theorem number_reindex (ha : A.Seams) (hσ : Function.Injective σ) :
    (A.reindex σ).number = A.number := by
  funext f d e
  unfold number
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨P, Q, h, rfl, rfl, rfl⟩
    refine ⟨P.reindex σ, Q.reindex σ, h, by simp, by simp, ?_⟩
    rw [ha.tri_reindex hσ h, box_reindex]
  · rintro ⟨P, Q, h, rfl, rfl, rfl⟩
    let τ : ι → κ := fun _ => Classical.arbitrary _
    have h' : (P.reindex τ).wire ≠ (Q.reindex τ).wire := h
    refine ⟨P.reindex τ, Q.reindex τ, h', by simp, by simp, ?_⟩
    rw [ha.reindex_size hσ h', ha.size h, Chart.width_reindex, Chart.width_reindex]

omit [Infinite κ] in
private theorem mapKnee (σ : κ → ι) {l : Filter α} {z m} {X Y : α → MP G κ} {X₀ Y₀}
    (k : Knee l z m P.width Q.width X Y X₀ Y₀) :
    Knee l z m (P.reindex σ).width (Q.reindex σ).width
      (fun a => (X a).mapDomain σ) (fun a => (Y a).mapDomain σ)
      (X₀.mapDomain σ) (Y₀.mapDomain σ) := by
  simpa using k.mapDomain σ

theorem reindex (ha : A.Seams) (hσ : Function.Injective σ) :
    (A.reindex σ).Seams where
  toGenerated := ha.toGenerated.reindex hσ
  market := by rw [ha.number_reindex hσ]; exact ha.market
  size h f := by rw [ha.reindex_size hσ h, ha.number_reindex hσ]
  band_size {_ _ _ _ _} b {P Q} h hp hq := by
    have h' : (P.reindex σ).wire ≠ (Q.reindex σ).wire := h
    simpa only [box_reindex, ha.tri_reindex hσ h, Chart.width_reindex] using
      ha.band_size b h' (by simpa) (by simpa)
  kernel_size {_ _ _ _ _} b {P Q} h hp hq {_ _ _ _} k := by
    have h' : (P.reindex σ).wire ≠ (Q.reindex σ).wire := h
    simpa only [box_reindex, ha.kernel_reindex hσ h, MP.mass_mapDomain] using
      ha.kernel_size b h' (by simpa) (by simpa) (mapKnee σ k)
  kernel_gap {_ _ _ _ _} b {P Q} h hp hq {_ _ _ _} k {_ _ _ _} k' hXY := by
    have h' : (P.reindex σ).wire ≠ (Q.reindex σ).wire := h
    simp only [ha.kernel_reindex hσ h]
    apply ha.kernel_gap b h' (by simpa) (by simpa) (mapKnee σ k) (mapKnee σ k')
    rw [MP.zoom_mapDomain, MP.zoom_mapDomain, ← Finsupp.mapDomain_add,
      ← Finsupp.mapDomain_add, ← MP.mapDomain_sub _ _ hσ, MP.mass_mapDomain]
    exact hXY

end Seams

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
