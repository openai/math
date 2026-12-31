module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import Mathlib.Topology.LocallyClosed -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityShore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK

-- internal

/-!
# Geometry of the middle and far bands

Middle and far pieces over an admissible spatial band carry regular,
locally closed spacetimes. Also middle-piece labels parametrize the
expanded fold by a coordinate diffeomorphism.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- Admissible spatial band. -/
structure NiceBand (d : ℝ) (B : Set (X 3)) : Prop where
  thick : Thick B
  lc : IsLocallyClosed B
  lower : ∀ ⦃x⦄, x ∈ B → 1 - d ≤ len x

variable {d : ℝ} {B : Set (X 3)} {x : X 3}

lemma isOpen_wideBand (d : ℝ) : IsOpen (wideBand d) := /-impl-/
  isOpen_lt continuous_const continuous_len

lemma preBand_subset (hd : 0 < d) : preBand ⊆ wideBand d := /-impl-/
  fun _ hx => lt_of_lt_of_le (sub_lt_self _ hd) hx

lemma niceBand_wide (d : ℝ) : NiceBand d (wideBand d) := /-impl-/
  ⟨thick_of_isOpen (isOpen_wideBand d),
    (isOpen_wideBand d).isLocallyClosed, fun _ h => le_of_lt h⟩

lemma niceBand_closed (d : ℝ) : NiceBand d {x | 1 - d ≤ len x} := /-impl-/
  ⟨thick_exterior _, (isClosed_le continuous_const continuous_len).isLocallyClosed, fun _ h => h⟩

lemma niceBand_pre (hd : 0 < d) : NiceBand d preBand := /-impl-/ by
  have h : NiceBand 0 preBand := by simpa only [preBand, sub_zero] using niceBand_closed 0
  exact ⟨h.thick, h.lc, fun _ hx => le_of_lt (show 1 - d < _ from preBand_subset hd hx)⟩

-- begin internal

private lemma lc_band {I : Set ℝ} (hi : IsLocallyClosed I) (hb : IsLocallyClosed B)
    (g : X 4 → Mat 4) :
    (ST.coord {y : X 4 | y 0 ∈ I ∧ X.tail y ∈ B} g).LC := by
  have : IsLocallyClosed {y : X 4 | y 0 ∈ I ∧ X.tail y ∈ B} :=
    (hi.preimage (continuous_apply 0)).inter (hb.preimage (X.tailL 3).continuous)
  intro p hp
  apply ST.lcAt_coord _ _ hp
  filter_upwards [this.isOpen_coborder.mem_nhds (subset_coborder hp)] with q hq h
  exact Classical.byContradiction fun hn => hq ⟨h, hn⟩

-- end internal

variable {M : Middle} {F : Far}

lemma Middle.lc (M : Middle) (hb : NiceBand d B) : (M.world B).LC := /-impl-/
  lc_band isClosed_Icc.isLocallyClosed hb.lc _

lemma NiceBand.mid_thick (hb : NiceBand d B) : Thick (Middle.region B) := /-impl-/ by
  refine Thick.band ?_ hb.thick
  rw [Thick, interior_Icc, closure_Ioo zero_ne_one]

lemma NiceBand.mid_domain (hb : NiceBand d B) : Middle.region B ⊆ Middle.domain d := /-impl-/
  fun _ hp => ⟨hp.1, hb.lower hp.2⟩

lemma Middle.OK.regular (h : M.OK d) (hb : NiceBand d B) :
    (M.world B).Regular 40 := /-impl-/ by
  refine ST.regular_coord_temporal hb.mid_thick (fun y hy => ?_)
  have q := h.good y (hb.mid_domain hy)
  exact .of_metricAt (q.reg.lower (by decide)) q.temporal

lemma Far.lc (F : Far) (hb : NiceBand d B) : (F.world B).LC := /-impl-/
  lc_band (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed) hb.lc _

lemma NiceBand.far_thick (hb : NiceBand d B) (F : Far) : Thick (F.region B) := /-impl-/ by
  refine Thick.band ?_ hb.thick
  rw [Thick, interior_Ico]
  intro x hx
  rw [closure_Ioo ((hx.1.trans_lt hx.2).ne)]
  exact ⟨hx.1, hx.2.le⟩

lemma NiceBand.far_domain (hb : NiceBand d B) : F.region B ⊆ F.domain d := /-impl-/ by
  intro y hy
  refine ⟨hy.1.1, hy.1.2.le, ?_⟩
  unfold ret
  linarith only [hb.lower hy.2]

lemma Far.OK.regular (h : F.OK d) (hb : NiceBand d B) :
    (F.world B).Regular 40 := /-impl-/ by
  refine ST.regular_coord_temporal (hb.far_thick F) (fun y hy => ?_)
  have m := hb.far_domain hy
  exact .of_metricAt ((h.metric m hy.1.2).lower (by decide)) (h.temporal m hy.1.2)

lemma Middle.mem_labels (M : Middle) (hx : x ∈ wideBand d) :
    M.label x ∈ M.labels d := /-impl-/
  mem_image_of_mem M.label hx

namespace Middle.OK

variable (h : M.OK d) {z : X 3}
include h

lemma loc_mem (hz : z ∈ M.labels d) : M.loc z ∈ wideBand d := /-impl-/ by
  obtain ⟨x, hx, rfl⟩ := hz
  rwa [h.loc_label hx]

lemma label_loc : LeftInvOn M.label M.loc (M.labels d) := /-impl-/ by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.loc_label hx]

lemma loc_label_eventually (hx : x ∈ wideBand d) :
    (M.loc ∘ M.label) =ᶠ[𝓝 x] id := /-impl-/ by
  filter_upwards [(isOpen_wideBand d).mem_nhds hx] with _ hy using h.loc_label hy

-- begin internal

private lemma det_pair (hx : x ∈ wideBand d) :
    (jac M.loc (M.label x)).det ≠ 0 ∧ (jac M.label x).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← Mat.det_mm,
    ← jac_comp ((h.loc_reg _ (M.mem_labels hx)).differentiableAt (by decide))
      ((h.label_reg _ hx).differentiableAt (by decide)),
    jac_congr (h.loc_label_eventually hx), jac_id, Mat.det_one]
  exact one_ne_zero

-- end internal

lemma det_label (hx : x ∈ wideBand d) : (jac M.label x).det ≠ 0 := /-impl-/
  (h.det_pair hx).2

lemma det_loc (hz : z ∈ M.labels d) : (jac M.loc z).det ≠ 0 := /-impl-/ by
  obtain ⟨x, hx, rfl⟩ := hz
  exact (h.det_pair hx).1

lemma isOpen_labels : IsOpen (M.labels d) := /-impl-/ by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have h1 : CAt 1 M.label x := (h.label_reg _ hx).of_le (by decide)
  have h2 : (eJac univ M.label x).det ≠ 0 := by
    rw [eJac_of_cAt thick_univ (mem_univ _) h1]
    exact h.det_label hx
  rw [← (CNearAt.of_cAt h1 (by decide)).map_nhds thick_univ (mem_univ _) h2 univ_mem]
  exact image_mem_map ((isOpen_wideBand d).mem_nhds hx)

end Middle.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
