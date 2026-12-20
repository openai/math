module
public import OAI.NumberTheory.BSD.Prob.Label.UltraDefs
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import OAI.NumberTheory.BSD.Prob.Label.Ultra

public section

namespace OAI.NumberTheory.BSD.Label
open MeasureTheory Set TopologicalSpace HeckeWeil.AR

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
variable [PseudoMetrizableSpace K] [OpensMeasurableSpace K]
variable {I : Type*} {L : I → Type*} {M : Type*}
variable [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M}
variable {x : ∀ i, Label (L i) K} {y : Label M K}

theorem relUltra_of_open_le (hc : CutTransfer cut)
    (h : ∀ s, IsOpen s → y.ev s ≤ cut (fun i => (x i).ev s)) :
    RelUltra cut x y := by
  have hu (s) (hs : y.mass (frontier s) = 0) : y.ev s ≤ cut (fun i => (x i).ev s) :=
    calc
      _ = y.ev (interior s) := (y.ev_congr (interior_ae_eq_of_null_frontier hs)).symm
      _ ≤ _ := (h _ isOpen_interior).trans (hc.mono fun i => (x i).ev_mono interior_subset)
  refine (relUltra_iff_null_frontier hc.mono).mpr fun s hm hs => ?_
  let b := cut (fun i => (x i).ev s)
  have hiz : y.ev sᶜ ⊓ b = ⊥ := by
    refine le_bot_iff.mp ((inf_le_inf (hu _ (by rwa [frontier_compl])) le_rfl).trans ?_)
    unfold b
    simp only [← hc.inf, ← ev_inter _ hm, compl_inter_self, ev_empty, hc.bot, le_refl]
  change b = _
  calc
    b = (y.ev s ⊔ y.ev sᶜ) ⊓ b := by rw [← ev_union, union_compl_self, ev_univ, top_inf_eq]
    _ = _ := by rw [sup_inf_assoc_of_le _ (hu _ hs), hiz, sup_bot_eq]

end OAI.NumberTheory.BSD.Label
namespace OAI.NumberTheory.BSD.Label
open Set Metric TopologicalSpace HeckeWeil.AR Filter
open scoped Topology

variable {K : Type*} [PseudoMetricSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
variable {I : Type*} {L : I → Type*} {M : Type*}
variable [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M}
variable {x : ∀ i, Label (L i) K} {y : Label M K}

/-- It is enough in `open_le` to test on basis sets and allow a vanishing
thickening and vanishing rank error. -/
theorem relUltra_of_gap (hc : CutTransfer cut)
    {B : Set (Set K)} (hB : IsTopologicalBasis B) (hbc : B.Countable)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ U ∈ B, ∀ n,
      gap (y.ev U) (cut (fun i => (x i).ev (thickening (r n) U))) ≤ r n) :
    RelUltra cut x y := by
  refine relUltra_of_open_le hc (fun s hs => ?_)
  let D := {U ∈ B | ∃ r > 0, thickening r U ⊆ s}
  have hcD : Countable D := (hbc.mono (sep_subset ..)).to_subtype
  have hcov : s ⊆ ⋃ U : D, (U : Set K) := by
    intro z hz
    obtain ⟨a, ha, hs⟩ := Metric.isOpen_iff.mp hs z hz
    obtain ⟨U,hU,hzU,hsub⟩ := hB.exists_subset_of_mem_open
      (Metric.mem_ball_self (x := z) (half_pos ha)) Metric.isOpen_ball
    refine mem_iUnion.mpr ⟨⟨U,hU,a/2,half_pos ha,?_⟩,hzU⟩
    refine (thickening_subset_of_subset _ hsub).trans ((thickening_ball ..).trans ?_)
    rwa [add_halves]
  refine (y.ev_mono hcov).trans ?_
  rw [ev_iUnion]
  refine iSup_le fun U => gap_eq_zero.mp (le_antisymm (ge_of_tendsto hr ?_) (gap_nonneg ..))
  obtain ⟨a, ha, hs⟩ := U.property.2
  filter_upwards [hr.eventually (ge_mem_nhds ha)] with n hn
  exact (gap_anti_right _ (hc.mono fun i =>
    (x i).ev_mono ((thickening_mono hn _).trans hs))).trans (h U U.property.1 n)

end OAI.NumberTheory.BSD.Label
