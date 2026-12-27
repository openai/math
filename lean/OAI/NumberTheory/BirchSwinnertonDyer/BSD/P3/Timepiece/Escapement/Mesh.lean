module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Block

/-! Step approximation to the identity in the seat window. The partitions
use precisely the time-code of the phase mesh, so that a further
approximation sees the original block exactly. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
open Filter Set _root_.MeasureTheory MeasureTheory
open Phase PhaseBlock

variable (p : Nat.Primes) (n : ℕ)
local notation "W" => Ico 0 (period p)

private def code : SimpleFunc ℝ (Set (Fin n)) where
  toFun := tcode n
  finite_range' := toFinite _
  measurableSet_fiber' s := by
    change MeasurableSet {x | tcode n x = s}
    simp only [Set.ext_iff, tcode, _root_.Set.ofPred_forall, _root_.Set.mem_ofPred_eq]
    exact MeasurableSet.iInter fun i => by
      by_cases h : i ∈ s
      · simpa [h] using (isOpen_ttest i).measurableSet
      · simp only [h, iff_false]
        exact (isOpen_ttest i).measurableSet.compl

open Classical in
def scanTime : SimpleFunc ℝ ℝ :=
  (code n).map fun s => if h : ∃ t ∈ W, tcode n t = s then h.choose else 0

theorem scanTime_mem (t : ℝ) : scanTime p n t ∈ W := by
  rw [scanTime, SimpleFunc.map_apply]
  split
  · rename_i h; exact h.choose_spec.1
  · exact ⟨le_rfl, period_pos _⟩

theorem scanTime_code {m} (h : m ≤ n) (t : ℝ) (ht : t ∈ W) :
    tcode m (scanTime p n t) = tcode m t := by
  have e : ∃ u ∈ W, tcode n u = code n t := ⟨t, ht, rfl⟩
  rw [scanTime, SimpleFunc.map_apply, _root_.dite_eq_left e]
  exact congrArg (fun s => Fin.castLE h ⁻¹' s) e.choose_spec.2

@[expose]
def sketch : SeatMode p where
  time := scanTime p n
  measurable := (scanTime p n).measurable
  bound := fun _ _ => scanTime_mem ..

open TopologicalSpace in
theorem scanTime_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ W, dist (scanTime p n t) t < ε := by
  have h (x : ℝ) : ∃ i, x ∈ ttest i ∧ ttest i ⊆ Metric.ball x (ε/2) :=
    (basisSeq isTopologicalBasis_opens).choose_spec.2 _ _ (Metric.ball_mem_nhds x (half_pos hε))
  choose i mem sub using h
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := 0) (b := period p)).elim_nhds_subcover
    (fun x => ttest (i x)) fun x _ => (isOpen_ttest _).mem_nhds (mem x)
  have ev : ∀ᶠ n in atTop, ∀ x ∈ s, i x < n :=
    (eventually_all_finset s).mpr fun _ _ => eventually_gt_atTop _
  filter_upwards [ev] with n hn t ht
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hs (Ico_subset_Icc_self ht))
  have a : scanTime p n t ∈ ttest (i x) := by
    change (⟨_, hn x hx⟩ : Fin n) ∈ tcode n _
    rw [scanTime_code _ _ le_rfl _ ht]
    exact hx'
  calc
    _ ≤ _ := dist_triangle_right _ _ x
    _ < ε/2 + ε/2 := add_lt_add (sub x a) (sub x hx')
    _ = ε := add_halves ε

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
