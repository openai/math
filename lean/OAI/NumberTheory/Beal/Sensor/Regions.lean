module

public import OAI.NumberTheory.Beal.Sensor.Slots
public import OAI.NumberTheory.Beal.Profile.Band

/-!
# Limiting regions for noise

 The parameters ensure that the
`lead` (leading coefficient of the noise lines) is minimized in slot
`j` on the corresponding band, with the terminal slot taking the tail.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open MeasureTheory Profile Set

variable (B : Band)

/-- Slope per unit large step. -/
def rate (n : ℕ) : ℝ := (bandAt B n).lo / (1 - ratio B)

/-- Varying part of the leading coefficient of the costs. -/
def lead (n : ℕ) (r : ℝ) : ℝ := rate B n / r - n

theorem rate_pos (n : ℕ) : 0 < rate B n :=
  div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _))

theorem lo_succ (n : ℕ) : (bandAt B (n+1)).lo = (bandAt B n).hi := by
  rw [bandAt_lo, bandAt_hi, pow_succ, div_mul_eq_div_div_swap]
  rw [show B.lo / ratio B = B.hi by
    unfold ratio; field_simp [B.pos.ne']]

theorem lo_mono : Monotone (fun n => (bandAt B n).lo) :=
  monotone_nat_of_le_succ fun n => (bandAt B n).lt.le.trans_eq (lo_succ ..).symm

theorem lo_base (n : ℕ) : B.lo ≤ (bandAt B n).lo := by
  simpa using lo_mono B (Nat.zero_le n)

theorem rate_succ (n : ℕ) : rate B (n+1) = rate B n + (bandAt B n).hi := by
  have h : (bandAt B n).lo = ratio B * (bandAt B n).hi :=
    (div_eq_iff (bandAt B n).hi_pos.ne').mp (ratio_bandAt B n)
  have : 0 < 1 - ratio B := sub_pos.mpr (ratio_lt _)
  rw [rate, lo_succ, rate, h]
  field_simp
  ring

theorem lead_succ (n : ℕ) (r : ℝ) :
    lead B (n+1) r - lead B n r = (bandAt B n).hi / r - 1 := by
  rw [lead, rate_succ, add_div, lead]
  push_cast
  ring

variable {N : ℕ}

/-- Region of activity (up to endpoints). -/
def region (j : Fin (N+1)) : Set ℝ :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else (bandAt B j.val : Set ℝ)

theorem region_cast (j : Fin N) : region B j.castSucc = (bandAt B j.val : Set ℝ) := by
  simp [region]

theorem measurableSet_region (j : Fin (N+1)) : MeasurableSet (region B j) := by
  unfold region; split
  · exact measurableSet_Ici
  · exact Band.measurableSet _

variable {B}

theorem mem_region {j : Fin (N+1)} {r : ℝ} :
    r ∈ region B j ↔
      (bandAt B j.val).lo ≤ r ∧ (j ≠ Fin.last N → r < (bandAt B j.val).hi) := by
  unfold region
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h, Band.mem_iff]

theorem region_subset (B : Band) (j : Fin (N+1)) :
    region B j ⊆ Ici B.lo := fun _ h => (lo_base ..).trans (mem_region.mp h).1

theorem region_unique {j k : Fin (N+1)} {r : ℝ}
    (hj : r ∈ region B j) (hk : r ∈ region B k) : j = k := by
  wlog h : j ≤ k
  · exact (this hk hj (le_of_not_ge h)).symm
  by_contra hne
  have hlt : j < k := lt_of_le_of_ne h hne
  have hj' := (mem_region.mp hj).2 (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))
  rw [← lo_succ] at hj'
  exact (not_lt_of_ge ((lo_mono B (Nat.succ_le_iff.mpr hlt)).trans (mem_region.mp hk).1)) hj'

private theorem mem_region_of_min {r : ℝ} (hr : B.lo < r)
    (he : ∀ n, r ≠ (bandAt B n).hi)
    {j : Fin (N+1)} (hj : ∀ k : Fin (N+1), lead B j.val r ≤ lead B k.val r) :
    r ∈ region B j := by
  have hp := B.pos.trans hr
  rw [mem_region]
  constructor
  · cases j using Fin.cases with
    | zero => simpa using hr.le
    | succ j =>
      rw [Fin.val_succ, lo_succ, ← div_le_one hp, ← sub_nonpos, ← lead_succ]
      exact sub_nonpos.mpr (hj j.castSucc)
  · intro h
    refine lt_of_le_of_ne ?_ (he _)
    cases j using Fin.lastCases with
    | last => exact False.elim (h rfl)
    | cast j =>
      rw [← one_le_div hp, ← sub_nonneg, ← lead_succ]
      exact sub_nonneg.mpr (hj j.succ)

variable (B)

structure Winner (j : Fin (N+1)) (r : ℝ) : Prop where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin (N+1)} : k ≠ j → lead B j.val r < lead B k.val r

theorem ae_winner (N : ℕ) :
    ∀ᵐ r ∂logHaar, r < B.lo ∨ ∃ j : Fin (N+1), Winner B j r := by
  have h (x : ℝ) : ∀ᵐ r ∂logHaar, r ≠ x := by simp [ae_iff]
  filter_upwards [h B.lo, ae_all_iff.mpr (fun n => h (bandAt B n).hi)] with r hr he
  rcases hr.lt_or_gt with hr|hr
  · exact .inl hr
  · obtain ⟨j,hj⟩ := Finite.exists_min (fun j : Fin (N+1) => lead B j.val r)
    have hj' := mem_region_of_min hr he hj
    refine .inr ⟨j, hr, hj', fun {k} hk => ?_⟩
    exact lt_of_not_ge fun h => hk <| region_unique
      (mem_region_of_min hr he fun _ => h.trans (hj _)) hj'

theorem integrableOn_region_inv (j : Fin (N+1)) :
    IntegrableOn (fun r => r⁻¹) (region B j) logHaar :=
  (logHaar_integrableOn_Ici_inv B.pos).mono_set (region_subset ..)

theorem integral_region_inv (j : Fin (N+1)) :
    ∫ r in region B j, r⁻¹ ∂logHaar = prob B j / B.lo := by
  unfold prob region
  split
  · rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      logHaar_integral_Ioi_inv (bandAt _ _).pos, bandAt_lo, inv_div, mul_one]
  · rw [Band.integral_inv, Band.width, ← lo_succ, one_div, one_div,
      bandAt_lo, bandAt_lo, inv_div, inv_div, pow_succ]
    ring

end OAI.NumberTheory.Beal.Sensor
