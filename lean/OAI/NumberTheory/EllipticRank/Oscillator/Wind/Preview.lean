module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Reel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf

set_option synthInstance.maxSize 4096

def tickDepth : ℕˢ := ★[q := schedule,k := bits](q.depth + k)

namespace Drift

@[internal] def packet (t j : ℕˢ) : ℕˢ := ★[q := schedule,k := bits](q.packet k t j)

/-- Offset in mesh steps, for the raw curve at time zero
to compensate drift during taps. -/
def preview : ℕˢ := ★[q := schedule](q.sumR q.rounds)

theorem sched_rounds :
    ★[q := schedule](q.rounds) = endTime := by
  unfold endTime stride repeats knob biasBits schedule
  standardize; rfl

theorem tick_depth_bound :
    tickDepth ≤ Qbits 820 := by
  have j : (biasBits : ℝˢ) ≤ knob := by
    unfold knob; standardize; exact_mod_cast (Nat.lt_two_pow_self ..).le
  have e := sched_rounds
  have k : (tickDepth:ℝˢ) ≤ endTime * (biasBits + (2:ℝˢ)) + bits := by
    unfold tickDepth biasBits
    standardize with e
    rw [← e]; exact_mod_cast Nat.add_le_add_right (Design.Schedule.deep_bound ..) _
  exact_mod_cast (show (tickDepth:ℝˢ) ≤ Qbits 820 by unfold bits at k; trop [bounds])

theorem tick_rounds_bound : endTime ≤ Qbits 820 := by
  exact_mod_cast (show (endTime:ℝˢ) ≤ Qbits 820 by trop [bounds])

theorem preview_bounds :
    0 ≤ (preview:ℝˢ) ∧ 2 * (preview:ℝˢ) * mesh ≺ cutoff := by
  have e := sched_rounds
  have d : ★[q := schedule](q.targets) = kTop := by unfold schedule; standardize; rfl
  have a : 0 ≤ (preview:ℝˢ) := by cash
  have b : (preview:ℝˢ) ≤ endTime * ruler kTop := by
    unfold preview ruler pad
    standardize with e d
    rw [← e, ← d,min_eq_left (by omega)]
    exact_mod_cast Design.Schedule.sumR_bound ..
  trop [bounds,headway]

theorem packet_final (j) :
    packet endTime j * mesh = stamp j := by
  have a : 2*(preview:ℝˢ) ≤ steps := by trop [preview_bounds]
  have e := sched_rounds
  unfold packet stamp
  unfold preview at a
  standardize with e a
  norm_cast at a
  rw [← e, Design.Schedule.packet_end _ _ _ _ a]

private theorem gap0 (q : Design.Schedule) (k i j t : ℕ) (b : t ≤ i) (e : i = q.rounds) :
    |(q.packet k t j : ℝ)-q.packet k i j| ≤ 2 * q.sumR q.rounds := by
  subst i
  obtain ⟨x,y⟩ := q.packet_bounds k _ j b
  obtain ⟨z,w⟩ := q.packet_bounds k _ j le_rfl
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

theorem smear {t} (b : t ≤ endTime) (j) :
    |packet t j * mesh - stamp j| ≤ cutoff := by
  have e := sched_rounds
  have h : |(packet t j:ℝˢ) - packet endTime j| ≤ 2 * preview := by
    unfold packet preview
    standardize with b e
    exact gap0 _ _ _ _ _ b e.symm
  rw [← packet_final,← sub_mul]
  trop [preview_bounds]
