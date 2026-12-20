module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Wind
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Notate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

/-- Group for stationary curves: mesh pitches out to O(cutoff). -/
def Notes : AddSubgroup ((fixed ℝ).El) where
  carrier := { x | Locked x ∧ x ≼ cutoff }
  zero_mem' := ⟨Locked.zero,by trop⟩
  add_mem' := by rintro _ _ ⟨a,h⟩ ⟨b,k⟩; exact ⟨a.add b,by trop⟩
  neg_mem' := by rintro _ ⟨a,h⟩; exact ⟨a.neg,by trop⟩

def pitch (k : ℕˢ) : Notes := ⟨ruler k * mesh, by
  constructor
  · rw [show ruler k = (((2 : ℕˢ)^pad k:ℕˢ):ℝˢ) by unfold ruler; standardize; push_cast; rfl]
    exact .nat _
  · have : ruler k ≤ 2 * ruler kTop := by
      rw [← ruler_step kTop le_rfl]
      unfold ruler pad
      standardize
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    trop [headway]⟩

theorem pitch_base : (pitch 0).val = mesh := by
  have : ruler 0 = 1 := by unfold ruler pad; standardize; simp
  simp [pitch,this]

theorem pitch_repeat (k) (h : k ≤ kTop) :
    pitch (k+1) = pitch k + pitch k := by
  apply Subtype.ext; simp [pitch,ruler_step k h]; ring

private theorem raw_epoch (q : Design.Schedule) (k j : ℕ) (m : ℝ)
    (hk : k < q.targets) (hj : j < q.length) :
    let t := (q.targets - (k+1)) * q.length + j
    t < q.rounds ∧
    ((q.tap t).r * m = if j < q.targets then
      (if j ≤ k then 2 ^ min (k-j) (q.targets+1) * m else 0)
      else 2 ^ min k (q.targets+1) * m) ∧
    ((2:ℝ) ^ (q.tap t).b)⁻¹ = (if j < q.targets then 1/2 else (q.R:ℝ)⁻¹) := by
  obtain ⟨a,b⟩ := q.epoch k j hk hj
  dsimp only
  rw [b, min_eq_left (by omega), min_eq_left (by omega), one_div]
  split_ifs <;> simp [a,Design.Schedule.R]

@[internal] def blendTap (t : ℕˢ) : ℝˢ := ((2:ℝˢ)^depthTap t)⁻¹

private theorem bridge :
    kTop = ★[q:=schedule](q.targets) ∧ stride = ★[q:=schedule](q.length) ∧
    knob = ★[q:=schedule](q.R) := by
  unfold stride repeats knob biasBits schedule
  standardize; exact ⟨rfl,rfl,rfl⟩

private theorem epoch (k j : ℕˢ) (hk : k < kTop) (hj : j < stride) :
    let t := slot (k+1) + j
    t < endTime ∧
    (sizeTap t = if j < kTop then
      (if j ≤ k then (pitch (k-j)).val else 0) else (pitch k).val) ∧
    blendTap t = (if j < kTop then 1/2 else (knob:ℝˢ)⁻¹) := by
  simp only [pitch]
  unfold slot ruler pad
  rw [← sched_rounds,bridge.1,bridge.2.1,bridge.2.2]
  rw [bridge.1] at hk; rw [bridge.2.1] at hj
  standardize with hk hj
  push_cast
  exact raw_epoch _ _ _ _ hk hj

theorem pre (k j : ℕˢ) (hk : k < kTop) (hj : j < kTop) :
    let t := slot (k+1) + j
    t < endTime ∧
    (sizeTap t = if j ≤ k then (pitch (k-j)).val else 0) ∧ blendTap t = 1/2 := by
  simpa only [ite_eq_left hj] using epoch k j hk (by unfold stride; standardize with hj; omega)

theorem post (k j : ℕˢ) (hk : k < kTop) (hj : j < repeats) :
    let t := slot (k+1) + kTop + j
    t < endTime ∧
    sizeTap t = (pitch k).val ∧ blendTap t = (knob:ℝˢ)⁻¹ := by
  rw [add_assoc]
  simpa only [ite_eq_right (show ¬ kTop + j < kTop by standardize; omega)] using
    epoch k (kTop+j) hk (by unfold stride; standardize with hj; omega)
