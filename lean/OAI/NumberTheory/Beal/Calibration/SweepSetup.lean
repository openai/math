module

public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions

@[expose] public section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable (s : SweepData K q A J)

def labels [DecidableEq A] [Fintype J] (a : A) : Finset J :=
  Finset.univ.filter (fun j => a ∈ (s.reb j).active)

section
variable [DecidableEq A] [Fintype J]

theorem mem_labels {a : A} {j : J} :
    j ∈ s.labels a ↔ a ∈ (s.reb j).active := by simp [labels]

end

/-- Clipped depths for tested rows. -/
def depth (a : A) : ℝ := max s.base (s.h a)

/-- Clipped depths for each rebate, i.e., through which the slot should count as overlap. -/
def level (a : A) (j : J) : ℝ := max s.base ((s.reb j).f a)

def vol (a : A) : ℝ := ∑ σ, s.len σ a

def band (j : J) : Band := (s.reb j).slot.band

theorem base_le_depth (a : A) : s.base ≤ s.depth a := le_max_left ..

theorem base_le_level (a : A) (j : J) : s.base ≤ s.level a j := le_max_left ..

variable [Fintype A]

def leafCost : ℝ :=
  2 * s.base * s.P.angle.ω * ∑ a, log (Fintype.card (s.P.leaf a).α)

/-- Upper price entropy bill with `c` the per-depth error, `e` a further per-coordinate error. -/
def entropy (c e : ℝ) : ℝ :=
  q * (s.P.angle.ω * ∑ a, (s.depth a - s.base) * (s.vol a + c)) +
  q * Fintype.card A * e

variable [DecidableEq A] [Fintype J]

def markerCost : ℝ :=
  2 * q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a,
    (s.P.angle.leaf (s.band j)).len * (s.top - s.base)

/-- Reward by supplying fresh jets jointly through `H`. -/
def reward (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)

/-- Cost to raise all fresh jets from rebated to full depth. -/
def padding (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)

namespace Valid
variable {g : Rate} {s : SweepData K q A J} (hs : s.Valid g)
include hs

theorem base_nonneg : 0 ≤ s.base := hs.base.1

theorem depth_le (a : A) : s.depth a ≤ g.r 12000 :=
  max_le hs.base.2 (hs.depth a)

theorem slots_eq (a : A) :
    s.slots a = ∑ j ∈ s.labels a, {(s.reb j).slot} := by
  rw [hs.slots, labels, Finset.sum_filter]

theorem markers_eq (t : ℝ) :
    s.P.markers s.slots t = ∑ a, ∑ j ∈ s.labels a, s.P.marker a (s.reb j).slot t := by
  unfold Packet.markers
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs.slots_eq]
  classical
  induction s.labels a using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih => simp [Finset.sum_insert hj, ih]

theorem level_le_depth (a b : A) (j : J) (ha : j ∈ s.labels a)
    (hne : (s.reb j).F a b ≠ 0) : s.level a j ≤ s.depth b :=
  max_le_max_left _ ((hs.rebate j).tri a ((s.mem_labels).mp ha) b hne)

theorem level_le (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ≤ g.r 12000 := by
  have h := (hs.rebate j).inv
  rw [mul_eq_one_comm, ← (hs.rebate j).factor, mul_assoc] at h
  have hex : ∃ b, (s.reb j).F a b ≠ 0 := by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr h a a
  obtain ⟨b, hb⟩ := hex
  exact (hs.level_le_depth a b j ha hb).trans (hs.depth_le b)

end Valid
end SweepData
end OAI.NumberTheory.Beal.Calibration
