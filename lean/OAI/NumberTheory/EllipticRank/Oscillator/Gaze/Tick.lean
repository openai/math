module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Preview
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Word

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

theorem tick_fit : tickDepth + snip ≤ short := by
  have d : (tickDepth : ℝˢ) ≤ Qbits 820 := by exact_mod_cast Drift.tick_depth_bound
  exact_mod_cast (show (tickDepth : ℝˢ) + snip ≤ short by trop)

theorem tick_ok : tickDepth ≤ full :=
  le_trans (le_trans (by standardize; omega) tick_fit) short_full

/-- Playing words at the depth of the clock tree. -/
abbrev Console.rise (c : Console E V) := c.word tickDepth

abbrev Playable (k : Keys E) := Works tickDepth k

theorem playable {k : Keys E} (h : ∀ n < 2^tickDepth, Tuneful (k n)) :
    Playable k :=
  ⟨tick_fit,h⟩

theorem terse_small_nat {n : ℕˢ} (a : (n : ℝˢ) < Q 30000) : Terse n := by
  unfold Q at a
  have h : n < QN 30000 := by exact_mod_cast a
  let i : HFin (QN 30000) := ★(⟨n,h⟩)
  rw [show n = hval i by standardize; rfl]
  have b : Terse i := terse_card (by brief) (by unfold Q; standardize; simp) _
  brief

theorem terse_tick {j : ℕˢ} (hj : j < 2^tickDepth) : Terse j := by
  have h : j < QN 820 :=
    hj.trans_le (by
      have t := Drift.tick_depth_bound
      unfold QN
      standardize with t; exact Nat.pow_le_pow_right (by decide) t)

  have : (j:ℝˢ) < QN 820 := by exact_mod_cast h
  exact terse_small_nat (by trop)

section
variable (b : Budget)
@[brief] theorem brief_bits : Brief b bits := by unfold bits; brief
@[brief] theorem brief_startSteps : Brief b startSteps := by unfold startSteps; brief
@[brief] theorem brief_schedule : Brief b schedule := by unfold schedule; brief
@[brief] theorem brief_mesh : Brief b mesh := by unfold mesh; brief
@[brief] theorem brief_cutoff : Brief b cutoff := by unfold cutoff; brief
@[brief] theorem brief_steps : Brief b steps := by unfold steps; brief
@[brief] theorem brief_stamp : Brief b stamp := by unfold stamp; brief
@[brief] theorem brief_tickDepth : Brief b tickDepth := by unfold tickDepth; brief
@[brief] theorem brief_gain : Brief b gain := by unfold gain; brief
@[brief] theorem brief_temp : Brief b temp := by unfold temp; brief
@[brief] theorem brief_preview : Brief b Drift.preview := by unfold Drift.preview; brief
