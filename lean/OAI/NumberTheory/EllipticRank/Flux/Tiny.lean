module
public import OAI.NumberTheory.EllipticRank.Flux.Atlas
public import OAI.NumberTheory.EllipticRank.Flux.Seat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

theorem tiny_of_cloud (n : ℕˢ) (h : (n : ℝˢ) ≤ Cloud 2) : n ≤ tinyHorizon := by
  have c : Cloud 1 ≤ (horizonN : ℝˢ) := by
    change _ ≤ horizonH; trop
  have d : ((idx : ℝˢ) + 1) * Slack 2 ≤ Slack 1 := by trop
  apply le_tinyHorizon
  unfold Cloud at c h
  standardize with c d h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  rw [← Real.exp_nat_mul]
  push_cast
  exact (Real.exp_le_exp.mpr d).trans c
