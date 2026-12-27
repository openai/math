module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Controlled families and completeness
-/

namespace BSD.P2.Realization
open Probe Probe.RAb P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable (R : Realization) (D : R.Rect)

lemma V_dcost {r : ℝ} (hr : r < 1) : (R.V D).dcost r = 0 := by
  unfold Lat.dcost Ban.dcost
  change h ((Part.image ⊤ (R.V D).incl) ⊓ _) ⊥ = 0
  rw [← Part.image_preimage, R.V_discrete D hr, Part.image_bot, h_self]

lemma V_ccost {r : ℝ} (hr : 1 ≤ r) : (R.V D).ccost r = 0 := by
  apply le_bot_iff.mp
  apply ((R.V D).ccost_anti hr).trans
  unfold Lat.ccost Ban.ccost
  exact (h_eq_zero.mpr (R.V_round D)).le

lemma controlled_V {I : Type*} (u : I → ℝ) (E : I → R.Rect) :
    Lat.Controlled u (fun i => R.V (E i)) := by
  refine ⟨1, fun t _ i _ => ?_⟩
  rw [Growth.one_apply, R.V_dcost _ (Real.exp_lt_one_iff.mpr (by norm_num)),
    R.V_ccost _ (Real.one_le_exp (by norm_num))]
  exact ⟨bot_le,bot_le⟩

lemma V_isControlled : (R.V D).IsControlled :=
  R.controlled_V _ (fun _ => D)

lemma W_isControlled : R.W.IsControlled := R.V_isControlled _

theorem complete_plotΛ : Complete R.W.plot R.rankΛ := by
  exact R.W.complete_plot R.W_dim

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
