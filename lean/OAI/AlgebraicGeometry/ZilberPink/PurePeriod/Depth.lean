module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Boundary depth
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Set Filter Topology

variable {I : Type*}

/-- Complement of coordinate boundary. -/
def away (b : Finset I) : Set (I → ℂ) := {z | ∀ i ∈ b, z i ≠ 0}

lemma isOpen_away (b : Finset I) : IsOpen (away b) :=
  isOpen_iff_mem_nhds.mpr fun _ h => show ∀ᶠ y in 𝓝 _, y ∈ away b from
    b.eventually_all.mpr fun i hi => (continuous_apply i).continuousAt.eventually_ne (h i hi)

/-- Size function. Only used on `away`. -/
def depth (b : Finset I) (z : I → ℂ) : ℝ :=
  2 + ∑ i ∈ b, |Real.log ‖z i‖|

lemma two_le_depth (b) (z : I → ℂ) : 2 ≤ depth b z := by
  rw [depth]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma log_le_depth {b} (z : I → ℂ) {i} (hi : i ∈ b) :
    |Real.log ‖z i‖| ≤ depth b z :=
  (Finset.single_le_sum (f := fun i => |Real.log ‖z i‖|) (fun _ _ => abs_nonneg _) hi).trans
    (le_add_of_nonneg_left (by norm_num))

lemma soft_depth {α : Type*} {l : Filter α} {B : α → ℝ} {z : α → I → ℂ} {b : Finset I} :
    Soft l B (fun t => depth b (z t)) ↔
      ∀ i ∈ b, Soft l B (fun t => Real.log ‖z t i‖) := by
  constructor
  · exact fun h i hi => h.of_le (.of_forall fun _ => log_le_depth _ hi)
  · exact fun h => (Soft.const 2).add (Soft.sum fun i hi => (h i hi).norm)

lemma diag_tendsto (b : Finset I) (y : I → ℂ) :
    Tendsto (fun z : ℂ => y + z • (1 : I → ℂ)) (𝓝[≠] 0) (𝓝[away b] y) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (show Continuous (fun z : ℂ => y + z • (1 : I → ℂ)) from
      continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  · refine b.eventually_all.mpr fun i _ => ?_
    simpa [Ne, add_eq_zero_iff_neg_eq] using
      (show ∀ᶠ z in cofinite, -y i ≠ z by
        simp [eventually_cofinite, eq_comm (a := -y i)]).filter_mono (nhdsNE_le_cofinite 0)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
