module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Tack

/-!
# Reserve for the bridges

Here we implement the favor: some simple thresholds. Also a toll
estimate relating the common peak to our ridge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Ultra Set ZoomCalc ZoomCalc.Cart

section
variable [Request] [Design] [Forecast] [Block] [Geod.RoundTheory]

class Shelf [Grain] [Margin] : Prop where
  p : Grain.p ≤ 1 / 10 ^ 4096
  round : roundC ≤ 1 / Grain.p
  ceiling : Margin.ceiling ≤ Grain.p ^ (10 ^ 1024 : ℕ)
  arithmetic : (2:ℝ) ^ (2 ^ 256 : ℕ) ≤ Grain.p⁻¹

/-- Additional smallness, for calibrating a pencil. -/
class RequestScale [Request] [Design] [Forecast] [Block] where
  tiny : ℝ
  pos : 0 < tiny

variable [RequestScale]

class RequestScale.Ready [Grain] : Prop where
  ok : Grain.p < RequestScale.tiny

@[instance_reducible]
def reserve : Favor where
  grants g m := @Shelf _ _ _ _ _ g m ∧ @RequestScale.Ready _ _ _ _ _ g
  preparation := by
    have hr : 0 < roundC := lt_of_lt_of_le zero_lt_one roundC_lower
    have hr' : 0 < (2:ℝ) ^ (2 ^ 256 : ℕ) := pow_pos (by norm_num) _
    refine ⟨min (min (1 / 10 ^ 4096) (1 / roundC)) (min (RequestScale.tiny/2) ((2:ℝ) ^ (2 ^ 256 : ℕ))⁻¹),
      lt_min (lt_min (div_pos zero_lt_one (pow_pos (by norm_num) _))
        (div_pos zero_lt_one hr)) (lt_min (half_pos RequestScale.pos) (inv_pos.mpr hr')), ?_⟩
    intro g hg
    obtain ⟨hg,t⟩ := le_min_iff.mp hg
    obtain ⟨t,a⟩ := le_min_iff.mp t
    obtain ⟨h,h'⟩ := le_min_iff.mp hg
    refine ⟨g.p ^ (10 ^ 1024 : ℕ), pow_pos g.pos _, ?_⟩
    intro m hm
    refine ⟨⟨h, (le_div_iff₀ g.pos).2 ?_, hm, (le_inv_comm₀ hr' g.pos).mpr a⟩,
      ⟨t.trans_lt (half_lt_self RequestScale.pos)⟩⟩
    rw [mul_comm]
    exact (le_div_iff₀ hr).1 h'

theorem stocked [g : Grain] [m : Margin] [h : @Honored _ _ _ _ reserve g m] : Shelf :=
  h.ok.1

theorem RequestScale.paid [g : Grain] [m : Margin] [h : @Honored _ _ _ _ reserve g m] : RequestScale.Ready :=
  h.ok.2

end

section
variable [Grain] [Peaks] [Mounts] [Zoom]

open scoped ZoomCalc.Ferry

lemma toll (z : K) :
    |Peaks.mid.k |z| - ridgeK 0.24 (crownYK z)| ≤ K.real Grain.p := by
  rw [Mounts.eq]
  change |peakK board.p (crownYK |z|) - _| ≤ K.real board.p
  have sm : 11 * K.real board.p^4 ≤ K.real board.p := by
    ferry []
    rw [pow_succ, ← mul_assoc]
    apply mul_le_of_le_one_left board.pos.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ board.pos.le board.small 3)
      (by norm_num : (0:ℝ) ≤ 11)).trans (by norm_num)
  have a := crownYK_bounds z
  have b : |crownYK z| < 0.97 := by rw [abs_of_nonneg a.1]; exact a.2.trans_lt (by norm_num)
  rw [crownYK_abs, board.peakK]
  rcases max_choice (board.topK 0 (crownYK z)) (board.topK 1 (crownYK z)) with h|h
  all_goals
    rw [h]
    exact (board.nearK b _).trans sm

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.reserve
  SmoothBranching.ADS.Ext.Relay.Bridge.stocked
  SmoothBranching.ADS.Ext.Relay.Bridge.RequestScale.paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
