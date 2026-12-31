module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Extraction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Prescribing the exponent

We have a cube of models whose rate image contains a ball. We only want to prescribe the frequency
decay rate. For a sufficiently small value, take its inverse as the target
parameter, and select the center of the ball.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open scoped StableAttractors.Price

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.First

theorem at_trial [Cut] [Trial] (a : Landing.Disk)
    (k : ℕ) (hk : k ≤ Cut.M) :
    ∃ S : Seed k, S.m.v.κ = J⁻¹ := by
  have hp := half_pos Cycle.delta_pos
  obtain ⟨u, ui, hit⟩ := a.rate_image (Metric.mem_ball_self hp)
  have hu := interior_subset ui
  have geo := a.geo hu
  obtain ⟨d, hd, cap⟩ := (a.visit hu).cap
  have size : max 20 (k : ℕ∞) ≤ Cut.M := by
    refine max_le ?_ (Nat.cast_le.mpr hk)
    exact_mod_cast le_trans (by decide : 20 ≤ 10000) Cut.hM
  let S : Seed k :=
    { e := a.e
      g := a.g u
      h := a.h u
      m := a.m u
      L := period
      pos := geo.pos
      he := lt_trans (by norm_num) a.he
      ein_zero := fun _ hx => a.ein_zero hu (domain_ne hx) hx
      dilation := a.echo hu
      inner := fun _ hx => a.inner hx
      outer := fun hx hx' => cap _ hx ((neg_lt_zero.mpr hd).trans_le hx')
      good := geo.good.of_le (size.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by decide)))
      horizon := fun s => (geo.horizon s).of_le size
      periodic := geo.horPeriodic
      mark := geo.mark
      slow := geo.rates.small.trans (by norm_num)
      on_graph := geo.mark_gap
      signs := geo.signs
      reach := geo.reach }
  exact ⟨S, congrFun hit 0⟩

theorem at_large (k : ℕ) : ∀ᶠ j : ℝ in atTop, ∃ S : Seed k, S.m.v.κ = j⁻¹ := by
  let : Cut := ⟨max 10000 k, _, le_max_left .., le_rfl⟩
  have h := disk_trial
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map] at h
  obtain ⟨d, hd⟩ := h.exists
  obtain ⟨c, hc⟩ := hd.exists
  obtain ⟨a, ha⟩ := hc.exists
  filter_upwards [ha, eventually_ge_atTop 1] with j hj large
  obtain ⟨b, hb⟩ := hj.exists
  obtain ⟨p, ⟨disk⟩⟩ := hb.exists
  let : Trial := ⟨d, c, a, j, b, p⟩
  have hJ : J = j := max_eq_right large
  rw [← hJ]
  exact at_trial disk k (le_max_right ..)

public theorem interval (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioo 2 (2 + ε), ∃ S : Seed k, 4 / (2 - S.m.v.κ) = b := by
  obtain ⟨M, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (at_large k))
  have pos := (h M le_rfl).1
  refine ⟨1/M, one_div_pos.mpr pos, fun b hb => ?_⟩
  obtain ⟨S, hit⟩ := (h (b/(2*(b-2))) (by price only [pos, hb])).2
  refine ⟨S, ?_⟩
  rw [hit]
  price +ideal only [hb]

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
