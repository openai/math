module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEVacuum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRWindow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# X-wave decay along echoes in the smaller domain

Even restricting to the inside of H, at enhanced backgrounds.
See V E3.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology
open scoped Accelerate FastAdditive

-- begin internal

/-! ## Horizon as window -/

namespace Cyl

/-- Strict gap region (slab times). -/
def strict (H : Horizon) (I : Set ℝ) : Set (X 4) :=
  {x | x 0 ∈ I ∧ gap H x < 0}

namespace IsHorizon

variable {k : ℕ∞} {γ : GField} {H : Horizon} {I : Set ℝ}

section
variable {s : Side} (h : IsHorizon k s γ univ H)
include h

theorem closure_strict (hc : IsClosed I) :
    closure (strict H I) = {x | x 0 ∈ I ∧ gap H x ≤ 0} := by
  refine Subset.antisymm (closure_minimal (fun _ hx => ⟨hx.1, hx.2.le⟩)
    ((hc.preimage (continuous_apply _)).inter h.closed_gap_nonpos)) ?_
  rintro x ⟨ht, hg⟩
  exact mem_closure_iff_frequently.mpr ((h.frequently_gap_neg hg).mono fun y hy =>
    ⟨hy.1.symm ▸ ht, hy.2⟩)

theorem strict_window (hc : IsCompact I) :
    Wave.Energy.Window I (strict H I) where
  sub := fun _ hx => hx.1
  nhds := fun _ hx => inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (h.open_gap_neg.mem_nhds hx.2))
  bounded := (slab_compact hc).isBounded.subset fun _ hx =>
    ⟨h.tube_of_gap hx.2.le, hx.1⟩

end

variable (h : IsHorizon k .inner γ univ H)
include h

/-- The gap is the outflow barrier: at the horizon, strictly timelike futures
strictly increase it, thanks to the null conormal. -/
theorem strict_escapes (hk : 1 ≤ k)
    (ht : ∀ x ∈ tube 1, Temporal (γ x))
    (hc : IsClosed I) :
    Wave.Energy.Escapes (fun x => (Wave.wpOf (γ x)).metric) 1 (strict H I) := by
  refine Wave.Energy.Escapes.of_barrier fun x hx hn => ?_
  rw [h.closure_strict hc] at hx
  have hz : gap H x = 0 :=
    hx.2.eq_or_lt.resolve_right (fun h => hn ⟨hx.1, h⟩)
  have hr : 0 < rad x := lt_trans (by norm_num) (h.rad_mem trivial hz).1
  refine ⟨gap H, (h.reg_gap trivial hr).diff hk, mem_of_superset self_mem_nhdsWithin
    (fun _ hy => hy.2.le.trans hz.ge), ?_⟩
  intro v hv
  have hm := ht x (h.tube_of_gap hx.2)
  have ht' := hm.wpOf_timelike.mp hv
  have hl := h.null x trivial hz
  rw [h.fderiv_gap hk trivial hr, one_mul, Side.sign, neg_one_mul, neg_pos]
  have hf := hm.bil_neg ht' hl.future hl.ne
  rw [Mat.bil_eq_dot, Mat.mv_inv_mv hm.lorentz.det, dotProduct_comm] at hf
  exact hf

end IsHorizon
end Cyl

-- end internal

public section
namespace Background.Good
open Cyl ER

variable {b : Background} {c : Source.Config} [c.EReady] (h : b.Good c)
include h

local notation "g" => b.g Side.inner
local notation "S" => b.law Side.inner
local notation "H" => b.H Side.inner

/-! ### Decay in the smaller domain -/

/-- For a sufficiently regular X-wave solution inside H (extending,
not necessarily as a solution, on the cylinder), pointwise decay through
one derivative along echoes, including on H. -/
theorem x_echo (he : b.Enhanced)
    {v : VecF} (hv : COn 100 v (tube 1))
    (hx : ∀ x, gap H x ≤ 0 → (S).xF g v x = 0)
    {x : X 4} (hi : gap H x ≤ 0) :
    Tendsto (fun n : ℕ => shift (n*b.L) v x) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n : ℕ => shift (n*b.L) (pd i v) x) atTop (𝓝 0) := /-impl-/ by
  -- Set up window s, inside H over the period.
  have r := h.geometry.geo.horizon .inner
  have gp := gap_periodic (h.geometry.geo.horPeriodic .inner)
  have pc := h.piece .inner
  let w := (b.par .inner).xBlock (b.g .inner)
  have comp := pc.x size_200
  have stab : w.Stable 10 .out (ball 1) 0 b.L :=
    comp.valid.stable_of_stable (k := 200) le_rfl (by norm_num) (by norm_num)
      (h.x_decay (by norm_num)) le_rfl (by norm_num) (h.x_stable he)
  let s := strict (b.H .inner) (Icc 0 b.L)
  have cl : closure s = _ := r.closure_strict isClosed_Icc
  have sub : closure s ⊆ Wave.cyl (ball 1) 0 b.L := by
    rw [cl]
    exact fun _ hy => ⟨hy.1, r.tube_of_gap hy.2⟩
  have top y (hy : X.cons 0 y ∈ s) : X.cons b.L y ∈ closure s := by
    refine subset_closure ⟨by simp [pc.pos.le], ?_⟩
    have eq : X.cons b.L y = X.cons 0 y + X.cons b.L 0 := by
      rw [← X.cons_add, zero_add, add_zero]
    rw [eq, gp]
    exact hy.2
  have supp : ∀ f ∈ w.channels, tsupport f.sensor ⊆ s := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    obtain ⟨_, _, hc⟩ := h.setup.inner.channels
    refine (Frozen.xSensor_ts ..).trans ((hc.gauge a ha).sensorSupp.trans ?_)
    intro y hy
    exact ⟨Ioo_subset_Icc_self (by simpa only [zero_add] using hy.1), hy.2.1⟩
  have hm1 : (1 : ℕ∞) ≤ c.M := by
    exact_mod_cast (show 1 ≤ c.M from le_trans (by decide) Source.Config.EReady.large)
  have a : w.Subwindow (ball 1) 0 b.L s :=
    ⟨r.strict_window isCompact_Icc, r.strict_escapes hm1 pc.temporal isClosed_Icc, sub, supp⟩

  -- Shift into the block; use the shifted fields to make a window chain.
  obtain ⟨m, hm⟩ := slip pc.pos (r.tube_of_gap hi)
  let y := x + X.cons (m*b.L) 0
  have hy : y ∈ closure s := by
    rw [cl]
    exact ⟨hm.1, (gp.int_mul m x).trans_le hi⟩

  let u (n : ℕ) := shift (((n-m : ℤ) : ℝ)*b.L) v
  have hu n : COn 100 (u n) (Wave.cyl (ball 1) 0 b.L) :=
    fun _ hz => shift_reg hv _ _ hz.2
  have hr n : EqOn (w.resid (u n)) 0 (closure s) := by
    intro z hz
    have cm := comp.comm (n-m) v
    rw [sub_zero] at cm
    refine (comp.resid ((hu n).lower (by decide)) (sub hz)).trans
      ((congrFun cm z).symm.trans (hx _ ?_))
    rw [cl] at hz
    exact (gp.int_mul (n-m) z).trans_le hz.2

  -- Subwindow decay (continue data, compare on window).
  obtain ⟨lim₀, limi⟩ := a.decay comp.valid le_rfl stab top
    u (fun n => (hu n).lower (by decide)) hr (by
      intro n z _
      unfold u
      rw [pd_shift, pd_shift]
      exact ⟨seam_after_slip .., seam_after_slip ..⟩) hy
  refine ⟨lim₀.congr (shift_after_slip v x m), fun i => (limi i).congr fun n => ?_⟩
  rw [show u n = shift _ v from rfl, pd_shift]
  exact shift_after_slip ..

end Background.Good
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
