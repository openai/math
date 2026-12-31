module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Decay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus

-- internal

/-!
# Augmented problem: outflow and damping on the full tube

Parts of the Host proof for a good station (see StationAPI). We work with
the play rather than the whole station here: geometry of the tube stage,
radial barrier from the switching time, damping for aligned transport
from that of the reduced equation, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false

open StableAttractors.Extensions

open Set _root_.Filter Topology Cyl Aug

/-! ### Tube geometry -/

-- begin internal

private theorem cones : ∃ δ > 0, HCones (tube 1) δ := by
  obtain ⟨δ, hδ, h⟩ := (ball_lip one_pos).commonCones (ball_compact 1).isBounded
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨v, hv, hin⟩ := h x
  refine ⟨v, hv, ?_⟩
  intro a y hy dy w dw t ht
  have cut {z : X 4} {b : ℝ} {p : X 3} (d : dist z (X.cons b p) ≤ δ) :
      dist (X.tail z) p ≤ δ := by
    rw [dist_eq_norm] at d ⊢
    simpa only [X.tail_sub, X.tail_cons] using (X.norm_tail_le _).trans d
  rw [(tube_closed 1).closure_eq] at hy
  have : X.tail y ∈ ball 1 := hy
  have out := hin _ rfl _ (subset_closure this) (cut dy) _ (cut dw) _ ht
  rw [ball_interior] at out
  rw [tube_interior]
  exact out

-- end internal

public theorem tube_stage {s : Stage} (hD : s.D = tube 1) (hL : 0 < s.L) :
    s.Valid := /-impl-/ by
  refine ⟨hL, hD.symm ▸ tube_closed 1, subset_of_eq hD, ?_, ?_, hD.symm ▸ cones⟩
  · intro t
    rw [Stage.slice, hD, mem_preimage, tube_mem, rad_cons, len_focus]; norm_num
  · intro t
    rw [Stage.slice, Stage.slice, hD]
    rfl

-- begin internal
-- Uniform radial barrier for metrics near the periodic one.

private theorem radial {L : ℝ} (hL : 0 < L) {g : GField} (hp : Cyl.Periodic g L)
    (hr : ∀ x, rad x = 1 → ContinuousAt g x ∧ Temporal (g x) ∧
      IsTime (g x) dtCov (fun i => pd i rad x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, rad x = 1 → ∀ m, ‖m - g x‖ < δ → Barrier (tube 1) m x := by
  let s : X 4 → Mat 4 × X 4 × X 4 := fun x => (g x, dtCov, fun i => pd i rad x)
  let K := s '' (rad ⁻¹' {1})
  have hK : IsCompact K := by
    have per : Function.Periodic rad (X.cons L 0) := fun x => rad_echo .inner L x
    have shell : PeriodCompact L (rad ⁻¹' {1}) :=
      (PeriodCompact.tube hL 1).subset (fun _ hx => le_of_eq hx)
        (isClosed_singleton.preimage continuous_rad) (per.comp (· = 1))
    apply shell.image
    · exact fun x => Prod.ext (hp _) (Prod.ext rfl (funext fun i => per.pd i x))
    · intro x hx
      change rad x = 1 at hx
      apply ContinuousAt.continuousWithinAt
      exact (hr x hx).1.prodMk (continuousAt_const.prodMk (continuousAt_pi.mpr fun i =>
        ((rad_cAt (by rw [hx]; exact one_pos)).pd i (le_refl ((0 : ℕ∞)+1))).continuousAt))
  let U := {b : Mat 4 × X 4 × X 4 | ∀ v, Timelike b.1 b.2.1 v → 0 < b.2.2 ⬝ᵥ v}
  have hin : K ⊆ interior U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hC, h⟩ := (hr x hx).2.1.norm_le_time (hr x hx).2.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [h] with b hb
    intro v hv
    exact pos_of_mul_pos_right ((norm_pos_iff.mpr hv.ne).trans_le (hb v hv.future)) hC.le
  obtain ⟨δ, hδ, thick⟩ := hK.exists_thickening_subset_open isOpen_interior hin
  refine ⟨δ, hδ, fun x hx m hm => ?_⟩
  have h : (m, (s x).2) ∈ U := interior_subset (thick
    (Metric.mem_thickening_iff.mpr ⟨s x, ⟨x, hx, rfl⟩, by
      rw [Prod.dist_eq]
      exact max_lt (by rw [dist_eq_norm]; exact hm) (by simpa)⟩))
  refine ⟨rad, (rad_cAt (hx.symm ▸ one_pos)).diff le_rfl, ?_, ?_⟩
  · exact eventually_nhdsWithin_of_forall fun _ hy => hx.symm ▸ (tube_mem.mp hy)
  · intro v hv
    rw [fderiv_eq_sum]
    have hh := h v hv
    rw [dotProduct_comm] at hh
    exact hh

-- end internal

variable {c : Source.Config} {p : Play c} {k : ℕ∞}

/-! ### Radial barrier -/

/-- Whole-tube outflow; no restriction on rate changes. -/
public theorem tube_out (hD : p.D = tube 1) (hL : 0 < p.L) (hc : p.Charts k)
    (hp : Cyl.Periodic p.tensor p.L)
    (hr : ∀ x, rad x = 1 → ContinuousAt p.tensor x ∧ Temporal (p.tensor x) ∧
      SwitchTime p.tensor .inner x)
    (move : Bool) : p.Out move := /-impl-/ by
  obtain ⟨δ, hδ, hb⟩ := radial hL hp fun x hx => by
    obtain ⟨cont, t, s⟩ := hr x hx
    exact ⟨cont, t, s.time_r (hx.symm ▸ one_pos) t⟩
  refine ⟨δ, hδ, ?_⟩
  intro t q _ _ _ _ _ close x hx ht
  subst t
  rw [hD] at hx ⊢
  rw [tube_frontier] at hx
  change rad x = 1 at hx
  have hi : X.tail x ∈ p.slice (x 0) := by
    rw [Stage.slice, hD, mem_preimage, X.cons_tail]
    exact hx.le
  apply hb x hx
  have near : p.phi =ᶠ[𝓝 x] id := by
    filter_upwards [(continuous_rad.continuousAt (x := x)).eventually
      (lt_mem_nhds (by rw [hx]; norm_num : (0.33 : ℝ) < rad x))] with y hy
    exact hc.phi_fixed hy.le
  have h := close [] (Nat.zero_le _) _ hi
  rw [pds_nil, pds_nil, Function.comp_apply, Function.comp_apply, X.cons_tail, Play.aligned,
    Play.aligned, pullMetric_congr near rfl, pullMetric_id] at h
  exact h

/-! ### Transport -/
open Wave
open scoped Matrix.Norms.Elementwise

-- begin internal

private theorem decay {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : LinearEq ι} {j L ρ : ℝ}
    (h : UpperRate Q j ρ) (hρ : ρ ≤ 0) (hL : 0 < L) :
    Decay (tube 1) L Q j := by
  obtain ⟨r, hr, C, _, b⟩ := h
  have lim : Tendsto (fun n : ℕ => r * (n * L)) atTop atBot :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hL).const_mul_atTop_of_neg (hr.trans_le hρ)
  have small : Tendsto (fun n : ℕ => C * Real.exp (r * (n * L))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp lim).const_mul C
  intro ε hε
  filter_upwards [small.eventually (ge_mem_nhds hε)] with n hn
  intro e z stays
  have hi := b e 0 (n * L) z (by positivity) stays
  rw [sub_zero] at hi
  exact hi.trans hn

-- end internal

public theorem jac_compact (hc : p.Charts 1) (hL : 0 < p.L) :
    IsCompact (jac p.phi '' tube 1) := /-impl-/
  (PeriodCompact.tube hL 1).image (ER.jac_echo hc.phi_shift_one) fun x _ =>
    (jac_reg (k := 0) (hc.phi_reg x)).continuousAt.continuousWithinAt

public theorem damped_of_red {κ : ℝ} (hD : p.D ⊆ tube 1) (hc : p.Charts 4)
    (h : p.frozen.Red p.g p.L κ c.r) : p.Damped := /-impl-/ by
  intro k hk _
  have hi := h.toOptic.e_like
  have hd : Decay (tube 1) p.L p.eqn k :=
    decay (h.reduced hi (by exact_mod_cast hk)) (by linarith only [h.pos]) h.period
  refine hd.align h.period.le hi.reg (fun x hx => ER.wp_good (h.good x hx).temporal)
    (fun _ hx => (hc.phi_tube (by norm_num)).mpr (hD hx))
    (fun x _ => hc.phi_reg x) (fun x _ => Eventually.of_forall fun _ => rfl)
    (jac_compact (hc.lower (by norm_num)) h.period) ?_ (fun _ hx => mem_image_of_mem _ (hD hx))
  rintro _ ⟨x, _, rfl⟩
  exact (hc.phi_det (by norm_num) x).ne'

/-! ### Play helpers -/

public theorem domain (hc : p.Charts k) (hD : p.D = tube 1) : p.domain = tube 1 := /-impl-/ by
  ext x
  rw [hc.mem_domain, hD, hc.psi_tube (by norm_num)]

public theorem frame_ode (h : p.Solves) (t : ℝ) :
    HasDerivAt p.frame (Source.frameVel p.tensor p.rates t (p.frame t)) t := /-impl-/
  (h.sol.slots t trivial).fst

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock
