module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Expand
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Ingress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
Practical setup for the auxiliary E solver and its desk (pre-launch
configuration).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Merger.Splice
open scoped SmoothBranching.Assembly.Target
local notation "X" => V 4
open SmoothBranching.World SmoothBranching.Gate SmoothBranching.Gate.Auxiliary ExpansionAux

/-!
# Chamber E worker, pre-launch desk

Given an auxiliary solver at a chosen collar width, feed it the spliced
metric. Like `Merger.Expand` but with constant accuracy, no pinning
and no gate passage here. We build in some extra requirements on good
requests for echo comparison. Rowwise continuity is as before.
-/

@[expose] public section

section
open SmoothBranching.Extensions
structure Gentle (c : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  smooth : ContDiff ℝ ∞ c
  slow (x y : ℝ) : |c x - c y| ≤ |x-y| / 2

lemma Gentle.upper {c} (h : Gentle c) {x : ℝ} (hx : x ≤ 0) :
    dbl c x ≤ x := by
  have := h.slow (-x) 0
  rw [h.zero, sub_zero, sub_zero, abs_of_nonneg (neg_nonneg.mpr hx)] at this
  rw [dbl, stamp, neg_neg]
  linarith only [(le_abs_self _).trans this]

variable [BaseStation] [IZone]

open SmoothBranching.ECore in
class Desk [Target] [Plus] [BiGauge] [ECore] where
  w : ℝ
  pos : 0 < w
  small : w < clearance
  margin : ∀ x ∈ Metric.thickening w K, -hem/2 < radClock (sp x)
  covers : ∀ x, rim ≤ rad (sp x) → Γ.gap x < w/2 →
    x ∈ Metric.thickening (w/2) K
  solver : Solver
  valid : SolverOK (high Target.r) (Plus.j + 50) (site ∅) w solver

variable [ShelfBg]

def feed (r : ERequest) : Row where
  σ x := dbl r.c (x 0)
  g := proto r
  δ := 0
  Λ := r.lambda
  μ x := r.lambda * taper hem (x 0)

lemma active [BaseOK] (r : ERequest) {x : X} (hx : x 0 < topMargin) :
    (feed r).μ x = r.lambda := by
  change x 0 < hem/8 at hx
  change r.lambda * taper hem (x 0) = _
  rw [taper_one hem_pos (by linarith only [hx, hem_pos]), mul_one]

variable [Target] [BiGauge] [ECore] [Plus] [Desk]

open Desk

structure Approved (r : ERequest) : Prop where
  fresh : Fresh r
  gentle : Gentle r.c
  bound : ∃ C, ∀ᶠ x in inLane.tail, ‖r.i x‖ ≤ C
  good : solver.good (feed r)

variable [BaseOK]

@[instance_reducible] def worker : EWorker where
  solve r := solver.solve (feed r)
  good := Approved
  o := topMargin
  o_pos := div_pos hem_pos (by norm_num)
  gate := ECore.Γ
  width := w/2

attribute [local instance] worker

theorem workerOK : EWorkerOK where
  continuous {s r} hr hs h := by
    change Approved r at hr
    change ∀ j, Approved (s j) at hs
    let k := reserve Target.r
    have u (p : X) : TendsCAt k atTop (fun j => (feed (s j)).σ) (feed r).σ p := by
      have t := (contDiff_apply ℝ ℝ (0:Fin 4)).neg (n := k)
      exact tendsCAt_fixed.mul (t.contDiffAt.tendsCAt.neg.add
        (t.contDiffAt.tendsCAt.andThen (h.c _)))
    have out := valid.tends (p := fun j => feed (s j)) (q := feed r)
      (fun j => (hs j).good) hr.good
    refine fun p => (out ?_ ?_ ?_ p trivial).of_le (Nat.cast_le.mpr (order_high _))
    · exact fun p _ => (proto_tends hr.fresh (fun j => (hs j).fresh) h p).of_le
        (Nat.cast_le.mpr (high_le _))
    · have hk : (1 : ℕ∞ω) + 1 ≤ k := by
        exact_mod_cast (show 1+1 ≤ k by unfold k reserve; omega)
      exact fun p _ => ((u p).fderiv_right hk).clm gradRead
    · intro p _
      have t := ((cd_taper hem).of_le (finite k)).comp (contDiff_apply ℝ ℝ (0:Fin 4))
      exact (((tendsCAt_const h.lambda).mul t.contDiffAt.tendsCAt).mul
        ((u p).post (g := Real.exp) (by fun_prop))).of_le (by simp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.worker
  BlackHoleFormation.Core.Cadence.workerOK

end

/-! Extra guarantees needed from any E worker. -/

class NearE [Run] [BaseStation] [EField] : Prop where
  ok : Close (high Run.r) univ EField.e e

structure InSync (T : ℝ) (r s : ERequest) : Prop where
  field : Decay inLane.tail inLane.clock (fun x => r.i x - s.i (tx T 0 + x))
  drift : Decay atTop id (fun t => deriv r.c t - deriv s.c (T+t))

open SmoothBranching.Merger.EWorker in
class Duet [BaseStation] [EWorker] : Prop where
  sync {T : ℝ} {r s} : good r → good s → r.n = s.n → (∃ k : ℤ, T = k*P) →
    InSync T r s → Decay outLane.tail outLane.clock (fun x => solve r x - solve s (tx (-T) 0 + x))

end

/-!
Desk setup. Take the collar width small: the station already solves
through that collar, so the hypotheses for a solver are static.
-/

section

open SmoothBranching.ECore

variable [Target] [BaseStation] [BiGauge] [ECore] [Level]

private lemma reg : Γ.Reg 2 univ := by
  rw [Level.edge]
  exact Level.strict.toValid.ext_reg

variable [BaseOK] [Geometry.EdgeFacts]

private lemma gap_period : Function.Periodic Γ.gap (tx P 0) := by
  have h : Function.Periodic Γ.r (P, 0) := by
    rw [Level.edge]
    exact (Geometry.EdgeFacts.periodic Level.strict.toEdge BaseOK.P_pos
      (funext BaseOK.period_e)).ext_period
  intro x
  simp only [RadGraph.gap, RadGraph.base, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
  rw [← add_zero (angle _), ← Prod.mk_add_mk, h _, add_zero]

variable [Plus] [BulkReady]

omit [Level] [Geometry.EdgeFacts] in
private lemma collar {s : Set X} (hs : K ⊆ interior s)
    (hp : Function.Periodic (fun x => x ∈ s) (tx P 0)) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), Metric.thickening w K ⊆ s := by
  obtain ⟨d, hd, h⟩ := ((compact_frame 0).inter_right BulkReady.ramps.closed)
    |>.exists_thickening_subset_open isOpen_interior (inter_subset_right.trans hs)
  filter_upwards [Ioo_mem_nhdsGT hd] with w hw x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨k, z, hz, rfl⟩ := center 0 y
  have hzk : z ∈ K :=
    (period_z BulkReady.ramps.periodic k z).mp (add_comm (shift k) z ▸ hy)
  obtain ⟨_, hr, b⟩ := BulkReady.ramps.fit
  have hx' := interior_subset (h (Metric.mem_thickening_iff.mpr
    ⟨z, ⟨⟨hz, (b z hzk).trans hr.le⟩, hzk⟩, show dist (x-shift k) z < d by
      rw [dist_eq_norm, sub_sub, ← dist_eq_norm]
      exact hxy.trans hw.2⟩))
  have := (period_z hp k _).mpr hx'
  change x-shift k + shift k ∈ s at this
  rwa [sub_add_cancel] at this

variable [EBase] [Ein.Reduction]

private lemma quiet : ∀ᶠ w in 𝓝[>] (0:ℝ), Quiet (site ∅) w := by
  obtain ⟨d, hd, h⟩ := Level.quiet
  let s := {x : X | rim - d < rad (sp x) ∧ Γ.gap x < 3*clearance}
  have hs : K ⊆ interior s := by
    intro x hx
    have hx0 : sp x ≠ 0 := by
      intro e
      have := hx.1
      rw [e] at this
      norm_num [rim] at this
    exact mem_interior_iff_mem_nhds.mpr
      (((continuous_rad.comp continuous_sp).continuousAt.eventually
        (lt_mem_nhds ((sub_lt_self rim hd).trans_le hx.1))).and
      ((reg.cd_gap trivial hx0).continuousAt.eventually
        (gt_mem_nhds (hx.2.trans_lt (mul_pos (by norm_num) EBase.clearance_pos)))))
  have hp : Function.Periodic (fun x => x ∈ s) (tx P 0) := by
    intro x
    simp only [s, mem_ofPred, sp_add, sp_tx, add_zero, gap_period x]
  have sl (x) : Sliced (ge x) := (EBase.sliced x).smul (Real.exp_pos _)
  have cd : ContDiff ℝ 2 ge :=
    ((contDiff_const.mul (((contDiff_apply ..).neg.neg).add contDiff_const)).exp).smul
      (EBase.cd.of_le (by exact_mod_cast (show 2 ≤ reserve Target.r by unfold reserve; omega)))
  filter_upwards [collar hs hp] with w hw x hx
  have hg := (Metric.isOpen_thickening.eventually_mem hx).mono fun y hy =>
    h y (hw hy).1 (hw hy).2
  have m : Coord.IsMetricAt 2 ge x :=
    ⟨cd.contDiffAt, .of_forall fun y => (sl y).isSymm, (sl x).det_ne⟩
  have eq : (fun y => Real.exp (stationScale y) • (site ∅).g y) = ge := by
    funext y
    simp [site, ge, expanding, stamp, stationScale]
  rw [eq, ← Ein.FΛ_zero]
  apply (Ein.ricci_iff _ (EBase.smooth.contDiffAt.of_le (by decide)) m
    (hg.mono fun _ => And.left)).mp
  rw [zero_smul]; exact hg.self_of_nhds.2

variable [IZone] [SolverAPI]

private theorem desk_exists : Nonempty Desk := by
  have base : BaseReady (high Target.r) (Plus.j + 50) (site ∅) := {
    order := by unfold high order; omega
    le := ((Nat.le_add_right ..).trans (spare _)).trans (BulkReady.lower.trans (Nat.le_add_right ..))
    period_pos := BaseOK.P_pos
    per := ⟨BaseOK.period_e, EBase.per⟩
    settings_per := ⟨EBase.time_s, EBase.per_s⟩
    cd := EBase.cd.of_le (Nat.cast_le.mpr (spare _))
    settings_sm := EBase.smooth
    sliced := EBase.sliced
    ramps := BulkReady.ramps
    core j hj := BulkReady.core j (hj.trans (by omega))
  }
  let s := {x : X | -hem/2 < radClock (sp x)}
  have hs : K ⊆ interior s := by
    intro x hx
    have hz : 0 ≤ radClock (sp x) :=
      (le_radClock_iff (by norm_num)).mpr (by rw [radiusAt_zero]; exact hx.1)
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_radClock.comp continuous_sp).continuousAt.eventually
        (lt_mem_nhds ((show -hem/2 < 0 by linarith only [hem_pos]).trans_le hz)))
  have hp : Function.Periodic (fun x => x ∈ s) (tx P 0) := by
    intro x
    simp only [s, mem_ofPred, sp_add, sp_tx, add_zero]
  obtain ⟨w, hw, hm, hq, ha⟩ := (((collar hs hp).and (quiet.and (SolverAPI.solver base))) |>
    (show ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioo 0 clearance from
      Ioo_mem_nhdsGT EBase.clearance_pos).and).exists
  obtain ⟨solver, valid⟩ := ha hq
  refine ⟨⟨w, hw.1, hw.2, fun _ hx => hm hx, ?_, solver, valid⟩⟩
  have lower : ∀ t z, rad z = 1 → rim ≤ Γ.r (t, z) := fun t z hz =>
    ((show rim ≤ 0.14 by norm_num [rim]).trans (Level.bounds t z hz).1.le)
  exact fun x hx => reg.mem_thickening (by norm_num [rim]) lower
    (half_pos hw.1) ((sub_nonpos.mpr hx).trans_lt (half_pos hw.1))

@[instance_reducible] public def makeDesk : Desk := Classical.choice desk_exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.makeDesk

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
