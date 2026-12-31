module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
Launch guarantees for the solver, matching, and extraction of
vacuum and reduced equations as input for passage.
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
open Desk
open scoped SmoothBranching.Assembly.Worker
attribute [local instance] worker

/-!
# Launching auxiliary solutions

All inputs to the solver now being controlled, the solver produces
auxiliary solutions and guarantees uniform closeness for them.
-/

section

section
variable [Target] [BaseStation] [BaseOK] [IZone] [ShelfBg] [BiGauge] [ECore] [Plus] [Desk]

public theorem width : EWidth where
  pos := half_pos Desk.pos
  small := (half_lt_self Desk.pos).trans Desk.small
end

variable [Run] [IField] [BaseStation] [IZone] [ShelfBg] [BiGauge] [ECore] [Plus] [Desk]

public class Performed : Prop where
  close : Close (high Run.r + 6) univ (fun n => (row n).g) e
  success : ∀ ε > 0, ∀ᶠ n in atTop,
    ExpansionSuccess (high Run.r) (site ∅) w lip ε solver (row n)

variable [BaseOK]

public theorem perform [UniformBase] [Trajectory] [Stock] [Level] [IShallow] [IRule] [EBase] :
    Performed := by
  have h := near_proto.of_le (spare _)
  refine ⟨h, ?_⟩
  intro ε he
  have hc : BufferClock (site ∅) lip :=
    ⟨⟨radiusAt_pos _, (radiusAt_strictMono (show (1:ℝ) < 2 by norm_num)).trans
      (radius_two.trans (by norm_num))⟩, lip_rad⟩
  obtain ⟨η, hη, go⟩ := valid.success hc he
  filter_upwards [h _ hη, regular, near_scale _ hη, near_lam.of_le (spare _) _ hη]
    with n hn hd hs hm
  exact go {
    smooth := proto_smooth _
    smooth_scale := hd.1
    smooth_lam := hd.2
    space := proto_per _
    space_dσ := (spatial n).2.1
    space_lam := (spatial n).2.2
    symm := proto_symm _
    close := fun x => (hn x trivial).2
    close_dσ := fun x => (hs x trivial).2
    close_lam := fun x => by simpa only [sub_zero] using! (hm x trivial).2
  }

public theorem high_expansion [BulkReady] [Trajectory] [Stock] [IShallow] [IRule] :
    HighExpansion where
  high := le_trans (by unfold reserve; omega) BulkReady.lower
  cd := high_cd

public lemma solved_cd (n) : ContDiff ℝ (high Run.r) (EField.e n) :=
  valid.cd (p := row n) ((proto_smooth _).of_le (finite _))

public lemma solved_per (n) : PerOn univ (EField.e n) :=
  valid.space (p := row n) (proto_per _)

variable [Performed] [UniformBase]

public theorem ready [Trajectory] [IShallow] [IRule] : EReady := by
  obtain ⟨B, h⟩ := Trajectory.near_i.bounded (UniformBase.bounded_i.restrict fun _ hx => hx.2)
  constructor
  filter_upwards [h, fresh_requests, gentle, Performed.success _ zero_lt_one]
    with n hn hf hg hs
  refine ⟨hf, hg, ⟨B, ?_⟩, hs.good⟩
  rw [Lane.tail, eventually_inf_principal]
  exact (tendsto_comap.eventually (eventually_gt_atTop (-IField.margin))).mono fun x ht hx =>
    (norm_le_jnorm ..).trans (hn x ⟨ht, hx⟩).2

public theorem nearE : NearE := by
  constructor
  intro ε he
  filter_upwards [Performed.close.of_le (Nat.le_add_right ..) _ (half_pos he),
    Performed.success _ (half_pos he)] with n hn hs x _
  obtain ⟨b, hb⟩ := hn x trivial
  have a := (solved_cd n).contDiffAt (x := x)
  have c := (UniformBase.bounded_e.of_le (high_le _)).cd x trivial
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (row n).g]
  exact (jnorm_add (a.sub b) (b.sub c)).trans
    ((add_le_add (hs.close x) hb).trans_eq (add_halves _))

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.width BlackHoleFormation.Core.Cadence.perform
  BlackHoleFormation.Core.Cadence.ready BlackHoleFormation.Core.Cadence.nearE
  BlackHoleFormation.Core.Cadence.high_expansion

end

/-!
# Matching and reduced equations

To use buffer invariance of the auxiliary solver, we check exactness of
the prototype in a radial corridor. Thus we retain overlap with the I
field. At the rim the E solution is vacuum via the prototype; farther
out only the reduced equation is furnished here.
-/

section

variable [BaseStation] [IZone]

private def corridor := {x : X | x 0 < topMargin ∧ clock x ∈ Ioo (-hem/2) (1+1/4)}

private lemma open_corridor : IsOpen corridor :=
  (isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_Ioo.preimage cd_clock.continuous)

variable [BaseOK]

private lemma narrow {x : X} (hx : x ∈ corridor) : x 0 ≤ hem/4 :=
  le_trans hx.1.le (by unfold topMargin; linarith only [hem_pos])

private lemma allowed {x : X} (hx : x ∈ corridor) : clock x ∈ Icc (-hem) 2 :=
  ⟨(show -hem ≤ -hem/2 by linarith only [hem_pos]).trans hx.2.1.le,
   hx.2.2.le.trans (by norm_num)⟩

variable [IField]

private lemma side [IRule] {x : X} (hx : x ∈ corridor) :
    switch x ∈ tunnel ∧ 0.124 < rad (sp (switch x)) := by
  obtain ⟨t, l, r⟩ := buffer_ok ((narrow hx).trans (by linarith only [hem_pos])) (allowed hx)
  exact ⟨⟨by rwa [IRule.eq], by simpa only [zone, mem_ofPred, sp_switch]⟩, by rwa [sp_switch]⟩

variable [Run] [ShelfBg] [BiGauge] [ECore] [Plus] [Desk]

private def cloth (n) := (row n).physical (row n).g

private structure Clean (n : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ (cloth n)
  exact (x) : x ∈ corridor →
    Ein.FΛ (Run.lambda n) BiGauge.e (cloth n) x = 0 ∧
    Ein.C BiGauge.e (cloth n) x = 0 ∧
    Coord.ricci (cloth n) x = Run.lambda n • cloth n x
  eq (x) : x ∈ corridor → cloth n x = Coord.pullback switch (IField.phys n) x

variable [Performed]

private lemma clean [Trajectory] [IShallow] [IRule] [IFacts] [IGauge]
    [UniformBase] [EBase] [Compatible] [Ein.Reduction] [CurvatureAPI] :
    ∀ᶠ n in atTop, Clean n := by
  obtain ⟨ε, he, st⟩ := UniformBase.slice_e
  filter_upwards [Performed.close ε he, regular, proto_match, IFacts.smooth, IFacts.vac,
    IGauge.gauge] with n hn hr hm hs hv hg
  have cd : ContDiff ℝ ∞ (cloth n) := hr.1.exp.smul (proto_smooth _)
  have sl (x) : Sliced (cloth n x) :=
    (st x trivial ((row n).g x) (proto_symm ..)
      ((norm_le_jnorm _ ((row n).g - e) x).trans (hn x trivial).2)).smul (Real.exp_pos _)
  have eq (x) (hx : x ∈ corridor) : cloth n x = Coord.pullback switch (IField.phys n) x :=
    hm _ (narrow hx) (Ioo_subset_Icc_self hx.2)
  have sq {x} (hx : x ∈ corridor) : ∀ᶠ y in 𝓝 (switch x), Sliced (IField.phys n y) := by
    have ho : IsOpen tunnel := (isOpen_lt continuous_const (continuous_apply 0)).inter open_zone
    exact (ho.eventually_mem (side hx).1).mono fun y hy => (hs y hy.1 hy.2).2
  have q {x} (hx : x ∈ corridor) :
      Ein.FΛ (Run.lambda n) BiGauge.e (cloth n) x = 0 ∧ Ein.C BiGauge.e (cloth n) x = 0 := by
    obtain ⟨t, r⟩ := (side hx).1
    obtain ⟨c, s⟩ := hs _ t r
    have m : Coord.IsMetricAt 2 (IField.phys n) (switch x) :=
      ⟨c.of_le (by decide), (sq hx).mono fun _ h => h.isSymm, s.det_ne⟩
    refine buffer m (hv _ t r) (cd.contDiffAt.of_le (by decide))
      (EBase.smooth.contDiffAt.of_le (by decide))
      ((open_corridor.eventually_mem hx).mono eq) ?_
    filter_upwards [open_corridor.eventually_mem hx] with y hy
    obtain ⟨⟨a, b⟩, c⟩ := side hy
    exact ⟨⟨(show -0.5 ≤ -hem by linarith only [hem_le]).trans (allowed hy).1,
      (allowed hy).2⟩, sl y, sq hy, hg _ a b c⟩
  refine ⟨cd, fun x hx => ⟨(q hx).1, (q hx).2, ?_⟩, eq⟩
  have m : Coord.IsMetricAt 2 (cloth n) x :=
    ⟨cd.contDiffAt.of_le (by decide), .of_forall fun y => (sl y).isSymm, (sl x).det_ne⟩
  exact (Ein.ricci_iff _ (EBase.smooth.contDiffAt.of_le (by decide)) m
    ((open_corridor.eventually_mem hx).mono fun _ h => (q h).2)).mpr (q hx).1

public class Joined : Prop where
  matched : ∀ᶠ n in atTop, ∀ x : X, x 0 < topMargin →
    radClock (sp x) ∈ Icc (-topMargin) 1 →
    EField.phys n x = Coord.pullback switch (IField.phys n) x
  sealed : ∀ᶠ n in atTop, ∀ x : X, x 0 < topMargin → rad (sp x) = rim → Sealed n x

omit [Performed] in
private lemma stays {n} {ε} (h : Clean n)
    (s : ExpansionSuccess (high Run.r) (site ∅) w lip ε solver (row n))
    (x : X) (ht : x 0 < topMargin) (hr : rad (sp x) ≤ lip) :
    EField.phys n x = cloth n x := by
  have ex : ∀ y ∈ Metric.thickening w ECore.K, y 0 < topMargin → rad (sp y) ≤ lip →
      (row n).residual (site ∅) (row n).g y = 0 := by
    intro y hy t r
    have mem : y ∈ corridor := ⟨t, margin y hy, ((radClock_le_iff (by norm_num)).mpr r).trans_lt
      (by norm_num)⟩
    have μ : (row n).μ y = Run.lambda n := active (request n) t
    rw [Row.residual, μ]
    exact (h.exact y mem).1
  change Real.exp ((row n).σ x) • solver.solve (row n) x = _
  rw [s.buffer ex x ht hr]
  rfl

public theorem join [Trajectory] [IShallow] [IRule] [IFacts] [IGauge]
    [UniformBase] [EBase] [Compatible] [Ein.Reduction] [CurvatureAPI] :
    Joined := by
  have start := clean.and (Performed.success _ zero_lt_one)
  constructor
  · filter_upwards [start] with n hn x ht hx
    have mem : x ∈ corridor := ⟨ht,
      (show -hem/2 < -topMargin by unfold topMargin; linarith only [hem_pos]).trans_le hx.1,
      hx.2.trans_lt (by norm_num)⟩
    exact (stays hn.1 hn.2 x ht ((radClock_le_iff (by norm_num)).mp hx.2)).trans
      (hn.1.eq x mem)
  · filter_upwards [start] with n hn x ht hx
    have c : clock x = 0 := (radClock_eq_iff (by norm_num)).mpr (by rw [hx, radiusAt_zero])
    have mem : x ∈ corridor := ⟨ht, by rw [c]; linarith only [hem_pos], by rw [c]; norm_num⟩
    have low : rad (sp x) < lip := by
      rw [hx, ← radiusAt_zero]
      exact radiusAt_strictMono zero_lt_one
    have eq : EField.phys n =ᶠ[𝓝 x] cloth n :=
      ((open_corridor.eventually_mem mem).and
        ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds low))).mono
        fun y hy => stays hn.1 hn.2 y hy.1.1 hy.2
    filter_upwards [open_corridor.eventually_mem mem, eq.eventually_nhds] with y hy e
    have e : EField.phys n =ᶠ[𝓝 y] cloth n := e
    rw [Ein.C_congr .rfl e, Coord.ricci_congr e, e.self_of_nhds]
    exact ⟨hn.1.smooth.contDiffAt.congr_of_eventuallyEq e, (hn.1.exact y hy).2⟩

variable [Trajectory] [Joined]

public theorem auxiliary : Auxiliary where
  lam := Trajectory.small
  sealed := Joined.sealed
  per := .of_forall fun n => ((spatial n).1.comp Real.exp).smul (solved_per n)
  wave := by
    filter_upwards [Performed.success _ zero_lt_one] with n s x ht hx hg
    filter_upwards [Metric.isOpen_thickening.eventually_mem (covers x hx hg),
      ((continuous_apply 0).tendsto x).eventually (gt_mem_nhds ht)] with y hy t
    have μ : (row n).μ y = Run.lambda n := active (request n) t
    rw [← μ]
    exact s.solves y hy

public theorem e_shallow [NearE] [UniformBase] [IRule] : EShallow where
  over := by
    change 2*(hem/8) < _
    rw [IRule.eq]
    linarith only [hem_le_zone, hem_pos]
  short := by
    change hem/8 < _
    linarith only [hem_short, hem_pos]
  matched := Joined.matched
  reg := by
    filter_upwards [regular, Performed.success _ zero_lt_one] with n hn s
    exact ⟨(hn.1.exp.of_le (finite _)).smul ((solved_cd n).of_le
      (Nat.cast_le.mpr (order_high _))), fun x => (s.sliced x).smul (Real.exp_pos _)⟩
  tends p := by
    have c := (UniformBase.bounded_e.of_le (high_le _)).cd p trivial
    exact (NearE.ok.slide tendsto_shallower_fst (fun _ => period_z BaseOK.period_e _) c
      (.of_forall fun _ => trivial)).of_le (Nat.cast_le.mpr (order_high _))

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.join BlackHoleFormation.Core.Cadence.auxiliary
  BlackHoleFormation.Core.Cadence.e_shallow

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
