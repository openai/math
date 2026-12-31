module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Good
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.CordEcho
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Elastic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.AmbientBunch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Lane
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecayInterp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Actual and echo horizons atop strict base station
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-!
Application at the anchor level.
-/

section

open SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.ECore

private lemma causal {g : Met} {p v : V 4} (c : ℝ → ℝ) :
    (Cone.ofSlice (expanding c g p)).causal v ↔ (Cone.ofSlice (g p)).causal v := by
  rw [expanding, Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_causal _ (Real.exp_pos _)]

@[expose] public section

lemma Sturdy.physical [SpeedAPI] [Sheet.BridgeAPI]
    {g : Met} {k : ℕ} (f : Sturdy k g) (c : ℝ → ℝ) :
    (bow g).Null (expanding c g) univ :=
  ⟨fun _ t z _ h => f.null.outflow t z ((causal c).mp h),
   fun t x => (causal c).mpr (f.null.causal t x)⟩

lemma Filled.phys_brief {g : Met} {k : ℕ} (f : Filled k g) (c : ℝ → ℝ) :
    (bow g).BriefPast (expanding c g) univ := by
  intro t ht ε pos
  obtain ⟨D, ok⟩ := f.brief t ht ε pos
  exact ⟨D, fun p q h => ok p q (h.change fun _ _ _ => (causal c).mp)⟩

variable [Target]

/-- Order for persistence (before parametrizing). -/
def height := Target.r + 10500

lemma room : height + 3 ≤ order Target.r := by
  unfold height order; omega

lemma oncoming {P : ℝ} {base : Met} {g : ℕ → Met}
    (nice : ∀ᶠ n in atTop, ContDiff ℝ (order Target.r) (g n) ∧ ∀ p, Sliced (g n p))
    (tends : ∀ p, TendsCAt (order Target.r) (plus atTop)
      (fun nk p => g nk.1 (tx (nk.2 * P) 0 + p)) base p) :
    Comes height P base atTop g where
  nice := nice.mono fun _ h => ⟨⟨h.1.of_le (by have := room; norm_cast; omega), h.2⟩,
    h.1.of_le (by exact_mod_cast room)⟩
  tends p _ := ((tends p).of_le (by exact_mod_cast room)).congr
    (.of_forall fun _ => congrArg _ (add_comm ..)) .rfl

variable [BaseStation] [BaseOK] [ECore] [BiGauge] [EBase] [Level] [EdgeFacts]

lemma plan : Model height P e := by
  have le : height + 3 ≤ reserve Target.r := by unfold height reserve; omega
  have he : (hull e).Edge e rim stop := Level.strict.toEdge
  have hp := he.periodic BaseOK.P_pos (funext BaseOK.period_e)
  have nice : Nice (height + 3) e :=
    ⟨⟨EBase.cd.of_le (by norm_cast; omega), EBase.sliced⟩,
      EBase.cd.of_le (by exact_mod_cast le)⟩
  exact ⟨by unfold height; omega,
    ⟨nice, he, ⟨_,hp⟩, Level.strict.strict.of_le (by omega)⟩,
    hp, Level.strict.high.of_le (by norm_cast; omega)⟩

end

end

/-!
Worker for actual horizons: profile and continuity.
-/

private lemma bow_varies [SpeedAPI] [Sheet.BridgeAPI]
    {k : ℕ} {g : Met} (h : Sturdy k g) {F : ℕ → Met}
    (m : ∀ p, TendsCAt 1 atTop F g p)
    (r : ∀ q, TendsCAt 2 atTop (fun n => (lip (F n)).r) (lip g).r q) :
    AnglesVary (fun n => bow (F n)) (bow g) := by
  let B (a : Met) := (hull a).B a
  have field (q) : TendsCAt 1 atTop (fun n => B (F n)) (B g) q := by
    refine HJ.Ambient.tends_B (by decide) (fun t y hy => ?_) q
    let j := (lip g).jet (t, y)
    have nz : y ≠ 0 := rad_pos_iff.mp (hy.symm ▸ zero_lt_one)
    have pos := h.reg.pos (mem_univ t) hy
    have v := (Elastic.readout_tends (j := j) nz (m _)).post
      (velocityAt_cd (by decide) (h.nice.sliced _) nz pos _)
    have a : TendsCAt 1 atTop (fun n => angular (F n)) (angular g) j :=
      (tendsCAt_fst.snd.prodMk (tendsCAt_snd.fst.prodMk v)).post (turn_cd nz pos _)
    exact (tendsCAt_id.prodMk (Elastic.pair_tends (k := 1) (r (t,y)))).andThen a
  intro t _ x hx
  have f := ((odeC_good (B g)).tendsCAt_flowMap
    (D' := fun n => {q | ContDiffAt ℝ 1 (B (F n)) q})
    (h.front.field.lives (mem_univ 0) (mem_univ t) hx)
    (.of_forall fun _ => odeC_good _) le_rfl (by decide)
    (fun _ _ => (field _).eventually_contDiffAt le_rfl (by decide)) (fun _ _ => field _)).1
  have v : ContDiffAt ℝ 0 (fun p => ((0:ℝ), p.2, p.1)) (t, x) := by fun_prop
  exact v.tendsCAt.andThen (f.of_le zero_le_one)

section

open SmoothBranching.Merger SmoothBranching.BaseStation

variable [Target] [BaseStation] [BaseOK] [ECore] [BiGauge] [EBase] [Level] [EdgeFacts]
  [Packing] [EWorker]

@[instance_reducible, expose]
public def worker : HWorker where
  h r := bow (EWorker.solve r)
  C := plan.params.C
  good r := Good height e plan.params (EWorker.solve r)

attribute [local instance] worker

public theorem worker_ok [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI]
    [IZone] [EWorkerOK] : HWorkerOK where
  continuous {s r} hr hs grd gsd vary := by
    have metrics := EWorkerOK.continuous hr hs vary
    have le : Target.r + 9990 < height := by unfold height; omega
    have radii := continuous_good le grd (.of_forall gsd) (fun p _ => metrics p)
    refine ⟨⟨?_⟩, ?_⟩
    · intro x u
      have ne : x ≠ 0 := rad_pos_iff.mp (u.symm ▸ zero_lt_one)
      exact (contDiffAt_const.prodMk (contDiffAt_angle ne)).tendsCAt.andThen
        (radii (0, angle x))
    · change Good .. at grd
      exact bow_varies grd.toSturdy
        (fun p => (metrics p).of_le (by unfold order; norm_cast; omega))
        (fun q => (radii q).of_le (by norm_cast; omega))

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.worker BlackHoleFormation.Core.Cord.worker_ok

end

/-!
The actual horizon service: verification for the sweep.
-/

section

open SmoothBranching.Merger SmoothBranching.BaseStation
open scoped SmoothBranching.Assembly.Target

variable [Run] [BaseStation] [IField] [IShallow]

public lemma actual [EField] [EShallow] :
    Comes height P e atTop EField.e := by
  refine oncoming ?_ EShallow.tends
  filter_upwards [EShallow.reg, IShallow.drift] with n reg drift
  have cd : ContDiff ℝ (order Run.r) (IField.c n) :=
    drift.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have factor : ContDiff ℝ (order Run.r)
      (fun p : V 4 => Real.exp (-(2 * stamp (IField.c n) (-p 0)))) := by
    unfold stamp
    fun_prop
  have high : ContDiff ℝ (order Run.r)
      (fun p => Real.exp (-(2 * stamp (IField.c n) (-p 0))) • EField.phys n p) :=
    factor.smul reg.1
  simp only [EField.phys, expanding, Real.exp_neg, inv_smul_smul₀ (Real.exp_pos _).ne'] at high
  exact ⟨high, fun p => (sliced_smul_iff (Real.exp_pos _)).mp (reg.2 p)⟩

omit [BaseStation] [IField] [IShallow] in
private lemma room_seam : Run.seamOrder + 1 ≤ height := by
  change Run.r + 10000 + 1 ≤ Run.r + 10500
  omega

open scoped SmoothBranching.Assembly.Worker
attribute [local instance] worker

variable [BaseOK] [ECore] [BiGauge] [EBase] [Level] [EdgeFacts]
  [Packing] [SpeedAPI] [Sheet.BridgeAPI]
  [EWorker] [EShallow]

public theorem sweeping [EWidth] : Sweeps := by
  obtain ⟨goods, tracks⟩ := plan.suitable actual
  constructor
  · filter_upwards [goods, tracks.close (half_pos EWidth.pos)] with n ok close
    have hp : 1 ≤ Run.seamOrder := by unfold Run.seamOrder; omega
    refine ⟨ok, (ok.basic hp room_seam).mono (subset_univ _),
      (ok.physical _).mono (subset_univ _),
      (ok.phys_brief _).mono (subset_univ _), ?_, ?_⟩
    · intro t x _ u
      rw [Level.edge, ← Real.dist_eq]
      exact close t x u
    · intro t _
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have h := (ok.lipschitz (le_trans (by omega) room_seam)).dist_le_mul (t,x) (t,y)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      exact h
  · intro x _
    have lift : Tendsto (fun n : ℕ => (n,(0 : ℤ))) atTop (plus atTop) :=
      tendsto_comap_iff.mpr tendsto_id
    have cmp := (tracks.tends (0,x) trivial).reindex lift
    rw [Level.edge]
    refine (cmp.of_le (by have := room_seam; norm_cast; omega)).congr
      (.of_forall fun _ => ?_) .rfl
    rw [Int.cast_zero, zero_mul, add_zero]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.sweeping

end

/-!
If a good metric is asymptotic exponentially to another good metric
that has periodic horizon, the convergence of the horizons on
recentered windows admits exponential weights.
-/

section

open Cadence

private abbrev Y := ℝ × V 3
private def watch : Y →L[ℝ] ℝ := -ContinuousLinearMap.fst ..

private def lane : Lane Y where
  domain := univ
  clock := watch
  step t := (-t,0)

private lemma valid : lane.Valid where
  open_domain := isOpen_univ
  ct := watch.continuous
  shift t x := by
    change -(-t + x.1) = t + -x.1
    rw [neg_add, neg_neg]
  mem _ _ _ := trivial
  add s t := Prod.ext (neg_add ..) (add_zero _).symm

variable [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI]
  {k : ℕ} {base g g' : Met} {b : Constants}
  (ok : Good k base b g) (ok' : Good k base b g')
  (decay : Decay (comap (fun p : V 4 => p 0) atBot) (fun p => p 0) (g - g'))

include ok ok' decay

private lemma attenuate :
    Decay (comap watch atTop) watch ((lip g).r - (lip g').r) := by
  obtain ⟨c, hc, C, hC, hit⟩ := decay
  obtain ⟨t, ht⟩ := eventually_atBot.mp (eventually_comap.mp hit)
  apply Decay.mk (C := 2*(C/b.d)) hc
  refine eventually_comap.mpr (eventually_atTop.mpr ⟨max (-t) 0, ?_⟩)
  rintro _ le q rfl
  obtain ⟨low, pos⟩ := max_le_iff.mp le
  have a := mul_pos (mul_pos zero_lt_two (div_pos hC b.pos))
    (Real.exp_pos (-c * |watch q|))
  rw [Pi.sub_apply, ← dist_eq_norm]
  refine (ok.respond_past ok' a ?_ q.2).le
  intro p hp
  have time : p 0 ≤ q.1 := hp.1
  rw [dist_eq_norm, mul_assoc, mul_div_cancel_left₀ _ (by norm_num),
    ← mul_assoc, mul_div_cancel₀ _ b.pos.ne']
  refine (ht _ (time.trans (neg_le_neg_iff.mp low)) p rfl).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  exact mul_le_mul_of_nonpos_left ((abs_of_nonneg pos).trans_le
    ((neg_le_neg time).trans (neg_le_abs _))) (neg_nonpos.mpr hc.le)

lemma weighted {j : ℕ} (le : j < k) {T : ℝ} (hT : 0 < T)
    (per : Function.Periodic (lip g').r (T,0)) :
    ∃ r > (0 : ℝ), ∀ c ≤ r, ∀ x,
      TendsCAt j atTop (fun n : ℕ => Real.exp (c*n) •
        ((fun q : ℝ × V 3 => (lip g).r (q.1 + -(n*T), q.2)) - (lip g').r)) 0 x := by
  have jets := (attenuate ok ok' decay).jnorm_top (k := j) ((b.C:ℝ) + b.C)
    (.of_forall fun x =>
      ⟨((ok.cd.sub ok'.cd).of_le (by exact_mod_cast le)).contDiffAt,
        (jnorm_mono le).trans ((jnorm_sub ok.cd.contDiffAt ok'.cd.contDiffAt).trans
          (add_le_add (ok.bound x) (ok'.bound x)))⟩)
  obtain ⟨r, pos, rt⟩ := Lane.weight valid hT (jets.mono inf_le_left)
    ((ok.cd.sub ok'.cd).of_le (by exact_mod_cast le.le))
  refine ⟨r, pos, fun c hc x =>
    (rt c hc x trivial).congr (.of_forall fun z => ?_) .rfl⟩
  have eq : lane.step (z.1*T) = -(z.1 • (T, (0 : V 3))) := by
    simp [lane, nsmul_eq_mul]
  rw [Pi.smul_apply, Pi.sub_apply, add_comm _ z.2, Pi.smul_apply, Pi.sub_apply,
    eq, (per.nsmul _).neg, ← eq]
  have move : z.2 + lane.step (z.1*T) = (z.2.1 + -(z.1*T), z.2.2) :=
    Prod.ext rfl (add_zero _)
  rw [move]

end

/-!
Echo horizons and deep tracking via the good-set response.
-/

section

open SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.Closed

@[instance_reducible, expose]
public def echo [Reprise] : Echo where
  h n := bow (Reprise.e n)

attribute [local instance] echo

private lemma room_echo [Target] : 4 < height := by unfold height; omega

section

variable [Target] [BaseStation] [Stride] [Refrain] [Reprise] [RepriseOK]

private lemma repeated : Comes height P e atTop Reprise.e :=
  oncoming (RepriseOK.valid.mono fun _ h => ⟨h.cd_e, h.sliced_e⟩) RepriseOK.tends_e

public theorem echo_ok [BaseOK] [ECore] [BiGauge] [EBase] [Level] [EdgeFacts]
    [Packing] [SpeedAPI] [Sheet.BridgeAPI] : EchoOK := by
  obtain ⟨goods, tracks⟩ := plan.suitable repeated
  constructor
  · filter_upwards [goods, RepriseOK.valid] with n ok rep
    have per := ok.edge.periodic (Refrain.T_pos n) (funext rep.period_e)
    have basic := ok.basic (by decide) room_echo
    rw [Nat.cast_ofNat] at basic
    exact ⟨basic, ok.physical _, per.ext_period⟩
  · intro t x _
    rw [Level.edge]
    exact (tracks.tends _ trivial).of_le (by exact_mod_cast room_echo.le)

end

open scoped SmoothBranching.Assembly.Target SmoothBranching.Assembly.Worker
attribute [local instance] worker

variable [Run] [BaseStation] [BaseOK] [ECore] [BiGauge] [EBase] [Level] [EdgeFacts]
  [Packing] [SpeedAPI] [Sheet.BridgeAPI] [Lor.PathTheory]
  [IField] [EWorker] [IShallow] [EShallow]
  [Stride] [Refrain] [Reprise] [RepriseOK] [EchoOK] [TracksReprise]
  [Passage] [SweepMatch]

public theorem links : TracksEcho := by
  have eqn (n) : Passage.h n = bow (EField.e n) := SweepMatch.eq n
  obtain ⟨goods, tracks⟩ := plan.suitable actual
  constructor
  · filter_upwards [goods] with n ok
    rw [eqn]
    exact ⟨by simpa only [Nat.cast_ofNat] using ok.basic (by decide) room_echo, ok.physical _⟩
  · intro t x _
    simp only [eqn, Level.edge]
    exact (tracks.tends _ trivial).of_le (by exact_mod_cast room_echo.le)
  · filter_upwards [goods, (plan.suitable repeated).1, EchoOK.valid, TracksReprise.often]
      with n ok rep valid hit
    obtain ⟨_, sync⟩ := hit
    have decay := sync.e_error.of_le (g := EField.e n - Reprise.e n) (.of_forall fun p => by
      rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
      exact norm_le_jnorm (order Run.r) (EField.e n - Reprise.e n) p)
    obtain ⟨r, pos, w⟩ := weighted ok rep decay room_echo (Refrain.T_pos n) valid.period
    rw [Nat.cast_ofNat] at w
    constructor
    · intro t x _
      rw [eqn]
      have cd := (rep.cd.of_le (show 4 ≤ (height : ℕ∞ω) by exact_mod_cast room_echo.le))
      have h := (w 0 pos.le (t,x)).add cd.contDiffAt.tendsCAt
      simp only [zero_mul, Real.exp_zero, one_smul] at h
      exact h.congr (.of_forall fun _ => sub_add_cancel ..)
        (.of_forall fun _ => zero_add _)
    · refine ⟨r, pos, fun t x _ => ?_⟩
      rw [eqn]
      exact w r le_rfl (t,x)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.echo BlackHoleFormation.Core.Cord.echo_ok
  BlackHoleFormation.Core.Cord.links

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
