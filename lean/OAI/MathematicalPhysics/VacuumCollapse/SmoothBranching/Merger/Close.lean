module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Expand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Plan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Closing E at a null horizon

With expansion widths fixed, we first make common choices (radial
ceiling, deck, horizon Plan and Bench). The closed worker uses these
row-wise. We then verify:

* continuity on good requests — no convergence estimates in launch
  number needed here;
* for the actual launches, the good-request condition and the desired
  horizon and passage results.

This uses the whole-face Repair API. Smoothness on pre and the
regular rulings, both for auxiliary and repaired metrics, also uses
the finite past sweeps. To get quantitative smooth width as
well, we allow the repairs to have variable protection boundaries,
using the expansion lift from `Repair.Width`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter PDE World Repair Graph
open scoped Topology _root_.ContDiff NNReal
open BaseStation (P)
open ECore EWorker SceneData

local notation "X" => V 4
local notation "M" => Mat 4 4

public class Trim [BaseStation] [ECore] [EWorker] : Prop where
  pos : 0 < width
  small : width < clearance
  fit : Gate.Auxiliary.GateFit P BaseStation.e Γ pin gate width

public theorem makeTrim [Target] [Era] [BaseStation] [BaseOK] [Issue] [BiGauge]
    [ECore] [IZone] [Shelf] [BiSeries] [EPlan] : @Trim _ _ makeEWorker := by
  let := makeEWorker
  exact ⟨half_pos EPlan.pos, (half_lt_self EPlan.pos).trans EPlan.small, EPlan.fit⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeTrim

private lemma cd_tx {k : ℕ∞ω} : ContDiff ℝ k (tx 0 : V 3 → X) :=
  (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)

public lemma trace_tends {m k : ℕ} (hm : m + 1 ≤ k) {u : ℕ → X → M} {g}
    (h : ∀ p, TendsCAt k atTop u g p) (hp : ∀ᶠ i in atTop, PerOn univ (u i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, DataBall m (traceData (u i) 0 - traceData g 0) ε := by
  have a : TendsCOn k atTop (fun i => slice (u i) 0) (slice g 0) univ :=
    fun _ _ => cd_tx.contDiffAt.tendsCAt.andThen (h _)
  have b : TendsCOn m atTop (fun i => slice (pd 0 (u i)) 0) (slice (pd 0 g) 0) univ :=
    fun _ _ => cd_tx.contDiffAt.tendsCAt.andThen
      (((h _).fderiv_right (by exact_mod_cast hm)).clm_apply contDiffAt_const.tendsCAt)
  have ma : (m:ℕ∞ω) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  have mb : (↑(m-1:ℕ) : ℕ∞ω) ≤ m := by exact_mod_cast Nat.sub_le m 1
  exact (a.shrinks_hBall_sub ma (hp.mono fun _ f => f _ trivial) ε hε).and
    (b.shrinks_hBall_sub mb (hp.mono fun _ f => f.pd isOpen_univ 0 _ trivial) ε hε)

private lemma hball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : X → E} {m : ℕ} (h : ContDiff ℝ m g) (hp : PerOn univ g) :
    ∃ R, HBall m (slice g 0) R := by
  obtain ⟨r, hr⟩ := (hp 0 trivial).exists_cBall (h.comp cd_tx)
  exact ⟨_, hr.hBall (hp 0 trivial)⟩

private lemma regular {g : X → M} {m k : ℕ} (hm : m + 1 ≤ k)
    (h : ContDiff ℝ k g) (hp : PerOn univ g) :
    ∃ R, DataBall m (traceData g 0) R := by
  have ma : (m:ℕ∞ω) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  have mb : (↑(m-1:ℕ) : ℕ∞ω) + 1 ≤ k := by exact_mod_cast (show m-1+1 ≤ k by omega)
  obtain ⟨r,a⟩ := hball (h.of_le ma) hp
  obtain ⟨s,b⟩ := hball (h.pd 0 mb) (hp.pd isOpen_univ 0)
  exact ⟨max r s, a.mono (le_max_left ..), b.mono (le_max_right ..)⟩

/-! ## Common choices -/

@[expose] public def lo [ECore] := lip + clearance/2
@[expose] public def cap [ECore] [EWorker] : RadGraph :=
  ⟨fun q => Γ.r q + width/2⟩
local notation "K₀" => Target.r + 10000

private lemma constrained [Ein.CauchyAPI] {S : X → Ein.Settings} {g : X → M} {x : V 3}
    (hg : ContDiff ℝ 2 g) (hs : ∀ p, Sliced (g p))
    (vac : Coord.ricci g (tx 0 x) = 0 ∧ Ein.C S g (tx 0 x) = 0) :
    Ein.ConstrainedAtΛ 0 (slice S 0) (slice g 0) (slice (pd 0 g) 0) x := by
  have met : Coord.IsMetricAt 2 g (tx 0 x) :=
    ⟨hg.contDiffAt, .of_forall fun y => (hs y).isSymm, (hs _).det_ne⟩
  have e : Coord.einstein g (tx 0 x) = 0 := by simp [Coord.einstein, Coord.scalar, vac.1]
  have id := Ein.CauchyAPI.gcΛ 0 met (hs _)
  simp only [e, zero_smul, add_zero, zero_bil, mul_zero] at id
  exact ⟨(Ein.CauchyAPI.dataC_slice S (hg.differentiable (by decide) _)).trans vac.2,
    (by simpa using id.1), funext id.2⟩

section
variable [Target] [BaseStation] [BiGauge] [ECore] [EWorker]

@[expose] public def deck (C : ℝ≥0) : Deck where
  m := K₀ + 20
  lo := lo
  L := C+1
  D := clearance
  cap x := Γ.r (0,x) + width
  S := slice BiGauge.e 0
  y := Closed.deck

public lemma stable_deck [EBase] [ClosedZone] [Ein.CauchyAPI] (h : width < clearance) (C) :
    (deck C).Stable := by
  have s (p) : Sliced (BaseStation.ge p) := (EBase.sliced p).smul (Real.exp_pos _)
  have c0 : ContDiff ℝ (reserve Target.r)
      (fun p : X => Real.exp (2 * stamp 0 (-p 0))) := by
    unfold stamp
    simp only [Pi.zero_apply]
    fun_prop
  have p0 : PerOn univ (fun p : X => Real.exp (2 * stamp 0 (-p 0))) :=
    fun _ _ _ _ => rfl
  have c : ContDiff ℝ (reserve Target.r) BaseStation.ge := c0.smul EBase.cd
  have p : PerOn univ BaseStation.ge := p0.smul EBase.per
  have m : (deck C).m + 1 ≤ reserve Target.r := by dsimp [deck, reserve]; omega
  have l : (2:ℕ∞ω) ≤ reserve Target.r := by
    exact_mod_cast (show 2 ≤ reserve Target.r by unfold reserve; omega)
  exact {
    order := by dsimp [deck]; omega
    settings :=
      let u : ((deck C).m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      hball (EBase.smooth.of_le u) EBase.per_s
    regular := regular m c p
    symm := DataSymm.trace (g := BaseStation.ge) (t := 0) (fun _ => .of_forall s)
    temporal := fun x => s (tx 0 x)
    pos := EBase.clearance_pos
    room := by
      intro x hx
      change Γ.r (0,x) + width + clearance ≤ stop
      linarith only [h, EBase.clearance_pos, ClosedZone.upper 0 x hx]
    constrained := by
      intro x hx lo
      change rad x - (Γ.r (0, angle x) + width) < 2*clearance at hx
      change Ein.ConstrainedAtΛ 0 (slice BiGauge.e 0) (slice BaseStation.ge 0)
        (slice (pd 0 BaseStation.ge) 0) x
      refine constrained (S := BiGauge.e) (x := x) (c.of_le l) s (ClosedZone.vac _ rfl (by rwa [sp_tx]) ?_)
      rw [RadGraph.gap_tx]
      linarith only [h, EBase.clearance_pos, hx]
  }

end

private lemma gateLip [BaseStation] [BaseOK] [ECore] [EWorker] [Trim] :
    ∃ C, ∀ t, LipschitzOnWith C (fun x => gate.r (t,x)) {x | rad x = 1} := by
  let K := Icc 0 P ×ˢ {x : V 3 | rad x = 1}
  have h : LocallyLipschitzOn K gate.r := by
    rintro ⟨t,x⟩ hx
    obtain ⟨C,U,hU,l⟩ := ((Trim.fit.reg.cd (t := t) trivial hx.2).of_le
      (by decide : 1 ≤ (∞:ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,l⟩
  obtain ⟨C,b⟩ := h.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_rad_eq _))
  refine ⟨C, fun t x hx y hy => ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ico BaseOK.P_pos t 0
  rw [zero_add] at hz
  have shift (x : V 3) : gate.r (t + z • P,x) = gate.r (t,x) := by
    simpa [Prod.mk_add_mk, Prod.smul_mk] using Trim.fit.per.zsmul z (t,x)
  have hk (x : V 3) (e : rad x = 1) : (t + z • P,x) ∈ K :=
    ⟨Ico_subset_Icc_self hz, e⟩
  simpa only [shift, Prod.edist_eq, edist_self, zero_max] using b (hk x hx) (hk y hy)

section
variable [Target] [BaseStation] [ECore] [EWorker] [BiGauge]
  [Stride] [SceneData] [SceneRadius]

public class APlan where
  L : ℝ≥0
  bound : ∀ t x, ‖x‖ ≤ 1 → ‖fderiv ℝ s.Γ.r (t, x)‖ < L
  gate_lip : ∀ t, LipschitzOnWith L (fun x => gate.r (t,x)) {x | rad x = 1}
  plan : Scene.Plan
  valid : plan.Valid s (K₀) o Stride.T lo L gate cap SceneRadius.radius
  bench : Bench
  ready : bench.Valid (deck L)

section

variable [BaseOK] [Trim] [EBase] [ClosedZone] [SceneOK] [SceneStride]
  [Ein.CauchyAPI] [Scene.PlanAPI] [Repair.API]

public theorem a_exists : Nonempty APlan := by
  obtain ⟨B,hB⟩ := gateLip
  obtain ⟨C,hC⟩ := SceneOK.valid.toLocal.exists_model_bound
  obtain ⟨p,hp⟩ := Scene.PlanAPI.plan o lo (max B C) gate cap SceneOK.valid.toLocal
    (by omega) (n := Stride.reps) rfl SceneStride.ready
  obtain ⟨b,hb⟩ := Repair.API.repair (stable_deck Trim.small (max B C))
  exact ⟨⟨max B C, fun t x hx =>
    (hC t x hx).trans_le (NNReal.coe_le_coe.mpr (le_max_right ..)),
    fun t => (hB t).weaken (le_max_left ..), p,hp,b,hb⟩⟩

@[expose, instance_reducible] public def makeAPlan : APlan :=
  Classical.choice a_exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeAPlan

end

open APlan
variable [APlan]

@[expose, instance_reducible] public def helpers : Closed.Helpers :=
  ⟨lo, L, gate, cap, SceneData.model⟩

attribute [local instance] helpers

public theorem ranges [Trim] : Closed.Ranges where
  lo := lt_add_of_pos_right lip (half_pos (Trim.pos.trans Trim.small))
  model := rfl
  cap _ _ _ := add_le_add le_rfl (div_le_div_of_nonneg_right Trim.small.le (by norm_num))

public theorem model_ok : ModelOK := ⟨rfl⟩

/-! ## Row worker -/

@[expose] public def horizon (r : ERequest) : Horizon :=
  plan.h r.n (solve r) (phys r)

@[expose] public def setup (r : ERequest) : Setup where
  k := K₀
  o := o
  lo := lo
  L := L
  lam := r.lambda
  g := phys r
  S := BiGauge.e
  H := (horizon r).toRadGraph
  G := gate

public structure RowGood (r : ERequest) : Prop where
  e : good r
  per : PerOn univ (phys r)
  ok : plan.ok (anchorScale r.n) r.n (solve r) (phys r)
  pass : Width.Good (deck L) bench (setup r) (horizon r)

@[expose, instance_reducible] public def makeAWorker : AWorker where
  h := horizon
  good := RowGood
  allows r := Width.Allows (deck L) bench (setup r) (horizon r) r.n

attribute [local instance] makeAWorker

variable [IZone] [EWorkerOK]
  {r : ERequest} {v : ℕ → ERequest}

private lemma cont (hr : RowGood r) (hv : ∀ j, RowGood (v j)) (h : EVary v r) :
    HVaries (fun j => horizon (v j)) (horizon r) := by
  constructor
  intro x hx
  have a := EWorkerOK.continuous hr.e (fun j => (hv j).e) h
  have le : (↑(Target.r + 9990:ℕ):ℕ∞ω) ≤ ↑((K₀)-1:ℕ) := by
    exact_mod_cast (show Target.r + 9990 ≤ (K₀)-1 by omega)
  refine ((valid.cont (v := fun j => phys (v j)) hr.ok ?_
    (fun y => (a y).of_le (by simp)) hx).of_le le).congr ?_ (.refl ..)
  · filter_upwards [h.index] with j hj
    rw [← hj]
    exact (hv j).ok
  · filter_upwards [tendsto_fst.eventually h.index] with ⟨j,y⟩ hj
    dsimp only at *
    rw [← hj]
    rfl

private lemma lower (hr : RowGood r) (hv : ∀ j, RowGood (v j)) (h : EVary v r) {f}
    (hf : Width.Allows (deck L) bench (setup r) (horizon r) r.n f) :
    ∃ fj : ℕ → FoldValue, (∀ j, Width.Allows (deck L) bench
      (setup (v j)) (horizon (v j)) (v j).n (fj j)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, DataBall ((K₀)+20) ((fj j).fold - f.fold) ε := by
  refine (hf.lower (s₀ := setup r) ready (fun j => (hv j).pass) h.lambda ?_ ?_).elim ?_
  · intro ε hε
    have c : TendsCOn (Target.r + 9990:ℕ) atTop
        (fun j y => (horizon (v j)).r (0, angle y))
        (fun y => (horizon r).r (0, angle y))
        {y | rad y = 1} := fun _ => (cont hr hv h).tends
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (c.tendstoUniformlyOn (isCompact_rad_eq _)) ε hε] with j hj
    intro x hx
    have ex : angle x = x := by simpa [hx] using rad_smul_angle x
    have lt := hj x hx
    rw [ex, dist_comm, Real.dist_eq] at lt
    unfold Setup.b
    rw [← max_add_add_right]
    exact max_le_max (sub_le_iff_le_add'.mp (abs_lt.mp lt).2.le)
      (le_add_of_nonneg_right hε.le : gate.r (0,x) ≤ _)
  · have c := EWorkerOK.continuous hr.e (fun j => (hv j).e) h
    have le : (order Target.r : ℕ∞ω) ≤ reserve Target.r := by
      exact_mod_cast (show order Target.r ≤ reserve Target.r by unfold order reserve; omega)
    refine trace_tends (k := order Target.r) (u := fun j => phys (v j)) (g := phys r)
      (by dsimp [deck, order]; omega) ?_ (.of_forall fun j => (hv j).per)
    intro p
    have z : ContDiffAt ℝ (order Target.r) (fun q : X => -q 0) p := by fun_prop
    have j := z.tendsCAt.neg.add (z.tendsCAt.andThen ((h.c _).of_le le))
    exact (j.post (g := fun x => Real.exp (2*x)) (by fun_prop)).smul (c _)
  · rintro p ⟨hp, a⟩
    choose q hq using fun j => (hv j).pass.nonempty ready (v j).n
    refine ⟨fun j => if (v j).n = r.n then p j else q j, fun j => ?_, fun ε hε => ?_⟩
    · dsimp only
      split
      · rename_i e; rw [e]; exact hp j
      · exact hq j
    · filter_upwards [h.index, a ε hε] with j hj aj
      rw [ite_eq_left hj]
      exact aj

public theorem worker_ok : AWorkerOK where
  e_good := RowGood.e
  nonempty h := (RowGood.pass h).nonempty ready _
  continuous := cont
  lower := lower

end

/-! ## Verification on actual runs -/

attribute [local instance] helpers makeAWorker
open APlan
open scoped Assembly.Worker Assembly.Target Assembly.Merger

section
variable [Run] [IField] [BaseStation] [ECore] [EWorker]

public class Grip : Prop where
  firm : Expansion.Firm EField.e ECore.src anchorScale
  lam : Tendsto Run.lambda atTop (𝓝 0)

variable [BaseOK] [ETracks] [Era] [Issue] [BiSeries] [BiGauge]
  [Interior.Scene] [OnSchedule] [Supply] [ESuccess] [PinChoice] [PinDetunes]
  [Expansion.FirmAPI]

public theorem grip : Grip where
  firm := by
    refine Expansion.FirmAPI.firm PinDetunes.detunes _ ?_
      (ESuccess.close.mono fun _ h x _ => le_trans (h x)
        (by have := (norm_nonneg _).trans (h x); linarith only [this])) _
      (.of_forall anchorScale_pos) ?_
    · intro t _
      have z : 1 ≤ order Run.r := by unfold order; omega
      refine ((ETracks.tends _).of_le (by exact_mod_cast z)).congr ?_ (.refl ..)
      filter_upwards with ⟨i,y⟩
      dsimp only
      rw [← zero_add (sp y), tx_add, tx_sp]
    · exact anchorScale_le.mono fun i h => by rw [OnSchedule.slack]; exact h
  lam := by
    refine (Supply.tiny.div_atTop tends_price).congr' ?_
    exact .of_forall fun n => mul_div_cancel_left₀ _ (price_pos n).ne'

end

section
variable [Run] [IField] [BaseStation] [ECore] [EWorker] [BaseOK]
  [BiSeries] [BiGauge] [Trim] [EBase] [ETracks] [ITracks] [ESuccess]
  [SceneData] [SceneOK] [SceneRadius] [Stride] [APlan] [Grip]

private lemma fit : s.Fit (K₀) o Stride.T lo L gate cap EField.e EField.phys := by
  have k : (↑((K₀)+5:ℕ):ℕ∞ω) ≤ order Run.r := by
    change (↑(Run.r+10000+5:ℕ):ℕ∞ω) ≤ order Run.r
    exact_mod_cast (show Run.r+10000+5 ≤ order Run.r by unfold order; omega)
  have one : (1:ℕ∞ω) ≤ order Run.r := by
    exact_mod_cast (show 1 ≤ order Run.r by unfold order; omega)
  let D (n : ℕ) (p : X) := Real.exp (-(2*stamp (IField.c n) (-p 0)))
  have e (n) : EField.e n = fun p => D n p • EField.phys n p := by
    funext p
    unfold D EField.phys expanding
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have loc := SceneOK.valid.toLocal
  exact {
    times := ⟨o_pos, ETracks.short.trans_le (le_mul_of_one_le_left BaseOK.P_pos.le
      (by exact_mod_cast Stride.pos))⟩
    rim_lt := by
      rw [← radiusAt_zero]
      exact (radiusAt_strictMono zero_lt_one).trans ranges.lo
    le_cap := by
      rintro ⟨t,x⟩ h
      exact ⟨(add_lt_add_right (half_lt_self EBase.clearance_pos) lip).trans_le (EBase.lower t x h),
        lt_add_of_pos_right _ (half_pos Trim.pos)⟩
    model_bound := bound
    cap_cont := fun _ _ => loc.Γ_cd.continuous.continuousAt.add continuousAt_const
    cap_period := fun q => congrArg (· + width/2) (loc.Γ_period q)
    gate_cont := fun ⟨_,_⟩ h => (Trim.fit.reg.cd trivial h).continuousAt
    gate_period := Trim.fit.per
    pin := by
      intro t
      have f : pin t = s.pinPt t := by
        unfold pin
        rw [SceneOK.pin]
        exact tx_sp (s.pinPt t)
      rw [← f]
      exact Trim.fit.post t
    cdN := by
      filter_upwards [ITracks.drift, ETracks.reg] with n hn r
      have hc := hn.2
      have c : ContDiff ℝ ∞ (D n) := by unfold D stamp; fun_prop
      rw [e]
      exact (c.of_le (WithTop.coe_le_coe.mpr le_top)).smul (r.1.of_le k)
    slicedN := by
      filter_upwards [ETracks.reg] with n r
      rw [e]
      exact fun p => (r.2 p).smul (Real.exp_pos _)
    cd := ETracks.reg.mono fun _ h => h.1.of_le one
    conformal := .of_forall fun n p =>
      ⟨Real.exp (2*stamp (IField.c n) (-p 0)), Real.exp_pos _, rfl⟩
    tends := fun p => (ETracks.tends p).of_le k
    slow := ESuccess.slow.mono fun _ h _ hr hg => h _ hr.le hg.le
    anchored := by rw [← funext SceneOK.pin]; exact Grip.firm.anchored
  }

private lemma horizons :
    Graph.Output (K₀) o Stride.T lo L gate cap SceneData.model
      EField.phys (fun n => horizon (request n)) :=
  valid.output fit

/-! ## Room for widening -/

variable [SpeedAPI]

private lemma periods_regular :
    ∀ᶠ n in atTop, Width.Regular (EField.phys n) gate L := by
  have k : (1:ℕ∞ω) ≤ ↑((K₀)+5:ℕ) := by exact_mod_cast (show 1 ≤ (K₀)+5 by omega)
  refine Width.regular BaseOK.P_pos (fun p => (fit.tends p).of_le k) EBase.sliced
    fit.slicedN fit.conformal (Trim.fit.reg.of_le (by decide)) Trim.fit.per ?_ L
  intro q hx
  have ht : q.1 ∈ univ := trivial
  have r := Trim.fit.reg
  have opt := optimal_jet hx (r.pos ht hx) (EBase.sliced _)
  have vn : velocity BaseStation.e (gate.jet q) ≠ 0 := by
    intro e
    have t := opt.time
    rw [e] at t
    exact zero_ne_one t
  have pos := Trim.fit.strict _ (r.gap_pt ht hx) _ opt.causal vn
  rw [grad_dot] at pos
  have eq := normal_gap hx (r.pos ht hx) ((r.cd ht hx).differentiableAt (by decide))
    (velocity BaseStation.e (gate.jet q))
  rw [place_pt _ hx, opt.eq] at eq
  exact neg_pos.mp (eq.symm ▸ pos)

private lemma label_controls : ∀ᶠ n in atTop, Width.Controls o (horizon (request n)).label
    (horizon (request n)).star (gate.r - (horizon (request n)).r) := by
  filter_upwards [horizons.valid] with n h
  obtain ⟨v, z, a⟩ := h.along
  refine Width.controls (D' := gate.r - s.Γ.r) horizons.model_good a ?_ ?_
  · intro q hq
    have eq (j) (r : Width.Pair) : HJ.shift (HJ.seam Stride.T j) gate.r r = gate.r r := by
      have e := Trim.fit.per.zsmul (-(j : ℤ) * Stride.reps) r
      unfold HJ.shift HJ.seam Stride.T
      rcases r with ⟨t, x⟩
      rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zsmul_eq_mul, add_comm t] at e
      push_cast at e
      simpa only [neg_mul, mul_assoc] using e
    refine (((fit.gate_cont _ hq).tendsto.comp tendsto_snd).sub
      (h.tends q.1 hq).tendsto).congr fun z => ?_
    exact congrArg₂ (· - ·) (eq _ _).symm rfl
  · intro t
    change 0 < gate.r (t, s.pin t) - s.Γ.r (t, s.pin t)
    have loc := SceneOK.valid.toLocal
    have hx := loc.rad_pin t
    have hp := fit.pin t
    rw [Scene.pinPt, RadGraph.gap,
      loc.reg.rad_pt trivial hx, loc.reg.base_pt trivial hx] at hp
    exact sub_pos.mpr (sub_neg.mp hp)

variable [ClosedZone]

private lemma room :
    ∀ᶠ n in atTop,
      Width.Room (setup (request n)) (horizon (request n)) (width/4) ∧
      ∀ x, rad x = 1 → (setup (request n)).b 0 x ≤ cap.r (0,x) := by
  have high (t) (x) (hx : rad x = 1) : gate.r (t,x) ≤ cap.r (t,x) := by
    change _ ≤ Γ.r (t,x) + width/2
    linarith only [(abs_lt.mp (Trim.fit.near t _ hx)).2, Trim.pos]
  have front (t) : Front lo L (fun x => gate.r (t,x)) := by
    refine ⟨fit.rim_lt, fun {x} hx => ?_, fun {x} hx => (high t x hx).trans ?_, gate_lip t⟩
    · change radiusAt 1 + clearance/2 ≤ gate.r (t,x)
      linarith only [(abs_lt.mp (Trim.fit.near t _ hx)).1, EBase.lower t _ hx,
        Trim.small, Trim.pos]
    · change Γ.r (t,x) + width/2 ≤ stop
      linarith only [ClosedZone.upper t _ hx, Trim.small, Trim.pos]
  have k : (↑((K₀)+20+20:ℕ):ℕ∞ω) ≤ order Run.r := by
    change (↑(Run.r+10000+20+20:ℕ):ℕ∞ω) ≤ order Run.r
    exact_mod_cast (show Run.r+10000+20+20 ≤ order Run.r by unfold order; omega)
  have two : (2:ℕ∞ω) ≤ ↑(K₀) := by exact_mod_cast (show 2 ≤ K₀ by omega)
  have pos : 0 < width/4 := by linarith only [Trim.pos]
  filter_upwards [horizons.valid, periods_regular, label_controls, ETracks.reg, ESuccess.per,
    ESuccess.wave, ESuccess.sealed] with n h speeds controls reg per wave sealed
  have ceiling {t} (ht : t < o) (x) (hx : rad x = 1) :
      (setup (request n)).b t x ≤ cap.r (t,x) :=
    max_le (h.le_cap ht hx) (high _ _ hx)
  have out : gate.Outflow (EField.phys n) (Iio o) := by
    obtain ⟨K, _, μ, hμ, s⟩ := speeds
    exact (outflow_iff ((Trim.fit.reg.of_le (by decide)).mono (subset_univ _))
      (fun _ _ _ => reg.2 _)).mpr fun q _ hx =>
        (s q hx).strict.trans (neg_nonpos.mpr hμ.le)
  have equation (p : X) (ht : p 0 < o) (hr : rim ≤ rad (sp p))
      (d : (setup (request n)).depth p ≤ width/4) :=
    wave p ht hr (by
      have in_cap : rad (sp p) ≤ Γ.r (RadGraph.base p) + width/2 + width/4 :=
        (sub_le_iff_le_add'.mp d).trans (add_le_add (ceiling ht _ (rad_angle _)) le_rfl)
      change rad (sp p) - Γ.r (RadGraph.base p) < width
      linarith only [in_cap, Trim.pos])
  refine ⟨?_, ceiling o_pos⟩
  exact {
    periodic_g := fun {t} _ => per t trivial
    periodic_S := fun _ => EBase.per_s _ trivial
    temporal := fun {p} _ => reg.2 p
    cd := fun _ => reg.1.contDiffAt.of_le k
    smooth := fun _ => EBase.smooth.contDiffAt
    k_bound := by change 100 ≤ K₀; omega
    o_pos := o_pos
    H := ⟨h.front, h.basic.reg.of_le two, h.null.outflow⟩
    G := ⟨fun _ => front _, (Trim.fit.reg.of_le (by decide)).mono (subset_univ _), out⟩
    wave := fun ht hr d => equation _ ht hr (d.trans pos.le)
    equation := equation _
    positive := pos
    regular := speeds
    controls := controls
    gate := fun ht hr hz => ⟨(sealed _ ht hr hz).mono fun _ q => q.1,
      (sealed _ ht hr hz).mono fun _ q => q.2.1⟩
    buffer := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      have hc : (horizon (request n)).r (t, x) ≤ Γ.r (t,x) + width/2 := h.le_cap ht hx
      linarith only [hc, ClosedZone.upper t _ hx, Trim.small, Trim.pos]
    agrees := rfl
    basic := h.basic
    null := h.null
    finitePast := h.brief.finitePast
    turn := h.turn
    gateSmooth := fun ht hr hz => (sealed _ ht hr hz.le).mono fun _ q => q.1
    gateGauge := fun ht hr hz => (sealed _ ht hr hz.le).mono fun _ q => q.2.1
  }

variable [Lor.PathCalc] [Lor.LimitAPI] [Graph.BarrierAPI] [Ein.Evolution]

private lemma tends : Width.Tends (deck L) (fun n => setup (request n))
    (fun n => horizon (request n)) where
  fits := by
    filter_upwards [room] with n hn a ha
    obtain ⟨B, e, small⟩ := hn.1.enlargement (lt_min ha (half_pos Trim.pos))
    refine ⟨B, e, ⟨e.protected_part, rfl, rfl, rfl, fun x hx => ?_, rfl⟩,
      fun t x ht hx => (small t x ht hx).trans (add_le_add le_rfl (min_le_left ..))⟩
    refine (small 0 x o_pos hx).trans ((add_le_add (hn.2 x hx) (min_le_right ..)).trans ?_)
    change Γ.r (0,x) + width/2 + width/2 ≤ Γ.r (0,x) + width
    rw [add_assoc, add_halves]
  lam := Grip.lam
  trace := trace_tends (m := Run.r+10000+20) (by unfold order; omega)
    ETracks.local ESuccess.per

public theorem makeAReady [EReady] : AReady where
  often := by
    have f : Expansion.Firm EField.e (fun t => sp (s.pinPt t)) anchorScale := by
      rw [← funext SceneOK.pin]
      exact Grip.firm
    filter_upwards [EReady.often, ESuccess.per, valid.ev_ok fit f, tends.ready ready]
      with n he p z b
    exact ⟨he,p,z,b⟩

public theorem passage_ok [Choices] [Allowed] : Closed.PassageOK := by
  have repair := (tends.works ready (f := Choices.val) Allowed.often).1
  refine ⟨horizons, ?_, repair, ?_⟩
  · filter_upwards [horizons.valid, room] with n h d
    apply h.smooth
    intro t x ht hx ne
    have z := h.basic.gap_cyl ht hx
    have m := h.basic.mem_chamber ht z
    exact (d.1.toGuided.aux m.1 m.2.1 z.le (fun _ => by rwa [h.basic.mark_cyl ht hx])).1.self_of_nhds
  · filter_upwards [repair.vac, room] with n h d
    intro p ht hr hz hm
    exact d.1.toGuided.repairedSmooth h.toResult ht hr hz hm

public theorem rad_width [Choices] [Allowed] : RadWidthA :=
  ⟨(tends.works ready (f := Choices.val) Allowed.often).2⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Merger.helpers SmoothBranching.Merger.ranges SmoothBranching.Merger.model_ok
  SmoothBranching.Merger.makeAWorker SmoothBranching.Merger.worker_ok SmoothBranching.Merger.grip
  SmoothBranching.Merger.makeAReady SmoothBranching.Merger.passage_ok SmoothBranching.Merger.rad_width

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
