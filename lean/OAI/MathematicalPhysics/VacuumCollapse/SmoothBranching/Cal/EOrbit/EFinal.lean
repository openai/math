module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Setup.CalEGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit.EOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.AnnualOK

/-!
# Finalizing chamber ticket records

The properties needed for merging are as follows.

* At the working station, having bare equations off cable support,
  vacuum, and a suitable core clear of E cables.
* Down the timetable, having the reduced equation through this core,
  also with the stationary settings.
* High regularity and periodicity.
* Besides convergence, slow transitions between adjacent tickets.
  We get this by running twin executions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param CPU Feas Code Stab Filter
open Merger (reserve)
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Adjacent tickets -/

section
variable [Bench] [Scope]

private def reading (b : Bool) (s : Station) : Ground (EAlg.Ten ℝ) :=
  cond b (Scope.v s) (Scope.u s)

private def region (b : Bool) := cond b (Ha.ke 0.196) Ha.ki

end

section
variable [Device] [Program] [Bench] [Scope] [Venue] [Display] [Stock]
variable [Studio] [Master] [DeviceOK]
variable [SiteCore] [SiteData] [CoreSeed] [Channel] [ChannelOK] [SurfaceChannel]

private lemma period (q : Hy Req) (hq : IsTiny q) :
    Ev (Scope.P (factory q) = cal.P) := by
  apply (ChannelOK.current_near hq).ev (std_cal_P.map fun p (x : Station × Req) => Scope.P x.1 = p)
  filter_upwards [SurfaceChannel.now, cal_P, Master.generic, Master.period]
    with _ h ep eg em
  exact h.period.mono fun _ he => he.trans
    ((congrArg (fun c : Console turf => c.P) eg).trans (em.trans ep.symm))

variable [Built] [Annual] [AnnualOK] [Fork] [CoreSeedOK]

private lemma surfaces : Ev (∀ p, Surface labEnv (ticket p) ∧ Scope.P (ticket p) = cal.P) := by
  rw [ev_forall]
  intro p
  have h := (AnnualOK.late p).tiny
  exact (SurfaceChannel.ticket h).and (period _ h)

variable [ProgramOK] [TicketAccess]

private lemma twin [Scale] (b : Bool) (p : Hy (Bool → Plate))
    (h₁ : AlivePlate (p false)) (h₂ : AlivePlate (p true))
    (he : Ev (cal.Adj (p false) (p true)))
    (t : Hy ℝ) (x : Hy (V 3)) (ht : Ev (t ∈ Set.Icc 0 cal.P)) (hx : Ev (x ∈ region b)) :
    ‖reading b (ticket (p false)) t x - reading b (ticket (p true)) t x‖ ≺[powb] 1 := by
  have huge := h₁.year.huge_ticket
  let := Session.twin huge
  apply twin_get huge (fun i => reading b (ticket (p i)) t x)
  have t_le : t ≲[powb] 1 :=
    .trans (.of_le (ht.mono (·.1)) (ht.mono (·.2)))
      (std_cal_P.level_bound.mono level_le_powb)
  have x_le : ‖x‖ ≲[powb] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hx] with i hi
    apply (norm_le_rad _).trans
    cases b with
    | false => exact le_trans (show _ ≤ (0.133 : ℝ) from hi) (by norm_num)
    | true => exact hi.2.trans (by norm_num)
  have ft := twin_const_real huge t t_le
  have fx := twin_const huge x x_le
  have fq := (h₁.feasible (p := p) h₂ he).req
  cases b with
  | false => exact fq.u ft fx (hx.mono fun h _ _ => h)
  | true =>
    refine fq.v ft fx ?_
    filter_upwards [surfaces,hx] with i hs hi
    intros
    change x ∈ Ha.ke (Scope.cap (ticket (p side)))
    rw [(hs _).1.cap]
    exact hi

private abbrev orbit : Hy (ℕ → Station) :=
  fun n => ticket (cal.label n)

variable [Target] [Running]

private lemma late_step (b : Bool) :
    Ev (∀ n : ℕ, Y ≤ cal.yearOfCycle n → ∀ t ∈ Set.Icc 0 cal.P, ∀ x ∈ region b,
      ‖reading b (orbit n) t x - reading b (orbit (n+1)) t x‖ ≤
        (@Era.h era n) ^ reserve Target.r) := by
  rw [ev_forall]
  intro n
  rw [ev_imp]
  intro hn
  let : Scale := ⟨fun [_] => @Era.h era n⟩
  have hc : AliveCycle n := (late_Y.mono hn).alive
  let n' : Hy ℤ := fun [_] => (n+1 : ℕ)
  have d : (n' : ℝ) - (↑n : ℤ) ≲[powb] 1 :=
    .of_ev_eq (.of_forall (by intro; simp [n']))
  rw [ev_forall]
  intro t
  rw [ev_imp]
  intro ht
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  have h := twin b (fun f => cal.label (cond f n' n)) hc.plate (hc.shift d).plate
    (hc.year.adj d) t x ht hx
  filter_upwards [hc.year.ok.powb_strict_iff.mp h _ (.const ↑(reserve Target.r))] with _ h'
  rw [Real.rpow_natCast] at h'
  exact (le_abs_self _).trans h'.le

private lemma steps (b : Bool) :
    Ev (letI := era; Steps (fun s => (reading b s).uncurry) orbit (region b)) := by
  filter_upwards [late_step b, surfaces] with _ h hs
  have target := cal.tendsto_yearOfCycle.comp
    (tendsto_natCast_atTop_atTop (R := ℤ))
  filter_upwards [target.eventually (eventually_ge_atTop Y)] with n hn
  intro p hp
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico cal.P_pos (p 0) 0
  rw [zero_add] at hk
  have per (i : ℕ) : Function.Periodic (reading b (orbit i)) cal.P := by
    have H := hs (cal.label i)
    rw [← H.2]
    cases b with
    | false => exact H.1.per_u
    | true => exact H.1.per_v
  have hb := h n hn _ (Set.Ico_subset_Icc_self hk) _ hp
  rw [(per n).zsmul k, (per (n+1)).zsmul k, norm_sub_rev] at hb
  exact hb

end

/-! ## Geometry -/

open Merger World PDE

section
variable [Bench] [Scope] [Venue] [SiteCore] [SiteData]
variable [EAlg.Reduced.ReducedAPI] {env : Env} {s : Station}

public lemma compatible (h : Surface env s) : @Compatible (gauge s) := by
  let := gauge s
  refine ⟨?_⟩
  intro p g hrad hg hs hp hi
  have hgm : Coord.IsMetricAt 1 g (switch p) :=
    ⟨hg, hs.mono fun _ h => h.isSymm, hs.self_of_nhds.det_ne⟩
  obtain ⟨ε,hε,he⟩ := h.cipher.compatible
  have hS : BiGauge.e p = EAlg.Reduced.pullSettings switch BiGauge.i p := by
    obtain ⟨l,u⟩ := Input.band hrad
    exact he p ⟨by linarith only [hε,l], by linarith only [hε,u]⟩
  rw [Ein.C,hS,← Ein.C]
  rw [EAlg.Reduced.C_pull (contDiff_switch.contDiffAt.of_le (by decide))
    (pull_det_ne_iff.mp hp.det_ne).2 hgm, hi, Matrix.mulVec_zero]

end

section
open Ha Geometry

variable [SiteCore] [SiteData] [Cusp.Engine] {env : Env} {s : Show env.θ} {p : V 4}

private lemma inside (h : Duet env true s) (hp : p ∈ ann) :
    sp p ∈ ke s.cap ∧ sp p ∈ Ha.cube := by
  rw [h.story.cap]
  have hke : sp p ∈ ke 0.196 :=
    ⟨le_trans (by norm_num) hp.1.le,hp.2.le.trans (by norm_num)⟩
  exact ⟨hke,ke_cube (by norm_num) hke⟩

-- Here and below, take some arguments explicitly (e.g. `v`), rather than
-- unifying projections under many layers of differentiation and metric operations.

private lemma equation [EAlg.Reduced.ReducedAPI] (h : Duet env true s)
    (v : Ground (EAlg.Ten ℝ)) (eqv : s.v = v) (e : Ha.Setup) (eqe : s.east = e)
    (cd : ContDiff ℝ 2 v.uncurry)
    (hp : p ∈ ann) (off : p ∉ e.senders) :
    Ein.F e.localS.uncurry (expanding 0 (met v)) p = 0 := by
  subst v e
  have hi := inside h hp
  exact Ha.Setup.expand_F s.xi hi.2 off cd.contDiffAt
    (h.union.studio.good _ _ hi.1) (h.union.pairing.solves _ _ hi.1)

private lemma post (h : Decking env true s) (site : Site) (eq : s.site = site)
    (hs : p ∈ s.east.senders) :
    env.crease = false ∧ 0 < (edge site.e rim stop).extGraph.gap p := by
  subst site
  rw [Sheet.ext_gap]
  have hl := h.cues.hem.laid
  refine ⟨?_,hl.post _ (s.east.senders_subset hs)⟩
  cases hc : env.crease
  · rfl
  exfalso
  obtain ⟨a,b,c⟩ := hl.sparse hc
  obtain ⟨_,_,ht⟩ := h.duet.union.cipher.east.timed
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
  simp only [(ht.zeroX j (by omega)).2,(ht.zeroC j (by omega)).2,
    (ht.zeroA j (by omega)).2,footprint_zero,Set.union_empty] at hj
  exact hj

variable [Tracks] [PaletteAPI] [BarrierAPI] [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI]

private lemma quiet (h : Decking env true s)
    (v : Ground (EAlg.Ten ℝ)) (eqv : s.v = v) (e : Ha.Setup) (eqe : s.east = e)
    (cd : ContDiff ℝ 2 v.uncurry)
    (big : 1000000 ≤ env.θ.S * 90 / 100)
    (hp : p ∈ ann) (off : p ∉ e.senders) :
    Ein.C e.localS.uncurry (expanding 0 (met v)) p = 0 ∧
      Coord.ricci (expanding 0 (met v)) p = 0 := by
  subst v e
  obtain ⟨_,hc,hv⟩ := h.outline.fort.clear (by exact_mod_cast big)
  obtain ⟨hk,hi⟩ := inside h.duet hp
  have hg : EAlg.Reduced.Good (s.v.uncurry p) := h.duet.union.studio.good _ _ hk
  constructor
  · rw [← Ha.Setup.expand_C s.xi hi off (cd.differentiable (by decide) _) hg]
    exact hc _ _ hk
  · rw [Ha.Setup.expanding_met]
    have hz := hv.e _ hk
    rw [weft, EAlg.ein_zero (gland_cd _ cd.contDiffAt) (gland_det _ hg), zero_smul] at hz
    exact hz

end

/-! ## Running at the working station -/

variable [Target] [CoreSeed]

private lemma margin :
    Ev (reserve Target.r ≤ labEnv.farm.j ∧
        reserve Target.r ≤ labEnv.θ.S - 200 ∧
        reserve Target.r ≤ labEnv.θ.S * 9 / 10 ∧
        1000000 ≤ labEnv.θ.S * 90 / 100) := by
  have m := (Std.const (reserve Target.r)).lt_giant (show 0 < 20 from by decide)
  have s := (Std.const (2 * reserve Target.r + 2000000)).lt_giant (show 0 < 2000 from by decide)
  filter_upwards [m,s] with _ hm hs
  have eq : labEnv.farm.j = 101 * giant 20 := rfl
  have es : labEnv.θ.S = giant 2000 + 1 := rfl
  rw [eq, es]
  omega

/-- Separate the fixed station part, also used in a frozen calendar variant. -/
public lemma fixed [Program] [Bench] [Scope] [Venue] [Display] [Stock]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Channel] [SurfaceChannel] [TransmissionChannel]
    [LatchAPI] [PaletteAPI] [Ha.BarrierAPI] [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI] :
    Ev (Fixed labEnv working) := by
  filter_upwards [SurfaceChannel.later, TransmissionChannel.later, margin]
    with _ surf trans ⟨mf,mi,me,big⟩
  have d := trans.bare.deck
  have cd {s} (h : Surface labEnv s) : ContDiff ℝ 2 (Scope.v s).uncurry :=
    h.cd_v.of_le (by
      have two : 2 ≤ reserve Target.r := by unfold reserve; omega
      exact_mod_cast two.trans me)
  exact
    { center := surf.center
      good := surf.good
      farm := mf
      cdI := mi
      cdE := me
      post := fun _ _ hp => post d (Venue.site working) rfl hp
      gauge_zero := fun _ hp off =>
        (quiet d (Scope.v working) rfl (Scope.east working) rfl (cd surf.center) big hp off).1
      vacuum := fun _ hp off =>
        (quiet d (Scope.v working) rfl (Scope.east working) rfl (cd surf.center) big hp off).2 }

variable [Fork] [Device] [Running] [Program] [Bench] [Scope] [Venue] [Display] [Stock]
variable [Studio] [Master] [DeviceOK] [ProgramOK] [StockOK] [CoreSeedOK]
variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
variable [Channel] [ChannelOK] [SurfaceChannel] [TransmissionChannel]
variable [Built] [Annual] [AnnualOK] [TicketAccess]
variable [LatchAPI] [PaletteAPI] [Ha.BarrierAPI] [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI]

private lemma run :
    Ev (letI := era; Input labEnv working orbit) := by
  filter_upwards [SurfaceChannel.later, TransmissionChannel.later,
    period _ tiny_baseReq, AnnualOK.future_nat, surfaces, fixed,
    steps false, steps true] with _ surf trans per tend each fix si se
  have mi := fix.cdI
  have me := fix.cdE
  let := era
  have cd {s} (h : Surface labEnv s) : ContDiff ℝ 2 (Scope.v s).uncurry :=
    h.cd_v.of_le (by
      have two : 2 ≤ reserve Target.r := by unfold reserve; omega
      exact_mod_cast two.trans me)
  refine
    { toFixed := fix
      period := per
      each := fun _ => (each _).1
      periods := fun _ => (each _).2.trans per.symm
      equation := ?_
      u := fun p => ((surf.u p trivial).of_le (Nat.cast_le.mpr mi)).reindex tend
      v := fun p => ((surf.v p trivial).of_le (Nat.cast_le.mpr me)).reindex tend
      step_u := si
      step_v := se }
  filter_upwards [(tendsto_map.comp tend).eventually trans.live,tend.eventually surf.east]
    with n ht east
  intro p hp off
  change Scope.east (orbit n) = _ at east
  change Ein.F (Scope.east working).localS.uncurry _ _ = _
  rw [← east] at off ⊢
  exact equation ht.duet (Scope.v (orbit n)) rfl (Scope.east (orbit n)) rfl
    (cd (each _).1) hp off

/-! ## Providers -/

variable [Geometry.EdgeFacts] [Pin.CongrAPI] [HeaderWorld] [SiteBridge] [CorePinned]

public theorem exists_log : ∃ _l : ELog, EReport ∧ ESeal := by
  have h : Ev (
      letI := era
      letI := base working
      letI := issue working orbit
      letI := gauge working
      letI : PinChoice := ⟨labEnv.K⟩
      ∃ _c : ECore, ReadyE Fork.crease ∧
        Stamp Fork.crease CoreSeed.env (Venue.site working).shell
          (Scope.scene working).setup (Scope.east working)
          (fun n => Scope.u (orbit n)) (fun n => Scope.v (orbit n))) := by
    filter_upwards [run, TransmissionChannel.later, CoreSeed.adapt_turf, CoreSeedOK.crease, CorePinned.ev]
      with _ h trans he hc hpin
    change labEnv = _ at he
    let := era
    have hdr := h.center.header
    have hp := hdr.farm.proper
    have good := h.realize hdr.egood hp.subset hp.full
      ⟨_,trans.keyed.tangent hpin⟩ hpin (compatible h.center)
    rw [← hc, ← he]
    exact good
  obtain ⟨c,h⟩ := ev_exists.mp h
  let : ELog :=
    { base := base working
      issue := issue working orbit
      gauge := gauge working
      pin := ⟨labEnv.K⟩
      core := c }
  exact ⟨inferInstance,⟨h.mono And.left⟩,⟨h.mono And.right⟩⟩

@[instance_reducible, expose] public def log : ELog :=
  exists_log.choose

public theorem report : @EReport _ log _ _ _ :=
  exists_log.choose_spec.1

public theorem stampLog : @ESeal _ _ _ _ _ _ _ _ _ log :=
  exists_log.choose_spec.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.EOrbit.log SmoothBranching.Cal.EOrbit.report SmoothBranching.Cal.EOrbit.stampLog

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit
