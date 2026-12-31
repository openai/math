module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Host -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorRem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodTape -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach

-- internal

/-!
# Perturbations

For acceptance of a nearby interior play, first recover the new
mark from the slot curve. This permits periodic exterior
attachment near the station at fixed settings. Repackage.

Also compares topologies:

* uniform finite-order estimates versus converging-point tests;
* passage to high horizon comparison;
* passage to soft topology (Taylor expansion after alignment).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Source.Config

open Set _root_.Filter Topology Cyl
open scoped Accelerate -- internal

open Stock -- internal

variable {c : Source.Config} [c.Ready] {S : Station c} {T : ℋ (Station c)}

/-! ### Acceptance -/

section
open Aug Source

-- begin internal
-- Fixed stage and zero force: lab metric on the tube,
-- frozen reduction, frame system for mark recovery.

private theorem region {p : Play c} (h : S.Good)
    (hs : p.toStage = S.stage ∧ p.force = 0)
    (hp : p.Solves) (hv : Source.Good c p.rates) :
    FrameDomain c p.tensor S.L ∧ Framed p.tensor S.L p.rates p.frame ∧
    Cyl.Periodic p.g S.L ∧ COn ↑(c.r / 2 : ℕ) p.g (tube 1) ∧
    ∀ x ∈ tube 1, S.stage.law.F p.g x = 0 := by
  have hD : p.D = tube 1 := by rw [hs.1]; rfl
  have L : p.L = S.L := by rw [hs.1]; rfl
  have lab := p.lab_univ.trans (Stock.domain hp.charts hD)
  have reg : COn (mid c) p.g (tube 1) := lab ▸ hp.reg.g
  rw [← L]
  refine ⟨⟨L.symm ▸ h.pos, fun x => congrArg ER.unpack (hp.periodic.g x), ?_, by budget c []⟩,
    ⟨fun t => congrArg Prod.fst (hp.periodic.slots t),
      fun _ => hp.sol.ok.pose _ trivial, frame_ode hp, hv.ordered⟩,
    hp.periodic.g, reg.lower (by budget c []), fun x hx => ?_⟩
  · intro x hx
    have hi : rad x < 1 := (tube_mem.mp hx).trans_lt (by norm_num)
    refine ⟨ER.cAt_tensor_iff.mpr ((reg x hi.le).lower (by budget c [])), ?_⟩
    filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hi)] with y hy
    exact hp.sol.ok.temporal _ (lab.symm ▸ hy)
  · rw [← hs.1]
    simpa only [hs.2, Pi.zero_apply] using hp.sol.wave (lab.symm ▸ hx)

private theorem perturbed (h : S.Good) (p : ℋ (Play c))
    (hs : Ev (p.toStage = S.stage ∧ p.force = 0))
    (hp : Ev p.Solves) (hv : Cv p.rates S.v)
    (hz : ∀ (t : ℋ ℝ) u, Cv t u → CvJet (nearLevel c) p.slots t S.slots u)
    (hg : TubeCv (nearLevel c) p.g (S.g .inner)) :
    ∃ m : ℋ Mark, S.Perturb (c.r / 2) S.par p.g m ∧
      Ev (Tracks m p.frame ∧ m.v = p.rates) := by
  obtain ⟨dom₀, fr₀, -⟩ := region h ⟨rfl, rfl⟩ h.solves h.source
  have rates : Ev (Source.Good c p.rates) := hv.ev ((isOpen_good _).mem_nhds h.source)
  have props := ((hs.and hp).and rates).mono fun ⟨⟨s, hp⟩, v⟩ => region h s hp v
  simp only [Ev.and_iff] at props
  obtain ⟨dom, fr, per, reg, sol⟩ := props
  have mc : MarkCv 3 p.tensor (S.G .inner) := by
    intro x y hx ht
    refine ((hg x y hx ?_).clm ER.unpackCLM).lower (by budget c [] [nearLevel])
    evt [ht]
    exact (tube_mem.mp ht).trans (by norm_num)
  obtain ⟨m, near, eq⟩ := recover_near h.tracks h.geo.mark dom₀ fr₀ dom fr mc hv
    (fun t u ht => (hz t u ht).fst.val)
  exact ⟨m, ⟨(h.bg.smoothMove_refl h.smooth).mono le_top, per, reg, sol, near.mark,
    hg.mono (by budget c [] [nearLevel]), near.rates, fun _ _ ht => near.squad ht⟩, eq⟩

-- end internal

/-- Extension from interior solutions. -/
public theorem Good.commit (h : S.Good) (p : ℋ (Play c))
    (hs : Ev (p.toStage = S.stage ∧ p.force = 0))
    (hp : Ev (Source.Valid p.profile ∧ p.Solves ∧ p.HasData (Aug.work c) 0))
    (hv : Cv p.rates S.v)
    (hz : ∀ (t : ℋ ℝ) u, Cv t u → CvJet (nearLevel c) p.slots t S.slots u)
    (hg : TubeCv (nearLevel c) p.g (S.g .inner)) :
    ∃ T : ℋ (Station c), Cvg T S ∧
      Ev (T.Good ∧ T.orbit = p ∧ (S.Enhanced → T.Enhanced)) := /-impl-/ by
  obtain ⟨m, hm, mark⟩ := perturbed h p hs (hp.mono fun hh => hh.2.1) hv hz hg
  obtain ⟨b, hb, cv⟩ := h.bg.attach (by budget c []) le_rfl
    (fun s => (h.mid s).lower (by budget c []))
    (fun s => (h.smooth s).lower le_top) hm
  let U : ℋ (Station c) := ⟨b, p.profile, p.slots⟩
  simp only [Ev.and_iff] at hb
  obtain ⟨good, post, L, par, g, me, -, enh⟩ := hb
  refine ⟨U, ⟨L, par, hv.congr_ev ?_, hz, ?_, cv.mono (by budget c [] [farLevel])⟩, ?_⟩
  · evt [me, mark]
    rw [← me] at mark
    exact mark.2.symm
  · intro x y hx ht
    exact (hg x y hx ht).congr (g.mono fun e => .of_forall (congrFun e)) .rfl
  · evt [good, post, L, par, g, me, enh, mark, hs, hp]
    rw [← me] at mark
    have orbit : U.orbit = p := by
      change Play.mk b.stage (b.mark.v, p.profile, 0) (b.g .inner, p.slots) =
        Play.mk p.toStage (p.rates, p.profile, p.force) (p.g, p.slots)
      rw [mark.2, hs.1, hs.2, g]
      unfold Background.stage
      rw [L, par]
    refine ⟨⟨good, post, ?_, mark.1, hp.1, orbit.symm ▸ hp.2.1, orbit.symm ▸ hp.2.2⟩, orbit, enh⟩
    intro s
    change (b.par s).RegBase _ _
    rw [par]; exact h.smooth s
end

/-! ### Metric and horizon comparison -/

-- begin internal
-- Symmetric comparison at the lower far level; also used for soft convergence.

private theorem pairCv (hc : Cvg T S) (s : Side) :
    TubeCv (farLevel c) (T.G s) (S.G s) := by
  intro x y hx ht
  have hj : TubeCv (farLevel c) (T.g s) (S.g s) := by
    cases s
    · exact hc.inner.mono (by budget c [] [farLevel, nearLevel])
    · exact hc.outer
  exact (hj x y hx ht).clm ER.unpackCLM

private theorem canonical (h : S.Good) (s : Side) :
    S.H s = theHorizon s (S.G s) :=
  eq_theHorizon ((h.geo.good.side s).of_le (by budget c []))
    ((h.geo.horizon s).of_le (by budget c [])) (h.geo.attracts s)

-- end internal

public theorem Cvg.met (hc : Cvg T S) (s : Side) :
    MetCmp (farLevel c) (T.G s) 0 (S.G s) := /-impl-/ by
  intro t t₀ x x₀ ht hx hb
  simp only [sub_zero] at ht
  exact pairCv hc s _ _ (ht.xcons hx) (hb.mono fun h => tube_mem_cons.mpr h)

public theorem Cvg.hor (hc : Cvg T S) (h : S.Good) (ht : Ev T.Good) (s : Side) :
    HorCmp (c.M - 10 : ℕ) (T.H s) 0 (S.H s) := /-impl-/ by
  have hm : 100 ≤ c.M := by budget c []
  let k := c.M - 20
  have hh : HorCmp (k+10) (theHorizon s (T.G s)) 0 (S.H s) := by
    refine MetCmp.horizon_high (MetCmp.of_le (hc.met s) ?_) ?_ ?_ ?_ ⟨S.L, ?_⟩
    · budget c [] [k, farLevel]
    · evt [ht]
      exact (ht.geo.good.side s).of_le (by budget c [] [k])
    · exact h.geo.toStationOpt.attractor hm c.α_pos
        (Source.Config.EReady.alpha_lt c) s (by omega)
    · exact (h.geo.horizon s).of_le (by budget c [] [k])
    · evt [ht, hc.period] with ht L
      exact ⟨_, ⟨ht.pos, L.le⟩, ht.geo.periodic s⟩
  rw [show c.M - 10 = k + 10 by omega, Nat.cast_add, Nat.cast_ofNat]
  intro t t₀ θ θ₀ ct cθ hn
  refine (hh ct cθ hn).congr ?_ .rfl
  evt [ht]
  rw [canonical ht]

/-! ### Finite-order neighborhoods

Uniform tape control is equivalent to jet convergence along converging
points, by periodicity and compactness modulo echoes.
-/

-- begin internal

omit [c.Ready] in
private theorem near (h : S.Good) (ht : Ev T.Good) (hc : Cvg T S)
    (ε : ℝ) (he : 0 < ε) : Ev (Near ε S T) := by
  have slot := uniform_time_tape h.pos he h.solves.periodic.slots
    ((ht.and hc.period).mono fun ⟨h, e⟩ => e ▸ h.solves.periodic.slots) hc.slots
  have met (s) {k : ℕ} (cv : TubeCv k (T.g s) (S.g s)) :=
    (PeriodCompact.tube h.pos 1).uniform_tape he (h.bg.periodic s)
      ((ht.and hc.period).mono fun ⟨h, e⟩ => e ▸ h.bg.periodic s)
      (fun x hx y _ cx => cv x y cx hx)
  evt [hc.period, hc.par, hc.rates.eventually (Metric.closedBall_mem_nhds _ he),
    slot, met _ hc.inner, met _ hc.outer] with hp hpar rate slot inner outer
  exact ⟨hp.symm, hpar.symm, by rw [dist_comm]; exact rate, slot, inner, outer⟩

-- end internal

/-- Converging-point tests for neighborhood convergence. -/
public theorem cvg_iff (h : S.Good) (ht : Ev T.Good) :
    Cvg T S ↔ ∀ ε > 0, Ev (Near ε S T) := /-impl-/ by
  refine ⟨near h ht, fun hc => ?_⟩
  have lo : (nearLevel c : ℕ∞) ≤ Aug.mid c := by budget c [] [nearLevel]
  have both {k : ℕ} {s : Side} (hk : (k : ℕ∞) ≤ nearLevel c)
      (close₁ : ∀ ε > 0, Ev (∀ x ∈ tube 1,
        dist (tape k (S.g s) x) (tape k (T.g s) x) ≤ ε)) :
      TubeCv k (T.g s) (S.g s) := by
    intro x y hx hb
    have lo : (k : ℕ∞) ≤ Aug.mid c := hk.trans lo
    exact .of_tape_dist (tube_closed _) ((h.mid s).lower lo)
      (ht.mono fun h => (h.mid s).lower lo) close₁ hx hb
  have r := hc 1 one_pos
  refine ⟨r.mono (fun h => h.period.symm), r.mono (fun h => h.par.symm), ?_, ?_,
    both le_rfl (fun ε he => (hc ε he).mono fun h => h.inner),
    both (by budget c [] [nearLevel, farLevel]) (fun ε he => (hc ε he).mono fun h => h.outer)⟩
  · exact Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he =>
      (hc ε he).mono fun h => (dist_comm _ _).trans_le h.rates
  · intro t u cu
    exact .of_tape_dist isClosed_univ (h.slots.lower lo) (ht.mono fun h => h.slots.lower lo)
      (fun ε he => (hc ε he).mono fun h x _ => h.slots x) cu (Ev.all trivial)

/-! ### Soft comparisons -/

omit [c.Ready] in
/-- The paired jets for comparing in aligned coordinates on the tube. -/
public theorem Cvg.lab (h : S.Good) (ht : Ev T.Good) (hc : Cvg T S)
    {x : ℋ (X 4)} {y} (cx : Cv x y) (hx : Ev (x ∈ tube 1)) :
    CvJet (nearLevel c) T.orbit.phi x S.orbit.phi y ∧
    CvJet (nearLevel c) T.orbit.g (T.orbit.phi x) S.orbit.g (S.orbit.phi y) := /-impl-/ by
  have cp : CvJet (nearLevel c) T.orbit.phi x S.orbit.phi y :=
    (Source.chart_cv (hc.slots _ _ (tendsto_pi_nhds.mp cx _)).fst.fst cx
      (h.solves.charts.pose_valid _)).1
  refine ⟨cp, hc.inner _ _ cp.val ?_⟩
  evt [ht, hx]
  exact (ht.solves.charts.phi_tube (by norm_num)).mpr hx

-- begin internal

private theorem small {x : X 3} (hx : ‖x‖ ≤ 0.01) (t : ℝ) :
    X.cons t (focus + x) ∈ tube 1 := by
  rw [tube_mem, rad_cons]
  have h := (abs_le.mp (len_sub_focus (focus+x))).2
  rw [add_sub_cancel_left] at h
  linarith

private theorem sides {P : ℋ (Side → Prop)} (hp : ∀ s, Ev (P s)) : Ev (∀ s, P s) := by
  evt [hp .inner, hp .outer] with a b
  intro s
  cases s <;> assumption

-- Echoed spatial families. (Pull back and then shift, or shift the chart first.)

omit [c.Ready] in
private theorem per_soft (h : S.Good) : Function.Periodic S.softG S.L := by
  have echo : ∀ x, S.orbit.phi (x + X.cons S.L 0) = S.orbit.phi x + X.cons S.L 0 :=
    h.solves.charts.phi_shift_one
  have per : Periodic S.orbit.aligned S.L := by
    intro x
    unfold Aug.Play.aligned pullMetric
    rw [ER.jac_echo echo, echo]
    exact congrArg (fun A => Mat.pull A _) (h.geo.periodic .inner _)
  intro t
  funext x
  simpa only [← X.cons_add, add_zero] using! per (X.cons t (focus+x))

omit [c.Ready] in
private theorem per_ray (h : S.Good) :
    Function.Periodic (fun t => tape 15 (S.G .inner) (S.orbit.ray t)) S.L := by
  intro t
  have e : S.orbit.ray (t+S.L) = S.orbit.ray t + X.cons S.L 0 := h.solves.charts.ray_shift_one t
  dsimp only
  rw [e]
  exact (h.geo.periodic .inner).tape_jet 15 _

section
variable (h : S.Good) (ht : Ev T.Good) (hc : Cvg T S)
include h ht hc

-- Test any pair of corresponding periodic observables at converging times.

omit [c.Ready] in
private theorem shorten {E : Type} (f : Station c → ℝ → E)
    (per : ∀ {s : Station c}, s.Good → Function.Periodic (f s) s.L) (t : ℋ ℝ) :
    ∃ (r : ℋ ℝ) (u : ℝ), Cv r u ∧ Ev (f S r = f S t ∧ f T r = f T t) := by
  obtain ⟨n, u, cu⟩ := slip_time_cv h.pos t
  refine ⟨_, _, cu, ?_⟩
  evt [ht, hc.period] with ht L
  exact ⟨(per h).int_mul n _, (L ▸ per ht : Function.Periodic (f T) S.L).int_mul n _⟩

-- Both centered spatial fields have a common jet limit,
-- even at unbounded times, near the ray.

private theorem soft_curve (t : ℋ ℝ) (x : ℋ (X 3)) (hx : Ev (‖x‖ ≤ 0.01)) :
    ∃ g y, CvJet ↑(4*c.N+2 : ℕ) (S.softG t) x g y ∧
      CvJet ↑(4*c.N+2 : ℕ) (T.softG t) x g y := by
  obtain ⟨r, u, ct, e⟩ := shorten h ht hc softG per_soft t
  obtain ⟨y, -, cx⟩ := exists_cv_mem (x := x) (isCompact_closedBall (0 : X 3) 0.01)
    (by evt [hx]; rwa [Metric.mem_closedBall, dist_zero_right])
  have z := CvJet.xcons (k := ↑(4*c.N+2 : ℕ)) (CvJet.const ct)
    ((CvJet.const (cv_const (a := focus))).add (CvJet.id cx))
  obtain ⟨p, g⟩ := hc.lab h ht z.val (hx.mono fun hx => small hx _)
  have j := CvJet.pull_metric (k := ↑(4*c.N+2 : ℕ))
    (p.lower (by budget c [] [nearLevel])) ((g.clm ER.unpackCLM).lower (by budget c [] [nearLevel]))
  refine ⟨S.softG u, y, ?_, ?_⟩
  · refine ((CvJet.fixed j.reg z.val).comp (x := x) (x₀ := y) z).congr ?_ .rfl
    evt [e]; rw [← e.1]; exact .rfl
  · refine (j.comp (x := x) (x₀ := y) z).congr ?_ .rfl
    evt [e]; rw [← e.2]; exact .rfl

variable {ε : ℝ} (he : 0 < ε)
include he

private theorem ray_close :
    Ev (∀ t, dist (tape 15 (S.G .inner) (S.orbit.ray t))
      (tape 15 (T.G .inner) (T.orbit.ray t)) ≤ ε) := by
  refine Ev.forall_iff.mpr fun t => ?_
  obtain ⟨r, u, ct, e⟩ := shorten h ht hc _ per_ray t
  have cz : Cv (X.cons r focus) (X.cons u focus) := ct.xcons cv_const
  have hx : Ev (X.cons r focus ∈ tube 1) :=
    .all (by intro; rw [tube_mem, rad_cons, len_focus]; norm_num)
  obtain ⟨p, g⟩ := hc.lab h ht cz hx
  have b := (g.clm ER.unpackCLM).lower (show ↑(15 : ℕ) ≤ _ by budget c [] [nearLevel])
  have a := CvJet.fixed b.reg (cz.post p.reg.continuousAt)
  evt [e, a.tape_dist_le b he] with e bound
  rw [← e.1, ← e.2]
  exact bound

private theorem jet_close :
    Ev (∀ t, dist (S.softJet t) (T.softJet t) ≤ ε) := by
  refine Ev.forall_iff.mpr fun t => ?_
  obtain ⟨_, _, a, b⟩ := soft_curve h ht hc t 0 (Ev.all (by norm_num))
  exact a.tape_dist_le b he

private theorem rem_close :
    Ev (∀ t x, ‖x‖ ≤ 0.01 →
      dist (tape 2 (S.softRem t) x) (tape 2 (T.softRem t) x) ≤
      ε * ‖x‖^(3*c.N)) := by
  refine Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  refine softRem_close hx (fun y hy w hw => ?_) he
  obtain ⟨_, _, a, b⟩ := soft_curve h ht hc t y hy
  refine ⟨Ev.and a.uc.ev_nat b.uc.ev_nat, ?_⟩
  replace hw : (w.length : ℕ∞) ≤ ↑(4*c.N+2 : ℕ) := by exact_mod_cast hw
  simpa only [sub_self] using (a.cv w hw).sub (b.cv w hw)

private theorem sky_close :
    Ev (∀ s x, rad x ∈ Icc 0.1 1 →
      dist (tape 1 (S.H s) x) (tape 1 (T.H s) x) ≤ ε) := by
  have ann : PeriodCompact S.L (rad ⁻¹' Icc 0.1 1) :=
    (PeriodCompact.tube h.pos 1).subset (fun _ h => h.2)
      (isClosed_Icc.preimage continuous_rad) (fun _ => by simp [rad])
  refine sides fun s => ann.uniform_tape he (h.geo.horPeriodic s)
    ((ht.and hc.period).mono fun ⟨h, e⟩ => e ▸ h.geo.horPeriodic s) ?_
  intro x _ y hy cx
  have hn := rad_pos.mp (lt_of_lt_of_le (by norm_num) hy.1)
  have ct : Cv (x 0 - 0) (y 0) := by simpa using tendsto_pi_nhds.mp cx 0
  have j := hc.hor h ht s ct cx.xtail hn
  simp only [X.cons_tail] at j
  exact j.lower (by budget c [])

private theorem metric_close {k : ℕ} (hk : k ≤ 2) :
    Ev (∀ s, ∀ x ∈ tube 1, dist (tape k (S.G s) x) (tape k (T.G s) x) ≤ ε) :=
  sides fun s => (PeriodCompact.tube h.pos 1).uniform_tape he (h.geo.periodic s)
    ((ht.and hc.period).mono fun ⟨h, e⟩ => e ▸ h.geo.periodic s)
    (fun x hx y _ cx => (pairCv hc s x y cx hx).lower (by budget c [hk] [farLevel]))
end

-- end internal

/-- High-order convergence implies soft convergence (assuming rates fixed).
Here no Hessian spike is needed: take constant error gauge. -/
public theorem Cvg.soft (hc : Cvg T S) (h : S.Good) (ht : Ev T.Good)
    (hv : Ev (T.v = S.v)) (ε : ℝ) (hε : 0 < ε) :
    Ev (Station.soft ε S T) := /-impl-/ by
  have fr := uniform_time_tape (n := 5) h.pos hε h.frame_periodic
    ((ht.and hc.period).mono fun ⟨h, e⟩ => e ▸ h.frame_periodic)
    (fun t u ct => (hc.slots t u ct).fst.lower (by budget c [] [nearLevel]))
  evt [hv, fr, metric_close h ht hc hε (show 1 ≤ 2 by decide), metric_close h ht hc hε le_rfl,
    sky_close h ht hc hε, jet_close h ht hc hε, ray_close h ht hc hε, rem_close h ht hc hε]
      with hv fr one two sky jet ray rem
  refine ⟨hε.le, hv.symm, fr, one, sky, jet, ray, (fun _ => ε),
    continuous_const, fun _ => hε.le, fun t => ?_, ⟨two, rem⟩⟩
  simp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
