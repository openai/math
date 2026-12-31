module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Valve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Tooling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Cartesian assembly of the macro solver

Estimate the various fields (metric, stress, gauge) used in building
the solver. We use the vacuum operator at `exact` and the operator
at `base` interchangeably up to negligible errors.

First, assemble by two key inputs:

* With `Power` (seam calculation): macro solver up to negligible
  errors, with no exact conditions in the tube (`Power.start`).
* With `Axis` (two interior corrections): the final macro solver
  (`Site.api`, via `Start.ready` and `Ready.finish`).

Then supply the inputs:

* `Site.power`: normal matrix calculus + Leibniz formula for the
  wave operator on a power times a field.
* `Interior.axis`: use two local wave solves on each of two chambers.
  Here we leave open only `Interior` — availability of appropriately
  priced smooth solutions in the neighborhood of the axes. The two
  repairs use, respectively, a Lie variation (`gauge`) and a more
  direct metric wave solve (`stress`).

`Well` fields are controlled at subpower cost on the cylinder, and
twist. `Yarn` fields are their counterparts in chamber coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

section

open Ultra Cyl Render _root_.Filter _root_.Set EAlg
open scoped _root_.ContDiff Topology
open scoped FastInstances FastInstances.Normed

namespace Site

abbrev VP := Pair (V 4)
abbrev GP := Pair (Ten ℝ)

variable (J : Site)

/-- Gauge error to stress, including actuator. -/
def vent (g : Hy Fabric) : Hy (VP → GP) :=
  fun c i => J.B.addCut J.D.d g (c i)

def ein (g : Hy Fabric) : Hy (GP → GP) :=
  fun h i => gravLin g (h i)

/-- At the smooth baseline. -/
def con : Hy (GP → VP) :=
  fun h i => lin J.D.d J.D.base (h i)

/-- At the vacuum metric. -/
def divergence : Hy (GP → VP) :=
  fun f i => divert J.D.exact (f i)

def tube : Hy (Set (V 4)) :=
  House.tube J.D.p J.B.δ

def Traces (c u : Hy VP) : Prop :=
  Ev (∀ i, EqOn (rj1 (c i)) (rj1 (u i)) J.S.edge)

/-- Interior corrections at the smooth baseline. -/
structure Axis : Prop where
  gauge {v : Hy VP} : Well J True v →
    ∃ h : Hy GP, Well J True h ∧ Ash J (ein J.D.base h) ∧
      Ev (∀ i, EqOn (J.con h i) (v i) J.tube)
  stress {f : Hy GP} : Well J True f →
    ∃ h : Hy GP, Well J True h ∧
      Ev (∀ i, EqOn (band J.D.d J.D.base (h i)) (f i) J.tube) ∧
      Ev (∀ i, J.S.Gap (J.con h i))

end Site

open Site

variable {J : Site} {s : Prop} {g : Hy Fabric}
variable {c c' u : Hy VP} {h h' f : Hy GP}

/-! ## Operator lemmas -/

private theorem echoEq {E : Type} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    {v : V 4 → E} (h : Echo p v) : dilate (2 ^ (p : ℤ)) v = v :=
  funext h

namespace Well

theorem add_ein (hh : Well J s h) (hh' : Well J s h') (g : Hy Fabric) :
    Ev (ein g (h+h') = ein g h + ein g h') :=
  filter_all _ => funext fun i => (gravLin_linear g).add ((¡(hh.cd 2)) i) ((¡(hh'.cd 2)) i)

theorem add_div (hh : Well J s h) (hh' : Well J s h') :
    Ev (J.divergence (h+h') = J.divergence h + J.divergence h') :=
  filter_all _ => funext fun i => (divert_linear _).add ((¡(hh.cd 1)) i) ((¡(hh'.cd 1)) i)

theorem add_con (hh : Well J s h) (hh' : Well J s h') :
    Ev (J.con (h+h') = J.con h + J.con h') :=
  filter_all _ => funext fun i => (lin_linear ..).add ((¡(hh.cd 1)) i) ((¡(hh'.cd 1)) i)

theorem add_vent (hc : Well J s c) (hc' : Well J s c') (g : Hy Fabric) :
    Ev (J.vent g (c+c') = J.vent g c + J.vent g c') := by
  filter_upwards [hc.cd 1, hc'.cd 1] with _ hc hc'
  funext i
  simp only [Pi.add_apply, vent, Box.addCut, (cut_linear _ _).add (hc i) (hc' i), map_add]
  exact add_add_add_comm ..

end Well

variable [WeatherAPI]

theorem Site.film (J : Site) : J.D.Film J.low J.D.base :=
  J.raw.report.enlarge J.raw.report.base J.low_ok

theorem Site.exact (J : Site) : J.D.Film J.low J.D.exact :=
  J.raw.report.enlarge J.raw.report.exact J.low_ok

theorem Site.fade (J : Site) : J.D.Fade J.high J.D.base J.D.exact :=
  J.raw.report.fade_negl

namespace Well

theorem gravity (hh : Well J True h) : Well J True (ein J.D.base h) where
  slow i := J.film.gravLin (hh.slow i)
  twists := by
    filter_upwards [hh.cd 2, hh.twists, J.raw.echo_base] with _ hd ht hb
    refine (gravLin_linear J.D.base).twist hd ht fun v => ?_
    unfold scroll
    rw [← gravLin_dilate (by positivity), echoEq hb]
  smooth _ := by
    filter_upwards [hh.smooth trivial, J.raw.cd_base, J.film.good] with _ hd hb hg i
    exact gravLin_isCd hg hb (hd i)

theorem div (hh : Well J False h) : Well J False (J.divergence h) where
  slow i := J.exact.divert (hh.slow i)
  twists := by
    filter_upwards [hh.cd 1, hh.twists, J.raw.echo_exact] with _ hd ht he
    refine (divert_linear J.D.exact).twist hd ht fun v => ?_
    unfold scroll
    rw [← divert_dilate (by positivity), echoEq he]
  smooth := False.elim

theorem constraint (hh : Well J True h) : Well J True (J.con h) where
  slow i := J.film.lin J.film.d (hh.slow i)
  twists := by
    filter_upwards [hh.cd 1, hh.twists, J.raw.echo_base, J.raw.echo_d] with _ hc ht hb hd
    refine (lin_linear J.D.d J.D.base).twist hc ht fun v => ?_
    unfold scroll
    rw [← lin_dilate (by positivity), echoEq hb, echoEq hd]
  smooth _ := by
    filter_upwards [hh.smooth trivial, J.raw.cd_base, J.raw.cd_d, J.film.good] with _ hc hb hd hg i
    exact lin_isCd hg hd hb (hc i)

omit [WeatherAPI] in
private theorem vent_local (hc : Well J s c)
    (hg : J.D.Film J.low g) (he : Ev (Echo J.D.p g)) (hd : s → Ev (IsCd ∞ g)) :
    Well J s (fun i => cut J.D.d g (c i)) := by
  refine ⟨fun i => hg.cut hg.d (hc.slow i), ?_, ?_⟩
  · filter_upwards [hc.cd 1, hc.twists, he, J.raw.echo_d] with _ hc ht he hd
    refine (cut_linear J.D.d g).twist hc ht fun v => ?_
    unfold scroll
    rw [← cut_dilate (by positivity), echoEq hd, echoEq he]
  · intro hs
    filter_upwards [hg.good, J.raw.cd_d, hd hs, hc.smooth hs] with _ hg hd he hc i
    exact cut_isCd hg hd he (hc i)

theorem band_base (hh : Well J True h) :
    Well J True (fun i => band J.D.d J.D.base (h i)) :=
  hh.gravity.add (hh.constraint.vent_local J.film J.raw.echo_base (fun _ => J.raw.cd_base))

omit [WeatherAPI] in
private theorem venting [Sense] (hc : Well J s c)
    (hg : J.D.Film J.low g) (he : Ev (Echo J.D.p g)) (hd : s → Ev (IsCd ∞ g)) :
    Well J s (J.vent g c) := by
  have hcut := hc.vent_local hg he hd
  have ha : Well J s (fun i => J.B.act (c i)) :=
    ⟨fun i => Sense.price J.raw.p_std J.std J.plays J.low_ok (hc.slow i 0),
      filter_all _ => (¡J.plays).twists ¡hc.twists,
      fun _ => J.plays.mono fun hp _ => hp.smooth _⟩
  exact hcut.add ha

variable [Sense]

theorem vent_base (hc : Well J True c) : Well J True (J.vent J.D.base c) :=
  hc.venting J.film J.raw.echo_base (fun _ => J.raw.cd_base)

theorem vent_exact (hc : Well J False c) : Well J False (J.vent J.D.exact c) :=
  hc.venting J.exact J.raw.echo_exact False.elim

theorem cost_T (hc : Well J False c) : Well J False (J.T c) :=
  hc.vent_exact.div

theorem add_T (hc : Well J False c) (hc' : Well J False c') :
    Ev (J.T (c+c') = J.T c + J.T c') := by
  change Ev (J.divergence (J.vent J.D.exact (c+c')) = _)
  exact filter_all _ => (congrArg _ ¡(hc.add_vent hc' J.D.exact)).trans
    ¡(hc.vent_exact.add_div hc'.vent_exact)

end Well

/-! ### Comparing the two metrics -/

namespace Ash

theorem gravity_diff (ha : Ash J (h - h')) (hh : Well J s h') :
    Ash J (ein J.D.base h - ein J.D.exact h') :=
  fun i => J.fade.gravLin (hh.poly i) (ha i)

theorem gravity (ha : Ash J h) : Ash J (ein J.D.base h) := by
  have e : Ash J (h - 0) := ha.congr (.of_forall (sub_zero _).symm)
  refine (e.gravity_diff (Well.zero J False)).congr (.of_forall ?_)
  intro _
  exact sub_eq_self.mpr (funext fun _ => (gravLin_linear _).zero)

theorem constraint (ha : Ash J h) : Ash J (J.con h) := by
  intro i
  have hz := (Well.zero (E := Ten ℝ) J False).poly i
  have a := J.fade.lin (d' := J.D.d) J.fade.right.d (by simpa using! CdNegl.zero _)
    (h := 0) (k := h i) hz (by simpa using! ha i)
  exact (show CdNegl _ _ from a).congr (.of_forall (sub_eq_self.mpr (lin_linear ..).zero))

theorem vent_diff [Sense] (ha : Ash J (c - c')) (hc : Well J s c') :
    Ash J (J.vent J.D.base c - J.vent J.D.exact c') := by
  intro i
  have cut := J.fade.cut (d' := J.D.d) J.fade.right.d (by simpa using! CdNegl.zero _)
    (c' := c i) (hc.poly i) (ha i)
  have act := Sense.price_little J.raw.p_std J.std J.plays J.high_ok (ha i 0)
  refine (CdNegl.add cut act).congr (.of_forall ?_)
  intro _
  simp only [Pi.sub_apply, map_sub, vent, Box.addCut]
  exact (add_sub_add_comm ..).symm

theorem vent_base [Sense] (ha : Ash J c) : Ash J (J.vent J.D.base c) := by
  have e : Ash J (c - 0) := ha.congr (.of_forall (sub_zero _).symm)
  refine (e.vent_diff (Well.zero J False)).congr (.of_forall ?_)
  intro _
  refine sub_eq_self.mpr (funext fun i => ?_)
  simp [vent, Box.addCut, (cut_linear ..).zero]

end Ash

/-! ## Construction -/

namespace Site

/-- Residual stress. -/
def tape (J : Site) : Hy (GP → GP → VP → GP) :=
  fun f h c => ein J.D.base h + J.vent J.D.base c - f

structure Start (J : Site) (f : Hy GP) (u : Hy VP) (h : Hy GP) (c : Hy VP) : Prop where
  metric : Well J True h
  gauge : Well J True c
  ash : Ash J (J.tape f h c)
  traces : J.Traces c u

structure Ready (J : Site) (f : Hy GP) (u : Hy VP) (h : Hy GP) (c : Hy VP) : Prop
    extends Start J f u h c where
  calibrated : Ev (∀ i, EqOn (J.con h i) (c i) J.tube)

variable [Sense]

theorem Start.stress (s : J.Start f u h c) (hf : Well J True f) :
    Well J True (J.tape f h c) :=
  (s.metric.gravity.add s.gauge.vent_base).sub hf

/-- Vacuum solve on conserved stress. -/
theorem physical (hf : Well J False f) (hc : Well J False c)
    (he : Ev (J.T c = J.divergence f)) :
    ∃ h : Hy GP, Well J False h ∧ Ev (ein J.D.exact h + J.vent J.D.exact c = f) := by
  let s : Hy GP := f - J.vent J.D.exact c
  have hs : Well J False s := hf.sub hc.vent_exact
  have hz : Ev (J.divergence s = 0) := by
    filter_upwards [he, hs.add_div hc.vent_exact] with _ he ha
    unfold s at ha
    change J.divergence (J.vent J.D.exact c) = _ at he
    rw [sub_add_cancel, he] at ha
    exact (add_eq_right (b := J.divergence f)).mp ha.symm
  obtain ⟨h, ht, hh, he⟩ := J.solver J.z s hs.twists hs.slow
    (hz.mono fun e => congrFun e)
  exact ⟨h, ⟨hh, ht, False.elim⟩, he.mono fun e => eq_sub_iff_add_eq.mp (funext e)⟩

/-- Start from seam prescription and forcing datum. -/
theorem Power.start [DilationAPI] (p : J.Power)
    (hf : Well J True f) (hu : Well J True u) :
    ∃ (h : Hy GP) (c : Hy VP), J.Start f u h c := by
  obtain ⟨c, c', hc, hc', ac, he, tr⟩ := p.solve hf.forget.div hu
  obtain ⟨h, hh, he⟩ := physical hf.forget hc he
  obtain ⟨h', hh', ah⟩ := hh.smoother
  refine ⟨h', c', hh', hc', ?_, tr⟩
  exact ((ah.symm.gravity_diff hh).diff_add (ac.symm.vent_diff hc)).congr
    (he.mono fun e => congrArg (_ - ·) e)

omit [Sense] in
/-- Add a gauge direction to arrange exact calibration. -/
theorem Start.ready (s : J.Start f u h c) (a : J.Axis) :
    ∃ h' : Hy GP, J.Ready f u h' c := by
  obtain ⟨k, hk, ak, he⟩ := a.gauge (s.gauge.sub s.metric.constraint)
  refine ⟨_, { s with metric := s.metric.add hk, ash := ?_ }, ?_⟩
  · refine (s.ash.add ak).congr ?_
    filter_upwards [s.metric.add_ein hk J.D.base] with _ e
    unfold tape
    rw [e, sub_add_eq_add_sub, add_right_comm]
  · filter_upwards [s.metric.add_con hk, he] with _ add he i x hx
    rw [add, Pi.add_apply, Pi.add_apply, he i hx, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

omit [WeatherAPI] [Sense] in
theorem Axis.negligible (a : J.Axis) (hf : Well J True f) (af : Ash J f) :
    ∃ h : Hy GP, Well J True h ∧ Ash J h ∧
      Ev (∀ i, EqOn (band J.D.d J.D.base (h i)) (f i) J.tube) ∧
      Ev (∀ i, J.S.Gap (J.con h i)) := by
  obtain ⟨r, v, hr, hv, he⟩ := af.factor hf
  obtain ⟨h, hh, hb, hg⟩ := a.stress hv
  have hr' : r ≺[J.low] 1 := fun h => hr (h.mono J.low_high)
  refine ⟨_, hh.smul hr'.bound, Ash.of_factor hh hr, ?_, ?_⟩
  · filter_upwards [he, hb] with _ e b i
    rw [← e, Pi.smul_apply, band, (gravLin_linear _).smul, (lin_linear ..).smul,
      (cut_linear ..).smul, ← smul_add]
    exact fun _ hx => congrArg (r • ·) (b i hx)
  · filter_upwards [hg] with _ g i
    rw [con, Pi.smul_apply, (lin_linear ..).smul]
    intro x hx
    filter_upwards [g i x hx] with y e
    exact (congrArg (r • ·) e).trans (smul_zero r)

/-- Correct the stress; keep calibration. -/
theorem Ready.finish (s : J.Ready f u h c) (a : J.Axis) (hf : Well J True f) :
    ∃ (h' : Hy GP) (c' : Hy VP), J.Ready f u h' c' ∧
      Ev (∀ i, EqOn (J.tape f h' c' i) 0 J.tube) := by
  obtain ⟨k, hk, ak, he, hg⟩ := a.negligible (s.stress hf).neg s.ash.neg
  have hv := hk.constraint
  have eqn : Ev (J.tape f (h+k) (c + J.con k) =
      J.tape f h c + (ein J.D.base k + J.vent J.D.base (J.con k))) := by
    filter_upwards [s.metric.add_ein hk J.D.base, s.gauge.add_vent hv J.D.base] with _ a b
    unfold tape
    rw [a, b, add_add_add_comm, sub_add_eq_add_sub]
  refine ⟨_, _, ⟨⟨s.metric.add hk, s.gauge.add hv, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact (s.ash.add (ak.gravity.add ak.constraint.vent_base)).congr (eqn.mono Eq.symm)
  · filter_upwards [hg, s.traces] with _ hg t i x hx
    refine (rj1_congr ?_).trans (t i hx)
    filter_upwards [hg i x hx] with y hy
    exact add_eq_left.mpr hy
  · filter_upwards [s.metric.add_con hk, s.calibrated] with _ e g i x hx
    rw [e]
    exact congrArg (· + _) (g i hx)
  · filter_upwards [eqn, he, J.plays] with _ e he p i x hx
    rw [e]
    change J.tape f h c i x + J.B.addBand J.D.d J.D.base (k i) x = 0
    rw [Box.addBand_eq, Pi.add_apply, he i hx, p.silent _ hx]
    simp

variable [DilationAPI]

theorem solve (p : J.Power) (a : J.Axis) (hf : Well J True f) (hu : Well J True u) :
    ∃ w : Hy Brickwork, MeetsSlow J.D.K J.D.p J.D.d J.D.base J.B J.S.b J.S.r J.z f u w := by
  obtain ⟨_, _, s⟩ := p.start hf hu
  obtain ⟨_, s⟩ := s.ready a
  obtain ⟨h, c, s, he⟩ := s.finish a hf
  have m := s.metric
  have g := s.gauge
  have t := s.stress hf
  have v := g.sub m.constraint
  refine ⟨⟨h, c - J.con h, c, J.tape f h c⟩, ?_, m.slow, v.slow, g.slow, s.ash⟩
  exact filter_all _ =>
    ⟨¡m.twists, ¡v.twists, ¡g.twists, ¡t.twists,
      ¡(m.smooth trivial), ¡(v.smooth trivial), ¡(g.smooth trivial), ¡(t.smooth trivial),
      fun _ => (add_sub_cancel ..).symm, fun _ => add_sub_cancel .., ¡s.traces,
      fun i _ hx => sub_eq_zero.mpr ((¡s.calibrated) i hx).symm, ¡he⟩

theorem api (hp : ∀ J : Site, J.Power) (ha : ∀ J : Site, J.Axis) : API where
  media D B raw stock solver std plays bucket b r z f u req := by
    let J : Site := ⟨D, B, z, ⟨b, r, req.rim⟩, raw, stock, solver, std, plays, bucket⟩
    have hf : Well J True f := ⟨req.f_slow, req.f_twists, fun _ => req.f_smooth⟩
    have hu : Well J True u := ⟨req.u_slow, req.u_twists, fun _ => req.u_smooth⟩
    obtain ⟨_, hw⟩ := solve (hp J) (ha J) hf hu
    exact meetsSlow_mold J.huge hw

end Site

end

section

open Ultra Cyl _root_.Filter _root_.Set EAlg WJ Desk
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Chamber field calculus -/

structure Priced (J : Site) (s : Prop) (f : Hy (V 4 → E)) : Prop where
  jets (y : Hy (V 4)) : fieldOfView y → AllJetAt J.low 1 f y
  smooth (hs : s) (y : Hy (V 4)) : fieldOfView y → Ev (ContDiffAt ℝ ∞ f y)

/-- A priced coefficient recurring with the station period in chamber time. -/
structure Reel (J : Site) (s : Prop) (f : Hy (V 4 → E)) : Prop extends Priced J s f where
  time : Ev (∀ y, f (y + tx J.D.P 0) = f y)

def Turn (P : ℝ) (z : Circle) (u : Pair E) : Prop :=
  ∀ y i, u i (y + tx P 0) = cscale z (fun j => u j y) i

/-- Analogous to `Well`, for chamber fields. Only care about costs and
smoothness in the field of view. Time recurrence everywhere. -/
structure Yarn (J : Site) (s : Prop) (u : Hy (Pair E)) : Prop where
  price (i : Fin 2) : Priced J s (u i)
  turns : Ev (Turn J.D.P J.z u)

variable {J : Site} {s : Prop} {f : Hy (V 4 → E)} {u : Hy (Pair F)}

theorem Yarn.smooth (h : Yarn J s u) (hs : s) :
    Ev (∀ i y, rad (sp y) ≤ 0.139 → ContDiffAt ℝ ∞ (u i) y) :=
  eventually_all.mpr fun i => ev_forall.mpr fun y => ev_imp.mpr ((h.price i).smooth hs y)

theorem Well.put (hu : Well J s u) (b : Bool) :
    Yarn J s (fun i => u i ∘ putAt b) where
  turns := by
    refine hu.twists.mono fun h y i => ?_
    simp only [Function.comp_apply, Desk.P, putAt_dy]
    exact twists_iff.mp h ..
  price i :=
    ⟨fun _ hy k => (hu.slow i k).put b (hy.mono fun h => h.trans (by norm_num)),
      fun hs _ _ => (hu.smooth hs).mono fun h => ((h i).put le_rfl b).contDiffAt⟩

theorem Yarn.thread (hu : Yarn J s u) (b : Bool) :
    Well J s (fun i => House.thread b (u i)) where
  twists := hu.turns.mono fun h => thread_twists b fun i y _ =>
    (h y i).trans (cscale_eval _ _ i y).symm
  smooth hs := (hu.smooth hs).mono fun h i => IsCd.thread le_rfl b
    (fun y hy => h i y (hy.trans (by norm_num)))
  slow i k := GBound.thread b fun y hy =>
    (hu.price i).jets y (hy.mono fun h => h.trans (by norm_num)) k

namespace Reel

theorem map (hf : Reel J s f) (L : E →L[ℝ] F) :
    Reel J s (fun y => L (f y)) where
  jets y hy := (hf.jets y hy).map L
  smooth hs y hy := (hf.smooth hs y hy).mono fun h => L.contDiff.contDiffAt.comp y h
  time := hf.time.mono fun h y => congrArg _ (h y)

theorem bilinear (hf : Reel J s f) (L : E →L[ℝ] F →L[ℝ] G) (hu : Yarn J s u) :
    Yarn J s (fun i y => L (f y) (u i y)) where
  turns := by
    filter_upwards [hf.time, hu.turns] with _ hf hu y i
    simp only [hf y, hu y i]
    exact map_cscale (L (f y)).toLinearMap ..
  price i := by
    constructor
    · intro y hy
      simpa only [mul_one] using (hf.jets y hy).bilinear L ((hu.price i).jets y hy)
    · intro hs y hy
      filter_upwards [hf.smooth hs y hy, (hu.price i).smooth hs y hy] with _ hf hu
      exact (L.contDiff.contDiffAt.comp y hf).clm_apply hu

theorem mulVec {m n : Type} [Fintype m] [Fintype n]
    {M : Hy (V 4 → Matrix m n ℝ)} {v : Hy (Pair (n → ℝ))}
    (hf : Reel J s M) (hv : Yarn J s v) :
    Yarn J s (fun i y => M y *ᵥ v i y) :=
  hf.bilinear mulVecB hv

end Reel

theorem Reel.smul {r : Hy (V 4 → ℝ)} (h : Reel J s r) (hu : Yarn J s u) :
    Yarn J s (fun i y => r y • u i y) :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hu

/-- Pricing a fixed smooth map near a level-one anchor. -/
theorem Site.nearJets (J : Site) {x y : Hy E} {L : E → F}
    (h : NearStd 1 x y) (hc : Ev (ContDiffAt ℝ ∞ L x)) :
    AllJetAt J.low 1 L y :=
  fun _ => (h.nearJet (.const _) (.const _)
    (hc.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top))).jet.mono_budget J.low_ok

theorem Site.sp_near {y z : Hy (V 4)} (h : J.D.View y z) :
    NearStd 1 (sp z) (sp y) := by
  obtain ⟨_, ht⟩ := h.phase
  simpa [sp_add] using (ht.map_const continuous_sp)

/-! ## The leading normal matrix -/

namespace Normal

open Boiler

def covector (x : V 3) := -(tx 0 x)

def quad (p : V 3 × Ten ℝ) : ℝ :=
  bil (Reduced.psym p.2) (covector p.1) (covector p.1)

/-- Augmented by a penalty away from the rim, for an easy smooth extension. -/
def gap (p : V 3 × Ten ℝ) : ℝ :=
  quad p ^ 2 + Real.smoothTransition (0.124^2 - rad p.1 ^ 2)
    + Real.smoothTransition (rad p.1 ^ 2 - 0.131^2)

def invQuad (p : V 3 × Ten ℝ) : ℝ := quad p / gap p

theorem quad_site (b : Bool) (g : Fabric) (d : Render.VField)
    {y : V 4} (hy : rad (sp y) ≤ 0.1385) :
    quad (sp y, outU b g y) =
      bil (Cof b g d y).a (covector (sp y)) (covector (sp y)) := by
  rw [quad, Cof_a, aof_apply b g hy]

variable {p : V 3 × Ten ℝ}

theorem quad_cd (hp : Reduced.Good p.2) :
    ContDiffAt ℝ ∞ quad p :=
  (Reduced.psym_cd contDiffAt_id.snd hp).bil
    ((contDiffAt_const.tx contDiffAt_id.fst).neg)
    ((contDiffAt_const.tx contDiffAt_id.fst).neg)

theorem gap_cd (hp : Reduced.Good p.2) :
    ContDiffAt ℝ ∞ gap p := by
  have r : ContDiffAt ℝ ∞ (fun p : V 3 × Ten ℝ => rad p.1 ^ 2) p :=
    contDiff_sq_rad.comp_contDiffAt p contDiffAt_id.fst
  exact (((quad_cd hp).pow 2).add
    (Real.smoothTransition.contDiff.comp_contDiffAt p (contDiffAt_const.sub r))).add
    (Real.smoothTransition.contDiff.comp_contDiffAt p (r.sub contDiffAt_const))

theorem gap_pos (hp : rad p.1 ∈ Icc 0.124 0.131 → quad p ≠ 0) :
    0 < gap p := by
  have n (r : ℝ) := Real.smoothTransition.nonneg r
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (add_nonneg (sq_nonneg _) (n _)) (n _)) ?_
  rw [Ne, eq_comm, add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (n _)) (n _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (n _), sq_eq_zero_iff,
    Real.smoothTransition.zero_iff_nonpos, Real.smoothTransition.zero_iff_nonpos,
    sub_nonpos, sub_nonpos, sq_le_sq₀ (by norm_num) (rad_nonneg _),
    sq_le_sq₀ (rad_nonneg _) (by norm_num)]
  exact fun ⟨⟨e, l⟩, r⟩ => hp ⟨l, r⟩ e

theorem invQuad_ok (hp : gap p ≠ 0) (hl : rad p.1 ∈ Icc 0.124 0.131) :
    quad p * invQuad p = 1 := by
  rw [invQuad, ← mul_div_assoc, div_eq_one_iff_eq hp, gap,
    Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ (by norm_num) hl.1 _)),
    Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ (rad_nonneg _) hl.2 _)),
    sq, add_zero, add_zero]

theorem gap_raw {p k : ℕ} {g : Fabric} (h : BaseHyp k p g) (b : Bool) {y : V 4}
    (hy : rad (sp y) ≤ 0.139) : gap (sp y, outU b g y) ≠ 0 := by
  have hs := h.slice b y hy
  refine (gap_pos fun hc => ?_).ne'
  have ht := h.inward b y
    ⟨le_trans (by norm_num) hc.1, hc.2.trans (by norm_num)⟩
  rw [quad, Reduced.psym_decode, decode_outU hs, smul_bil]
  exact mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hs.inv_neg.ne))
    (hs.temporal_iff.mp ht).1.ne

def scale (b : Bool) (g : Fabric) (y : V 4) := invQuad (sp y, outU b g y)

variable (J : Site) [WeatherAPI] (b : Bool)

theorem price {y : Hy (V 4)} (hy : fieldOfView y) :
    AllJetAt J.low 1 (scale b J.D.exact) y ∧ Ev (gap (sp y, outU b J.D.exact y) ≠ 0) := by
  obtain ⟨z, hv⟩ := J.raw.report.view hy
  have hs := Site.sp_near hv
  have hn := hs.prod (J.exact.U hv b)
  have hg : Ev (Reduced.Good (sp z, outU b J.D.raw z).2) :=
    filter_all _ => good_outU ((¡J.raw.slice_raw) b z ¡hv.hz)
  have hp : Ev (gap (sp z, outU b J.D.raw z) ≠ 0) :=
    filter_all _ => gap_raw (¡(J.stock 0)).toBaseHyp b ¡hv.hz
  have jet : AllJetAt J.low 1 sp y :=
    AllJetAt.of_clm (L := spCLM _) (.const _) (hs.bound_norm.mono J.low_ok)
  exact ⟨(jet.prodMk (J.exact.outU b hy)).comp_left
      (J.nearJets (L := invQuad) hn (filter_all _ => (quad_cd ¡hg).div (gap_cd ¡hg) ¡hp)),
    hn.ev (p := fun p => gap p ≠ 0) (.const _) (filter_all _ =>
      (gap_cd ¡hg).continuousAt.eventually_ne ¡hp)⟩

theorem reel : Reel J False (scale b J.D.exact) where
  jets _ hy := (price J b hy).1
  smooth := False.elim
  time := J.raw.echo_exact.mono fun h y => by simp [scale, sp_add, Desk.P, outU_echo b h]

def OK (b : Bool) (g : Fabric) : Prop :=
  ∀ y : V 4, rad (sp y) ∈ Icc 0.124 0.131 →
    quad (sp y, outU b g y) * scale b g y = 1

theorem ok : Ev (OK b J.D.exact) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hp := (price J b (hy.mono fun h => h.2.trans (by norm_num))).2
  exact filter_all _ => invQuad_ok ¡hp ¡hy

end Normal

section
open Oven.Normal Site Boiler

def factor (n : ℕ) : ℝ := -((n+2 : ℝ)*(n+1 : ℝ))

def Cancels (b : Bool) (g : Fabric) (n : ℕ) (w q : VP) : Prop :=
  ∀ i (y : V 4), rad (sp y) ∈ Icc 0.124 0.131 →
    (factor n * quad (sp y, outU b g y)) • lensCov (putAt b) (w i) y =
      matrixQ b g y *ᵥ q i (putAt b y)

variable [WeatherAPI]

theorem Site.reel_Q [Valve] (J : Site) (b : Bool) :
    Reel J False (matrixQ b J.D.exact) where
  jets _ hy := (Valve.Q_all J.raw J.low_ok J.exact.near J.exact.cost b hy).1
  smooth := False.elim
  time := J.raw.echo_exact.mono (Valve.Q_shift b)

theorem Site.reel_Xinv (J : Site) (b : Bool) :
    Reel J False (fun y => (lensX (putAt b) y)⁻¹) where
  jets _ hy := (WeatherAPI.frame.Xinv b hy).mono_budget J.low_ok
  smooth := False.elim
  time := .of_forall fun _ => congrArg _ (outX_shift ..)

theorem cancel [Valve] (b : Bool) (n : ℕ)
    {q : Hy VP} (hq : Well J False q) :
    ∃ w : Hy VP, Well J False w ∧ Ev (Cancels b J.D.exact n w q) := by
  have hp := (J.reel_Q b).mulVec (hq.put b)
  have ht := ((J.reel_Xinv b).map transposeL).mulVec hp
  have hl := ((Normal.reel J b).smul ht).thread b
  refine ⟨_, hl.smul (.const (factor n)⁻¹), ?_⟩
  filter_upwards [Normal.ok J b] with _ h i y hy
  have hy' := hy.2.trans (by norm_num : (0.131 : ℝ) ≤ 0.1381)
  simp only [lensCov, Pi.smul_apply, thread_apply _ _ hy',
    Function.comp_apply, transposeL_apply]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.transpose_nonsing_inv,
    mv_inv (by rw [Matrix.det_transpose]; exact outX_det _ _)]
  have hn : factor n ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [smul_smul, smul_smul, mul_right_comm _ _ (factor n)⁻¹,
    mul_inv_cancel₀ hn, one_mul, h y hy, one_smul]

end

/-! ## Wave on a power -/

private def double (g : V 4) (v : V 4) : Jet2 (V 4) :=
  (0, fun i j => (2 * g i * g j) • v)

private theorem double_resid (L : LC (Fin 4) ℝ) (g v : V 4) :
    L.resid (double g v) = (-2 * bil L.a g g) • v := by
  have lo : L.lower 0 = 0 := by simp [LC.lower]
  simp only [LC.resid, double, lo, add_zero, neg_mul, neg_smul, neg_inj]
  simp only [boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

section
open Stab.Laser
variable {e : V 4 → ℝ} {v : V 4 → V 4} {y : V 4}

private theorem wave_double (P : V 4 → LC (Fin 4) ℝ)
    (he : ContDiffAt ℝ 2 e y) (hv : ContDiffAt ℝ 2 v y) :
    wc P (e • (e • v)) y =
      (-2 * bil (P y).a (grad e y) (grad e y)) • v y +
      e y • ((2 : ℝ) • wc P (e • v) y - e y • wc P v y) := by
  have hj : j1 (e • v) y = (jcomm (j2 e y) (j1 v y) + e y • j2 v y).1 :=
    congrArg Prod.fst (Stab.Laser.j2_smul he hv)
  have id : jcomm (j2 e y) (j1 (e • v) y) =
      double (grad e y) (v y) + e y • jcomm (j2 e y) (j1 v y) := by
    rw [hj]
    refine Prod.ext (Prod.ext (by simp [jcomm, double]) ?_) ?_
    · funext i k
      simp [jcomm, double, j2, j1]
      ring
    · funext i j k
      simp [jcomm, double, j2, j1]
      ring
  rw [wc_smul P he (he.smul hv), id, LC.resid_add, LC.resid_smul, double_resid,
    wc_smul P he hv]
  rw [two_smul, add_assoc, ← smul_add]
  congr 2
  abel

private theorem wave_power (P : V 4 → LC (Fin 4) ℝ)
    (he : ContDiffAt ℝ 2 e y) (hv : ContDiffAt ℝ 2 v y) (n : ℕ) :
    wc P (e ^ (n+2) • v) y =
      e y ^ n • ((factor n * bil (P y).a (grad e y) (grad e y)) • v y) +
      e y ^ (n+1) •
        (((n : ℝ)+2) • wc P (e • v) y - ((n : ℝ)+1) • (e y • wc P v y)) := by
  induction n generalizing v with
  | zero =>
    rw [zero_add, pow_two, mul_smul, wave_double P he hv]
    norm_num [factor]
  | succ n ih =>
    rw [pow_succ e, mul_smul, ih (he.smul hv), wave_double P he hv]
    rw [show (e • v) y = e y • v y from rfl]
    funext i
    simp only [factor, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_succ]
    ring

end

private theorem Rim.gradient (S : Rim) (y : V 4) :
    grad S.height y = Normal.covector (sp y) := by
  let F := fun w : V 3 => rad w ^ 2
  have hd : DifferentiableAt ℝ F (sp y) :=
    contDiff_sq_rad.differentiable (by decide : (1 : ℕ∞ω) ≠ 0) _
  have h :=
    (((hd.hasFDerivAt.comp y (spCLM 3).hasFDerivAt).const_sub (S.r^2)).mul_const (2:ℝ)⁻¹).fderiv
  funext i
  unfold grad pd height
  simp_rw [div_eq_mul_inv]
  erw [h]
  cases i using Fin.cases <;>
    simp [Normal.covector, F, spCLM_apply,
      fderiv_sq_rad, sp_single_zero, sp_single_succ]

/-! ## Applying on the belt -/

section
open Render (VField divert)
open Stab.Laser Oven.Normal Boiler Site

private theorem belt_local {B : Box} {p : ℕ} (hp : B.Playing p)
    {b : Bool} {y : V 4} (hy : rad (sp y) ∈ Icc 0.124 0.131)
    (d : VField) (g : Fabric) (c : VField) :
    divert g (B.addCut d g c) (putAt b y) =
      divert g (cut d g c) (putAt b y) := by
  have far (b' : Bool) : putAt b y ∉ zone b' 0.115 := by
    rcases show b' = b ∨ b' = !b by cases b <;> cases b' <;> decide with e | e
    · rw [e, putAt_mem_zone]
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hy.1)
    · rw [e, zone_other (by constructor <;> norm_num)]
      exact not_le.mpr (lt_of_le_of_lt hy.2 (by norm_num))
  have near : ∀ᶠ x in 𝓝 (putAt b y), ∀ b', x ∉ zone b' 0.115 := eventually_all.mpr fun b' =>
    ((isOpen_diff_zone b' _).eventually_mem ⟨putAt_ne b y, far b'⟩).mono fun _ h => h.2
  refine Render.divert_congr (.refl ..) ?_
  filter_upwards [near] with x hx
  refine add_eq_left.mpr (by_contradiction fun h => ?_)
  obtain ⟨b', z, hz, rfl⟩ := mem_iUnion.mp (hp.supp c h)
  exact hx b' (putAt_mem_zone.mpr hz.2)

variable (S : Rim) [Valve]
variable {B : Box} {p : ℕ} {d : VField} {g : Fabric} {y : V 4} {w : VP}

private theorem belt_map
    (hy : rad (sp y) ∈ Icc 0.124 0.131)
    (hg : Good g) (hs : outSlice g) (hc : IsCd 2 g)
    (hd : IsCd 1 d) (hp : B.Playing p)
    (k : ℕ) (i : Fin 2) (hw : IsCd 2 (S.raise k w i)) :
    matrixQ S.b g y *ᵥ divert g (B.addCut d g (S.raise k w i)) (putAt S.b y) =
      wc (Cof S.b g d) (S.height^k • lensCov (putAt S.b) (w i)) y := by
  rw [belt_local hp hy, Valve.map hg hs hc hd hw S.b (hy.2.trans (by norm_num))]
  refine wc_congr (P := Cof S.b g d) rfl ?_
  have hr := (continuous_rad.comp continuous_sp).continuousAt (x := y)
  filter_upwards [hr.eventually (gt_mem_nhds
    (lt_of_le_of_lt hy.2 (by norm_num : (0.131:ℝ) < 0.1381)))] with z hz
  unfold lensCov Rim.raise
  rw [S.edgeFn_eq (le_of_lt hz), Matrix.mulVec_smul]
  rfl

omit [Valve] in
theorem mv_inj {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A.det ≠ 0) : Function.Injective A.mulVec :=
  (show Function.LeftInverse (A⁻¹).mulVec A.mulVec from inv_mv h).injective

theorem Site.power (J : Site) [WeatherAPI] [Sense] : J.Power where
  cost := Well.cost_T
  add := Well.add_T
  lead n q hq := by
    obtain ⟨w, hw, he⟩ := cancel J.S.b n hq
    refine ⟨w, hw, ?_⟩
    filter_upwards [he, J.plays, J.exact.good, J.exact.slice, J.raw.cd_exact 2, J.raw.cd_d,
      (hw.raise 0).cd 2, (hw.raise 1).cd 2, (hw.raise (n+2)).cd 2]
      with _ he hp hg hs hc hd h0 h1 h2 i x hx
    obtain ⟨y, hy : rad (sp y) ∈ Icc 0.124 0.131, rfl⟩ := hx
    have map := belt_map J.S (w := w) hy hg hs hc (hd.of_le (by decide)) hp
    have a := map 0 i (h0 i)
    have b := map 1 i (h1 i)
    rw [Rim.raise_zero, pow_zero, one_smul] at a
    rw [pow_one] at b
    rw [Rim.raise_zero] at h0
    have hv := contDiffAt_outCov (by decide) ((h0 i).contDiffAt (putAt_ne J.S.b y))
    have ht := J.S.cd_height.contDiffAt (x := y)
    have hz := J.S.edgeFn_eq (hy.2.trans (by norm_num))
    have nd := Valve.Q_det (hs J.S.b y (hy.2.trans (by norm_num)))
    apply mv_inj nd
    rw [Site.T, map _ i (h2 i),
      wave_power _ (ht.of_le (by decide)) hv, Rim.gradient,
      ← quad_site _ _ _ (hy.2.trans (by norm_num)),
      he i y hy, ← a, ← b]
    simp only [Pi.add_apply, Rim.raise, hz, Site.tail, Site.T, Pi.sub_apply, Pi.smul_apply,
      pow_one, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]

end

end

open Ultra Cyl _root_.Filter _root_.Set EAlg WJ Site Boiler
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Two-axis repair -/

variable {E : Type}

/-- Region where a local solve needs to be exact. -/
def Cell (P : ℝ) (y : V 4) : Prop :=
  rad (sp y) ≤ 0.001 ∧ y 0 ∈ Icc 0.01 (P - 0.01)

def Inside [Zero E] (u : Pair E) : Prop :=
  ∀ y, 0.10 < rad (sp y) → ∀ i, u i y = 0

/-- Chamber solve with exactness on the cell only. -/
def Local (J : Site) {I : Type} [Fintype I] (P : Hy (V 4 → LC I ℝ)) : Prop :=
  ∀ f : Hy (Pair (I → ℝ)), Yarn J True f →
    ∃ u : Hy (Pair (I → ℝ)), Yarn J True u ∧ Ev (Inside u) ∧
      Ev (∀ i, ContDiff ℝ ∞ (u i)) ∧
      Ev (∀ y, Cell J.D.P y → ∀ i, (P y).resid (j2 (u i) y) = f i y)

structure Interior (J : Site) : Prop where
  metric (b : Bool) : Local J (Pof b J.D.base J.D.d)
  gauge (b : Bool) : Local J (Xof b J.D.base J.D.d)

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tube_eq {p : ℕ} {z : Circle} {u v : Pair E} {δ : ℝ}
    (hd : δ ≤ 0.001) (hu : Twists p z u) (hv : Twists p z v)
    (he : ∀ b y, Cell (shift p) y → ∀ i, u i (putAt b y) = v i (putAt b y)) :
    ∀ i, EqOn (u i) (v i) (House.tube p δ) := by
  rintro i _ ⟨b, y, m, rfl, hr, ht⟩
  let a := shift (m * p)
  let y' := y - tx a 0
  have h : Cell (shift p) y' := by
    constructor
    · simpa [y', sp_sub] using hr.trans hd
    · simpa [y', a, shift_mul] using ht
  rw [show y = y' + tx (shift (m*p)) 0 from (sub_add_cancel ..).symm, putAt_dy]
  change recenter (m*p) (u i) _ = recenter (m*p) (v i) _
  rw [hu.int_mul m i, hv.int_mul m i, cscale_eval, cscale_eval, funext (he b y' h)]

variable {J : Site} {u v : Hy (Pair E)}

theorem Well.tube (hu : Well J True u) (hv : Well J True v)
    (he : Ev (∀ b y, Cell J.D.P y → ∀ i, u i (putAt b y) = v i (putAt b y))) :
    Ev (∀ i, EqOn (u i) (v i) J.tube) :=
  filter_all _ => tube_eq (¡J.plays).small ¡hu.twists ¡hv.twists ¡he

end

/-- One chamber contribution to the global metric. -/
def stroke (g : Fabric) (b : Bool) (v : GP) : GP :=
  fun i => thread b (fun y => (outL b g y)⁻¹ *ᵥ v i y)

def paint (g : Fabric) (v : Bool → GP) : GP :=
  stroke g false (v false) + stroke g true (v true)

section

variable {v : Bool → GP}

private theorem stroke_support (g : Fabric) (b : Bool) {w : GP} (hw : Inside w) (i) :
    Function.support (stroke g b w i) ⊆ zone b 0.11 := by
  intro x hx
  have hn : threadCut b x ≠ 0 := fun h => hx (by rw [stroke, thread, h, zero_smul])
  obtain ⟨y, _, rfl⟩ := threadCut_support b hn
  refine putAt_mem_zone.mpr (le_of_not_gt fun hy => hx ?_)
  rw [stroke, thread, getAt_putAt,
    hw y (lt_trans (by norm_num) hy), Matrix.mulVec_zero, smul_zero]

theorem paint_apply (g : Fabric) (hv : ∀ b, Inside (v b))
    (b : Bool) {y : V 4} (hy : rad (sp y) ≤ 0.132) (i) :
    paint g v i (putAt b y) = (outL b g y)⁻¹ *ᵥ v b i y := by
  have s : paint g v = stroke g b (v b) + stroke g (!b) (v (!b)) := by
    cases b
    · rfl
    · exact add_comm ..
  rw [s, Pi.add_apply, Pi.add_apply]
  have h : putAt b y ∉ zone (!b) 0.11 := by
    rw [zone_other (by constructor <;> norm_num)]
    exact not_le.mpr (lt_of_le_of_lt hy (by norm_num))
  have e := mt (stroke_support g (!b) (hv (!b)) i (a := putAt b y)) h
  rw [Function.notMem_support] at e
  rw [e, add_zero, stroke, thread_apply _ _ (hy.trans (by norm_num))]

theorem paint_near {g : Fabric} (hg : outSlice g) (hv : ∀ b, Inside (v b))
    (b : Bool) {y : V 4} (hy : rad (sp y) ≤ 0.130) (i) :
    (fun z => outL b g z *ᵥ paint g v i (putAt b z)) =ᶠ[𝓝 y] v b i := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds (lt_of_le_of_lt hy (by norm_num : (0.130:ℝ) < 0.132)))] with z hz
  rw [paint_apply g hv b hz, mv_inv (outL_det (hg b z (le_trans hz (by norm_num))))]

theorem paint_lin_gap (d : Render.VField) (g : Fabric) (hv : ∀ b, Inside (v b)) (S : Rim) (i) :
    S.Gap (lin d g (paint g v i)) := by
  rintro _ ⟨y, hy : rad (sp y) = S.r, rfl⟩
  have hw : paint g v i =ᶠ[𝓝 (putAt S.b y)] 0 := by
    have h : Icc 0.11 0.132 ∈ 𝓝 (rad (sp y)) := Icc_mem_nhds
      (lt_of_lt_of_le (by norm_num) (S.bounds.1.trans hy.ge))
      (lt_of_le_of_lt (hy.le.trans S.bounds.2) (by norm_num))
    apply Eventually.filter_mono ((isOpenMap_putAt S.b).nhds_le y)
    rw [eventually_map]
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt h] with z hz
    rw [paint_apply g hv S.b hz.2, hv S.b z (lt_of_lt_of_le (by norm_num) hz.1),
      Matrix.mulVec_zero]
    rfl
  filter_upwards [hw.eventuallyEq_nhds] with x hx
  rw [lin_congr (.refl ..) (.refl ..) hx, (lin_linear ..).zero]

end

theorem paint_well {J : Site} {s : Prop} {g : Hy Fabric}
    (hg : J.D.Film J.low g) (he : Ev (Echo J.D.p g)) (hd : s → Ev (IsCd ∞ g))
    {v : Hy (Bool → GP)} (hv : ∀ b : Bool, Yarn J s (v b)) :
    Well J s (paint g v) := by
  have step (b : Bool) : Well J s (stroke g b (v b)) := by
    have h : Reel J s (fun y => (outL b g y)⁻¹) := by
      refine ⟨⟨fun _ => hg.Linv b, ?_⟩, ?_⟩
      · intro hs y hy
        filter_upwards [hg.slice, hd hs, hy] with _ h hd hy
        exact (contDiffAt_outL le_rfl (h b y hy) (hd.contDiffAt (putAt_ne b y))).matrix_inv
          (outL_det (h b y hy))
      · exact he.mono fun h y => congrArg _ (outL_echo b h y)
    exact (h.mulVec (hv b)).thread b
  exact (step false).add (step true)

section

variable [WeatherAPI]

theorem Site.reel_M (J : Site) (b : Bool) : Reel J True (outM b J.D.base) where
  jets _ := J.film.M b
  time := J.raw.echo_base.mono (outM_echo b)
  smooth _ y hy := filter_all _ =>
    contDiffAt_outM le_rfl ((¡J.film.slice) b y ¡hy)
      ((¡J.raw.cd_base).contDiffAt (putAt_ne b y))

variable [CovAPI]

theorem Interior.stress {J : Site} (h : Interior J)
    {f : Hy GP} (hf : Well J True f) :
    ∃ h : Hy GP, Well J True h ∧
      Ev (∀ i, EqOn (band J.D.d J.D.base (h i)) (f i) J.tube) ∧
      Ev (∀ i, J.S.Gap (J.con h i)) := by
  choose v hv vs _ eqn using fun b => h.metric b _ ((J.reel_M b).mulVec (hf.put b))
  have hw := paint_well J.film J.raw.echo_base (fun _ => J.raw.cd_base)
    (v := fun b => v b) hv
  have hi : Ev (∀ b, Inside (v b)) := eventually_all.mpr vs
  refine ⟨_, hw, hw.band_base.tube hf ?_,
    hi.mono fun hi i => paint_lin_gap _ _ hi J.S i⟩
  filter_upwards [hi, eventually_all.mpr eqn, hw.cd 2,
    J.film.slice, J.raw.cd_base, J.raw.cd_d] with _ hi he wh hs hg hd b y hy i
  have ne := putAt_ne b y
  have sl := hs b y (hy.1.trans (by norm_num))
  apply mv_inj (outM_det sl)
  rw [← out_band sl ((hg.contDiffAt ne).of_le (by decide))
    ((hd.contDiffAt ne).of_le (by decide)) ((wh i).contDiffAt ne),
    j2_congr (paint_near hs hi b (hy.1.trans (by norm_num)) i),
    ← Pof_apply b _ _ (hy.1.trans (by norm_num))]
  exact he b y hy i

end

/-! ### The gauge correction

A Lie variation solving the constraint equation in the tube is a
physical homogeneous solution, up to negligible errors caused by
the smooth metric not being exactly vacuum. To see this last part,
we build Lie variations of both metrics together and apply the
Ward identity in the chambers at the vacuum metric.
-/

namespace Shift

open EAlg.Reduced
open Render (VField grav)

/-- Only the fixed gradient of sigma is used from the parameter block. -/
def param : Param := (0, (tx 2 0, 0), 0, 0)

def liftJet (u : Jet1 (Ten ℝ)) : Jet1 (V 4) →L[ℝ] Ten ℝ :=
  Reduced.J (param, u)

theorem liftJet_cd : ContDiff ℝ ∞ liftJet :=
  contDiff_iff_contDiffAt.mpr fun _ => J_cd (contDiffAt_const.prodMk contDiffAt_id)

theorem liftJet_eq (b : Bool) (g : Fabric) (d : VField) (y u) :
    liftJet u = Reduced.J (calParam b g d y, u) := by
  apply J_congr
  rw [calParam, outParam_eq]; rfl

/-- Chamber Lie variation in the reduced metric variable. -/
def act (g : Fabric) (w : Bool → VP) (b : Bool) : GP :=
  fun i y => liftJet (j1 (outU b g) y) (j1 (w b i) y)

def move (g : Fabric) (w : Bool → VP) := paint g (act g w)

def source (g : Fabric) (b : Bool) (v : VP) : VP :=
  fun i y => (normX (outU b g y))⁻¹ *ᵥ lensCov (putAt b) (v i) y

section

variable {w : Bool → VP} {g : Fabric} {b : Bool} {y : V 4}

theorem inside (hw : ∀ b, Inside (w b)) (g) (b) : Inside (act g w b) := by
  intro y hy i
  have hz : w b i =ᶠ[𝓝 y] 0 :=
    ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds hy)).mono fun z h => hw b z h i
  rw [act, j1_congr hz, Stab.Laser.j1_zero, map_zero]

theorem outside (g) (hw : ∀ b, Inside (w b))
    {x : V 4} (hx : ¬∃ b, x ∈ zone b 0.11) (i) :
    move g w i x = 0 := by
  have hs (b) : stroke g b (act g w b) i x = 0 :=
    by_contradiction fun h => hx ⟨b, stroke_support g b (inside hw g b) i h⟩
  exact (congrArg₂ _ (hs false) (hs true)).trans (add_zero _)

private theorem radius (hy : rad (sp y) ≤ 0.11) :
    ∀ᶠ z in 𝓝 y, rad (sp z) ≤ 0.139 :=
  (continuous_rad.comp continuous_sp).continuousAt
    (ge_mem_nhds (lt_of_le_of_lt hy (by norm_num)))

variable [CovAPI]

/-- Lie variation at a vacuum metric solves the linearized equations. -/
theorem ward [GeometryAPI] (hg : IsCd 4 g) (hs : outSlice g) (he : grav g = 0)
    (hw : ∀ b, Inside (w b)) (hc : ∀ b i, ContDiff ℝ ∞ (w b i))
    (hh : ∀ i, IsCd 2 (move g w i)) :
    ∀ i, Render.gravLin g (move g w i) = 0 := by
  intro i; funext x
  rw [Pi.zero_apply]
  by_cases h : ∃ b, x ∈ zone b 0.11
  case neg =>
    obtain rfl | ne := eq_or_ne x 0
    · simp
    have hn : move g w i =ᶠ[𝓝 x] 0 := by
      have ho (b) := (isOpen_diff_zone b 0.11).eventually_mem
        (show x ∈ _ from ⟨ne, fun hb => h ⟨b, hb⟩⟩)
      filter_upwards [eventually_all.mpr ho] with z hz
      exact outside g hw (not_exists.mpr fun b => (hz b).2) i
    rw [Render.gravLin_congr (.refl ..) hn, (Render.gravLin_linear _).zero, Pi.zero_apply]
  obtain ⟨b, y, hy : rad (sp y) ≤ 0.11, rfl⟩ := h
  have s := hs b y (hy.trans (by norm_num))
  have ne := putAt_ne b y
  have cd := hg.contDiffAt ne
  apply mv_inj (stressMat_det (outX_det b y))
  rw [out_gravLin s (cd.of_le (by decide)) ((hh i).contDiffAt ne), Matrix.mulVec_zero]
  have vacuum : ∀ᶠ z in 𝓝 y,
      EAlg.ein 0 (j2 (fun z => phys (sigma z) (outU b g z)) z) = 0 := by
    filter_upwards [radius hy] with z hz
    rw [← out_grav (hs b z hz) ((hg.contDiffAt (putAt_ne b z)).of_le (by decide)),
      he, Pi.zero_apply, Matrix.mulVec_zero]
  have p := phys_cd ((contDiff_sigma.of_le (by decide)).contDiffAt)
    (contDiffAt_outU (by decide) s cd)
  refine Eq.trans ?_ (fderiv_ein_lie p (((hc b i).of_le (by decide)).contDiffAt)
    ((good_outU s).phys_det _) vacuum)
  refine congrArg _ (j2_congr ?_)
  filter_upwards [radius hy, paint_near hs (inside hw g) b (hy.trans (by norm_num)) i]
    with z hz h
  have u := contDiffAt_outU (by decide) (hs b z hz) (hg.contDiffAt (putAt_ne b z))
  rw [move, h]
  exact J_phys (u.differentiableAt (by decide))
    (contDiff_sigma.differentiable (by decide) z) (grad_sigma z).symm _

/-- Exact gauge expression where the wave equation holds. -/
theorem solves [ReducedAPI] (hg : IsCd ∞ g) (hs : outSlice g) (hgood : Cyl.Good g)
    {d : VField} (hd : IsCd ∞ d)
    (hw : ∀ b, Inside (w b)) (hc : ∀ b i, ContDiff ℝ ∞ (w b i))
    (hh : ∀ i, IsCd 1 (move g w i))
    (hy : rad (sp y) ≤ 0.11) {v : VP} {i}
    (eqn : (Xof b g d y).resid (j2 (w b i) y) = source g b v i y) :
    lin d g (move g w i) (putAt b y) = v i (putAt b y) := by
  have s := hs b y (hy.trans (by norm_num))
  have ne := putAt_ne b y
  have cd := hg.contDiffAt ne
  have hs' : ContDiffAt ℝ 1 (outS b d (-gau d g)) y :=
    contDiffAt_outS (by decide) ((hd.contDiffAt ne).of_le (by decide))
      (((gau_isCd hgood hd hg).contDiffAt ne).neg.of_le (by decide))
  let p := calParam b g d
  have hz : constraint p (outU b g) =ᶠ[𝓝 y] 0 := by
    filter_upwards [radius hy] with z hr
    exact out_C_zero (hs b z hr) ((hg.contDiffAt (putAt_ne b z)).of_le (by decide)) d _
  have h := CJ (p := p) (.refl ..) hs' ((contDiff_sigma.of_le (by decide)).contDiffAt)
    (contDiffAt_outU (by decide) s (cd.of_le (by decide))) (good_outU s)
    (((hc b i).of_le (by decide)).contDiffAt)
  rw [Xof_apply b g d (hy.trans (by norm_num))] at eqn
  rw [hz.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply, add_zero,
    eqn, source, mv_inv (good_outU s).normX_det] at h
  apply mv_inj (show (lensX (putAt b) y)ᵀ.det ≠ 0 by
    rw [Matrix.det_transpose]; exact outX_det b y)
  refine (out_dC s (cd.of_le (by decide)) d (-gau d g) (grav g)
    ((hh i).contDiffAt ne)).symm.trans (Eq.trans ?_ h)
  refine congrArg _ (congrArg (Prod.mk 0) (j1_congr ?_))
  refine (paint_near hs (inside hw g) b (hy.trans (by norm_num)) i).trans ?_
  exact .of_forall fun z => by rw [act, liftJet_eq b g d z]

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem j1_turn {P : ℝ} {z : Circle} {u : Pair E} (hu : Turn P z u)
    (hc : ∀ i, ContDiff ℝ ∞ (u i)) :
    Turn P z (fun i => j1 (u i)) := by
  intro y i
  have tr (x) : u i (x + tx P 0) = cscale z u i x := (hu x i).trans (cscale_eval ..).symm
  have d (j) := ((hc j).differentiable (by decide)) y
  dsimp only
  rw [j1_translate tr, cscale_apply, cscale_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    j1_add ((d _).const_smul _) ((d _).const_smul _), j1_smul, j1_smul]

private theorem j1_cd {f : V 4 → E} {y : V 4}
    (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (j1 f) y :=
  (tendsCAt_j1 (l := pure ()) h.tendsCAt).contDiffAt

private theorem j1_price {B : Budget} {f : Hy (V 4 → E)} {y : Hy (V 4)}
    (h : AllJetAt B 1 f y) : AllJetAt B 1 (j1 f) y :=
  h.prodMk (.pi fun i => h.pd i)

end

open Desk

structure WellShift (J : Site) (w : Hy (Bool → VP)) : Prop where
  yarn (b : Bool) : Yarn J True (w b)
  smooth : Ev (∀ b i, ContDiff ℝ ∞ (w b i))
  within : Ev (∀ b, Inside (w b))

variable {J : Site} {w : Hy (Bool → VP)}

theorem price_act (hw : WellShift J w) {g : Hy Fabric} {s : Prop}
    (hg : J.D.Film (Budget.level 1) g) (he : Ev (Echo J.D.p g))
    (hc : s → Ev (IsCd ∞ g)) (b : Bool) :
    Yarn J s (act g w b) where
  turns := by
    filter_upwards [hw.smooth, (hw.yarn b).turns, he] with _ h t he y i
    have ht := j1_turn t (h b) y i
    dsimp only at ht
    have e := j1_translate (outU_echo b he) y
    rw [act, ht]
    unfold Desk.P
    rw [e]
    exact map_cscale (liftJet _).toLinearMap ..
  price i := by
    constructor
    · intro y hy
      have jet := j1_price (hg.outU b hy)
      obtain ⟨_, n⟩ := NearStd.of_bounded jet.val
      have a := (jet.mono_budget J.low_ok).comp_left
        (J.nearJets n (.of_forall liftJet_cd.contDiffAt))
      have v := j1_price (((hw.yarn b).price i).jets y hy)
      simpa only [mul_one] using! a.clm_apply v
    · intro hs y hy
      filter_upwards [hw.smooth, hc hs, hg.slice, hy] with _ h hg s hy
      have a := j1_cd (contDiffAt_outU le_rfl (s b y hy) (hg.contDiffAt (putAt_ne b y)))
      exact (liftJet_cd.contDiffAt.comp y a).clm_apply (j1_cd (h b i).contDiffAt)

theorem price_source [WeatherAPI] {v : Hy VP} (hv : Well J True v)
    (b : Bool) : Yarn J True (source J.D.base b v) := by
  have x : Reel J True (lensX (putAt b)) :=
    ⟨⟨fun _ hy => (WeatherAPI.frame.X b hy).mono_budget J.low_ok,
      fun _ _ _ => .of_forall (contDiff_outX b).contDiffAt⟩,
      .of_forall fun _ => outX_shift ..⟩
  have c := (x.map transposeL).mulVec (hv.put b)
  let f := fun u => (normX u)⁻¹
  have cd {u} (hu : Reduced.Good u) : ContDiffAt ℝ ∞ f u :=
    (normX_cd contDiffAt_id hu).matrix_inv hu.normX_det
  suffices Reel J True (fun y => f (outU b J.D.base y)) from this.mulVec c
  refine ⟨⟨?_, ?_⟩, J.raw.echo_base.mono fun he y => congrArg f (outU_echo b he y)⟩
  · intro y hy
    obtain ⟨z, hz⟩ := J.raw.report.view hy
    exact (J.film.outU b hy).comp_left (J.nearJets (J.film.U hz b)
      (filter_all _ => cd (good_outU ((¡J.raw.slice_raw) b z ¡hz.hz))))
  · intro _ y hy
    filter_upwards [J.raw.cd_base, J.film.slice, hy] with _ hg s hy
    exact (cd (good_outU (s b y hy))).comp y
      (contDiffAt_outU le_rfl (s b y hy) (hg.contDiffAt (putAt_ne b y)))

/-! ### Comparing the Lie derivatives -/

private theorem tiny_image [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hc : ContDiff ℝ ∞ f) {x y a : Hy E} {B : Budget}
    (l : Budget.level 1 ≤ B) (ha : NearStd 1 a y) (h : ‖x - y‖ ≺[B] 1) :
    ‖f x - f y‖ ≺[B] 1 := by
  have d : ContDiff ℝ 1 f := hc.of_le (by decide)
  choose K s hs lip using fun p => (d.contDiffAt (x := p)).exists_lipschitzOnWith
  have hx : NearStd 1 a x := ha.of_close (by simpa [dist_eq_norm] using h.antitone l)
  have p := ha.std.map (fun p v => v ∈ s p)
  have k := (NearStd.refl (ha.std.map (fun p => (K p : ℝ)))).bound.mono l
  have b : ‖f x - f y‖ ≲[B] ‖x - y‖ := .norm_of_le
    (filter_all _ => (lip a).norm_sub_le ¡(hx.ev p (.of_forall (hs a))) ¡(ha.ev p (.of_forall (hs a))))
    (.mul_left k .rfl)
  exact b.trans_strict h

private abbrev Slot := Mat 10 10 × Jet1 (Ten ℝ)
private def center (g : Fabric) (b : Bool) (y : V 4) : Slot :=
  ((outL b g y)⁻¹, j1 (outU b g) y)
private def output (p : Slot) := (mulVecB p.1).comp (liftJet p.2)

private theorem j1_bound [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} {y : V 4} (hf : ContDiffAt ℝ 1 f y) (hg : ContDiffAt ℝ 1 g y) :
    ‖j1 f y - j1 g y‖ ≤ jnorm 1 (f-g) y := by
  rw [← Stab.Laser.j1_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))]
  refine max_le (norm_le_jnorm 1 (f - g) y)
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i => ?_)
  exact (norm_le_jnorm 0 (pd i (f - g)) y).trans (jnorm_pd (k := 0) (hf.sub hg) i)

private theorem output_cd : ContDiff ℝ ∞ output := by
  have a : ContDiff ℝ ∞ (fun p : Slot => mulVecB p.1) :=
    (mulVecB (m := Fin 10) (n := Fin 10)).contDiff.comp contDiff_fst
  have b : ContDiff ℝ ∞ (fun p : Slot => liftJet p.2) :=
    liftJet_cd.comp contDiff_snd
  exact a.clm_comp b

variable [WeatherAPI]

private theorem center_near (J : Site) (b : Bool) {y : Hy (V 4)} (hy : fieldOfView y) :
    ∃ a : Hy Slot, NearStd 1 a (center J.D.exact b y) := by
  have hr := J.raw.report.exact
  obtain ⟨_, ha⟩ := NearStd.of_bounded (hr.Linv b hy).val
  obtain ⟨_, hb⟩ := NearStd.of_bounded (j1_price (hr.outU b hy)).val
  exact ⟨_, ha.prod hb⟩

private theorem center_tiny (J : Site) (b : Bool) {y : Hy (V 4)} (hy : fieldOfView y) :
    ‖center J.D.base b y - center J.D.exact b y‖ ≺[J.high] 1 := by
  have hr := J.raw.report.exact
  have x := J.fade.Linv b hy 0
  have v := J.fade.outU b hy 1
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) (x.2.add v.2)
  filter_upwards [(J.film.outU b hy 1).cd, (hr.outU b hy 1).cd] with _ hf hg
  have lt := norm_le_jnorm 0
    (fun z => (outL b J.D.base z)⁻¹ - (outL b J.D.exact z)⁻¹) y
  exact max_le (le_add_of_le_of_nonneg lt (jnorm_nonneg ..))
    (le_add_of_nonneg_of_le (jnorm_nonneg ..) (j1_bound hf hg))

private theorem output_tiny (J : Site) (b : Bool) {y : Hy (V 4)} (hy : fieldOfView y) :
    ‖output (center J.D.base b y) - output (center J.D.exact b y)‖ ≺[J.high] 1 := by
  obtain ⟨_, ha⟩ := center_near J b hy
  exact tiny_image output_cd J.high_ok ha (center_tiny J b hy)

theorem tiny (hw : WellShift J w) (i : Fin 2) (x : Hy (V 4)) :
    ‖move J.D.base w i x - move J.D.exact w i x‖ ≺[J.high] 1 := by
  by_cases h : ∃ b : Bool, Ev (x ∈ zone b 0.11)
  case neg =>
    have hx := eventually_all.mpr fun b => ev_not.mpr (not_exists.mp h b)
    have r : 0 ≺[J.high] 1 := fun h => by
      obtain ⟨_, hf⟩ := (h.nz (.of_forall one_ne_zero)).exists
      exact hf rfl
    refine Budget.Bound.trans_strict (.of_ev_eq ?_) r
    filter_upwards [hx, hw.within] with _ hx hi
    rw [outside _ hi (not_exists.mpr hx), outside _ hi (not_exists.mpr hx), sub_zero, norm_zero]
  obtain ⟨b, hb⟩ := h
  obtain ⟨y, he : Ev (rad (sp y) ≤ 0.11 ∧ putAt b y = x)⟩ := ev_exists.mp hb
  have hy : fieldOfView y := he.mono fun h => h.1.trans (by norm_num)
  have a := output_tiny J b hy
  have v := (j1_price (((hw.yarn b).price i).jets y hy)).val.mono J.low_high
  have t := a.mul_bound v (.of_forall one_ne_zero)
  simp only [one_mul] at t
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) t
  filter_upwards [he, hw.within] with _ he hi
  have p (g) : move g w i x = output (center g b y) (j1 (w b i) y) := by
    rw [← he.2]
    exact paint_apply g (inside hi g) b (he.1.trans (by norm_num)) i
  rw [p, p, ← sub_apply]
  exact ContinuousLinearMap.le_opNorm ..

theorem WellShift.metric [GeometryAPI] [CovAPI] (hw : WellShift J w) :
    Well J True (move J.D.base w) ∧ Ash J (Site.ein J.D.base (move J.D.base w)) := by
  have he := J.raw.echo_base
  have hd : True → Ev (IsCd ∞ J.D.base) := fun _ => J.raw.cd_base
  have b : Well J True (move J.D.base w) :=
    paint_well J.film he hd (price_act hw J.raw.report.base he hd)
  have e : Well J False (move J.D.exact w) :=
    paint_well J.exact J.raw.echo_exact False.elim
      (price_act hw J.raw.report.exact J.raw.echo_exact False.elim)
  have t : Ash J (move J.D.base w - move J.D.exact w) :=
    fun i => ((b.forget.sub e).poly i).negl (tiny hw i)
  refine ⟨b, (t.gravity_diff e).congr ?_⟩
  exact filter_all _ => sub_eq_self.mpr (funext (ward ¡(J.raw.cd_exact 4) ¡J.exact.slice
    ¡J.raw.vac_exact ¡hw.within ¡hw.smooth ¡(e.cd 2)))

end Shift

open Shift

theorem Interior.axis [Reduced.ReducedAPI] [GeometryAPI] [CovAPI] [WeatherAPI]
    {J : Site} (h : Interior J) : J.Axis where
  stress := h.stress
  gauge {_} hv := by
    choose w hw hi hs eqn using fun b => h.gauge b _ (price_source hv b)
    have s : WellShift J (fun b => w b) := ⟨hw, eventually_all.mpr hs, eventually_all.mpr hi⟩
    obtain ⟨m, ash⟩ := s.metric
    refine ⟨_, m, ash, m.constraint.tube hv ?_⟩
    exact filter_all _ => fun b y hy i => solves ¡J.raw.cd_base ¡J.film.slice ¡J.film.good
      ¡J.raw.cd_d ¡s.within ¡s.smooth ¡(m.cd 1) (hy.1.trans (by norm_num))
      ((¡(eventually_all.mpr eqn)) b y hy i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven
