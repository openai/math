module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSailing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flow in cut cells

Duhamel estimates for the leading covariant clock derivative.
Specifically:

* Writing: `liftIn` (propagating traces) and `primitive` (propagating
  harmonic sources). Verify envelope regularity / support (`incoming_env`,
  `evolve_env`) and transport equation (`incoming_advect`, `evolve_advect`).
* Launch: the initial data are right.
* `Passage.gain`: a priori Duhamel estimate for administering weighted losses on
  radiation fields.

For the duct propagator and for reading traces, see `Sailing`. For the use of
the estimates here in inverting the leading operator in the radiation problem,
see `Operators`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open VacuumCollapse.Extensions
open scoped Price

open Fifth ER Filter MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable [Epoch] {s t : ℋ ℝ} {x : ℋ (X 4)} {y Y : ℋ (X 3)} {c : ℋ Cell} {p : ℋ Port}
  {n : ℋ ℤ} {e b : ℝ} {v : ℋ Entry} {u : ℋ Feed} {m : PlotKind}
variable [BeamOK] {q : ℋ Far.Charge}

/-! ## Paths -/

section

variable [Cur]

/-- Spacetime position on the path at time t. -/
def spot (c : Cell) (p : Port) (t : ℝ) (y : X 3) := (c.tube p).emb (X.cons t y)

/-- Duhamel integrand for an Eulerian tensor source. -/
def pushAlong (c : Cell) (p : Port) (g : CTenF) (t : ℝ) (y : X 3) (s : ℝ) :=
  sailMap (c.tube p) s t y *ᵥ g (c.spot p s y)

/-- Accumulate a source along a path with propagation. -/
def collect (c : Cell) (p : Port) (g : CTenF) (t : ℝ) (y : X 3) :=
  ∫ s in c.lo..t, c.pushAlong p g t y s

end

/-- One path position, time in window and label in opening. -/
structure Passage (c : ℋ Cell) (p : ℋ Port) (t : ℋ ℝ) (y : ℋ (X 3)) : Prop where
  port : Ev (c.Has p)
  window : Window c t
  op : Opening y

abbrev Shorter (c : ℋ Cell) (t s : ℋ ℝ) := Ev (s ∈ Set.uIcc c.lo t)

theorem passage (hp : Ev (c.Has p)) (hx : (view c).has x) (hn : Near c p x) :
    Passage c p ((c.tube p).time x) ((c.tube p).labels x) :=
  ⟨hp, view_window hx hp, hn.opening⟩

theorem spot_actual (hp : Ev (c.Has p)) (hx : (view c).has x) :
    Ev (x = c.spot p ((c.tube p).time x) ((c.tube p).labels x)) := by
  simp only [spot, Duct.time, Duct.labels, X.cons_tail]
  exact (view_inside hx hp).eq.mono Eq.symm

namespace Passage

variable (h : Passage c p t y)
include h

theorem ok : Ev c.Ok := ok_of_has h.port
theorem here : Duct.Here (c.tube p) (X.cons t y) := h.window.here h.port h.op.bd'
theorem near : Near c p (c.spot p t y) := h.window.near h.port h.op
theorem at_view : (view c).has (c.spot p t y) := h.near.view h.port

theorem shorter (hs : Shorter c t s) : Passage c p s y :=
  ⟨h.port, (window_start h.ok).uIcc h.window hs, h.op⟩

theorem start : Passage c p c.lo y := ⟨h.port, window_start h.ok, h.op⟩

theorem back : Ev ((c.tube p).back (c.spot p t y) = X.cons t y) :=
  ((clear h.port).sound h.here).back_eq

theorem on_iff :
    On (.harm p n) (c.spot p t y) ↔ Tone n ∧ K.Bd (-a) y ∧ Woke c p t :=
  harmonic_at h.port h.at_view h.back

theorem on_of (hs : Shorter c t s) (ho : On (.harm p n) (c.spot p s y)) :
    On (.harm p n) (c.spot p t y) := by
  obtain ⟨hn, hy, hw⟩ := (h.shorter hs).on_iff.mp ho
  exact h.on_iff.mpr ⟨hn, hy, woke_forward h.port h.window hs hw⟩

theorem since (hs : Shorter c t s) : Ev (s ≤ t + 2) := by
  evt [hs, h.window.during le_rfl, cut_small] with hs hw hc
  rcases Set.mem_uIcc.mp hs with hs | hs <;> price only [hs, hw.1, hc]

theorem sail (hs : Shorter c t s) (he : z ≤ e) :
    Pin e (2*z + duration c) (fun q => sailMap (c.tube p) q.1 q.2.1 q.2.2) (s, t, y) :=
  sail_pin (delivery h.port) (h.shorter hs).here h.here (radius_z h.port) (h.since hs) he
    (h.window.since (h.shorter hs).window.lo h.ok)

theorem sail_in (he : z ≤ e) :
    Pin e (2*z + duration c) (fun q => sailMap (c.tube p) q.1 q.2.1 q.2.2)
      (c.center, t, y) := by
  have gap : Ev (‖c.center - c.lo‖ < 1) := (has_inCut h.port).gap
  have hb : By c.lo c.center := (By.pair gap).2
  have hf : Ev (c.center ≤ t + 2) := by
    evt [h.window.during le_rfl, cut_small, gap] with hw hc gap
    price only [hw.1, hc, gap]
  exact sail_pin (delivery h.port) ((has_inCut h.port).here_ref h.op.bd') h.here
    (radius_z h.port) hf he (h.window.since hb h.ok)

theorem length : K.Bd 0 (t - c.lo) := by
  have hs := h.start
  let d : ℋ Duct := c.tube p
  have hb (s : ℋ ℝ) (hh : Passage c p s y) : K.Bd 0 (d.over s) := by
    have hm := hh.here.time
    simp only [X.cons_zero] at hm
    exact .of_dom (hm.trans (delivery h.port).radius.dom)
  have hm : K.Bd 0 (d.stop - d.birth + d.over t + d.over c.lo) :=
    ((delivery h.port).length.add (hb t h)).add (hb _ hs)
  refine .of_dom ((Gauge.Dom.of_le ?_).trans hm.dom)
  evt []
  unfold Duct.over
  price

end Passage

/-! ## Regularity of the primitive -/

abbrev TY := ℝ × X 3

section
omit [Epoch] [BeamOK]

/-- Variable upper endpoint. Change to unit interval and apply the fixed-domain
symbol estimate: for fixed r the change of variables preserves cap (and
regularity holds also jointly). Interval scaling factor is controlled. -/
theorem pin_integral {a : ℋ ℝ} {F : ℋ ((TY × ℝ) → Ten ℂ)}
    (he : 0 ≤ e) (hl : K.Bd 0 (t-a))
    (h : ∀ s : ℋ ℝ, Ev (s ∈ Set.uIcc a t) → Pin e b F ((t, y), s)) :
    Pin e b (fun q => ∫ s in a..q.1, F (q, s)) (t, y) := /-impl-/ by
  have hb : IMap e e Prod.fst (t, y) := IMap.id.map (ContinuousLinearMap.fst ℝ ℝ (X 3))
  refine Gauge.sym_integral_end hb ?_ ?_ (Scale.Bd.zero_iff.mp hl) h
  · exact Scale.Bd.zero_iff.mp ((K.pow_mag (-e)).bd.mono (neg_nonpos.mpr he))
  · exact Scale.Bd.zero_iff.mp (((K.pow_mag e).bd.mul (K.pow_mag (-e)).bd).mono (by price))

end

variable {g : ℋ CTenF}

namespace Passage

variable (h : Passage c p t y)
include h

theorem pass_pin (he : z ≤ e) (hs : Shorter c t s)
    (hg : Pin e b g (c.spot p s y)) :
    Pin e (2*z + duration c + b)
      (fun q => c.pushAlong p g q.1.1 q.1.2 q.2) ((t, y), s) := by
  have h1 : IMap e e Prod.fst ((t, y), s) := IMap.id.map (ContinuousLinearMap.fst ℝ TY ℝ)
  have h2 : IMap e e Prod.snd ((t, y), s) := IMap.id.map (ContinuousLinearMap.snd ℝ TY ℝ)
  have hm := h2.cons (h1.map (ContinuousLinearMap.snd ℝ ℝ (X 3)))
  exact ((h2.pair h1).pull (h.sail hs he)).mv
    ((hm.thenDo (map_emb (delivery h.port) he (h.shorter hs).here)).pull hg)

/-- The propagated primitive retains its cap. -/
theorem collect_pin (he : z ≤ e)
    (hg : ∀ s : ℋ ℝ, Shorter c t s → Pin e b g (c.spot p s y)) :
    Pin e (2*z + duration c + b) (fun q => c.collect p g q.1 q.2) (t, y) :=
  pin_integral (positive he) h.length (fun _ hs => h.pass_pin he hs (hg _ hs))

theorem collect_negl (D : View K (X 4)) (hg : D.bare.Null g)
    (hD : ∀ s : ℋ ℝ, Shorter c t s → D.has (c.spot p s y)) :
    K.Negl (c.collect p g t y) := by
  intro d
  simpa only [add_neg_cancel_left] using (h.collect_pin le_rfl fun s hs =>
    hg.bare_sym _ (hD s hs) _ (-(2*z + duration c)+d)).bd

end Passage

/-! ## Differentiation along the path -/

omit [Epoch] [BeamOK] in
theorem mv_deriv {A : ℝ → Table} {B : Table}
    {g : ℝ → Ten ℂ} {v : Ten ℂ} {t : ℝ} (ha : HasDerivAt A B t)
    (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => A s *ᵥ g s) (B *ᵥ g t + A t *ᵥ v) t :=
  ha.mulVec hg

omit [Epoch] [BeamOK] in
theorem cons_diff (y : X 3) (t : ℝ) :
    HasDerivAt (fun s => X.cons s y) (axis (X 4) 0) t :=
  X.hasDerivAt_time t y

omit [Epoch] [BeamOK] in
theorem cont_cons (y : X 3) (t : ℝ) : ContinuousAt (fun s => X.cons s y) t :=
  (cons_diff y t).continuousAt

theorem Window.localize {P : ℋ (ℝ → Prop)} (h : Window c t)
    (hp : ∀ s : ℋ ℝ, Window c s → Ev (P s)) : Ev (∀ᶠ s in nhds t, P s) := by
  have he : Ev (∀ s, dist s t < K.val ^ (-a) → P s) := by
    refine Ev.forall_imp.mpr fun s hs => hp _ ?_
    refine h.close (d := -a) (by price only [a_pos]) (.of_le ?_)
    evt [hs]; rw [dist_eq_norm] at hs
    exact hs.le
  evt [he]
  exact Metric.eventually_nhds_iff.mpr ⟨_, Real.rpow_pos_of_pos K.pos _, he⟩

abbrev Cont (c : ℋ Cell) (g : ℋ CTenF) : Prop :=
  ∀ x : ℋ (X 4), (view c).has x → Ev (ContinuousAt g x)

omit [BeamOK] in
theorem band_cont (hg : (view c).Band 0 e b g) : Cont c g := by
  intro x hx
  evt [hg.uc x hx 0 le_top] with hd
  exact hd.continuousAt

omit [BeamOK] in
theorem env_cont (hv : (view c).Env carrier e b v) (hq : Mem q) : Cont c (v q) :=
  band_cont (hv.band q hq)

namespace Passage

variable (h : Passage c p t y) (hg : Cont c g)
include h hg

theorem pass_ct (hs : Passage c p s y) : Ev (ContinuousAt (c.pushAlong p g t y) s) := by
  have he := map_emb (delivery h.port) le_rfl hs.here
  evt [sail_start_deriv (delivery h.port) hs.here h.here, he.uc 0 le_top, hg _ hs.at_view]
    with hd he hG
  have hx : ContinuousAt (fun u => c.spot p u y) s :=
    he.continuousAt.comp (f := fun s => X.cons s y) (cont_cons y s)
  exact (pushV.continuous.continuousAt.comp hd.continuousAt).clm_apply
    (hG.comp (f := fun u => c.spot p u y) hx)

theorem pass_int_at (hs : Passage c p s y) :
    Ev (IntervalIntegrable (c.pushAlong p g t y) volume c.lo s) := by
  have he : Ev (∀ r ∈ Set.uIcc c.lo s, ContinuousAt (c.pushAlong p g t y) r) :=
    Ev.forall_imp.mpr fun r hr => h.pass_ct hg (hs.shorter hr)
  evt [he]
  exact ContinuousOn.intervalIntegrable fun _ hr => (he _ hr).continuousWithinAt

theorem pass_int : Ev (IntervalIntegrable (c.pushAlong p g t y) volume c.lo t) :=
  h.pass_int_at hg h

/-- Locally factor the Duhamel integral at `t` to differentiate there. -/
theorem split_collect (hs : Passage c p s y) :
    Ev (c.collect p g s y =
      sailMap (c.tube p) t s y *ᵥ ∫ r in c.lo..s, c.pushAlong p g t y r) := by
  have he : Ev (∀ r ∈ Set.uIcc c.lo s, c.pushAlong p g s y r =
      sailMap (c.tube p) t s y *ᵥ c.pushAlong p g t y r) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    evt [sail_mul (delivery h.port) (hs.shorter hr).here h.here hs.here] with hm
    unfold pushAlong
    rw [Matrix.mulVec_mulVec, hm]
  evt [he, h.pass_int_at hg hs] with he hi
  exact (intervalIntegral.integral_congr he).trans
    ((pushV (sailMap (c.tube p) t s y)).intervalIntegral_comp_comm hi)

theorem integral_diff :
    Ev (HasDerivAt (fun u => ∫ r in c.lo..u, c.pushAlong p g t y r)
      (g (c.spot p t y)) t) := by
  have hu : Ev (∀ᶠ s in nhds t, ContinuousAt (c.pushAlong p g t y) s) :=
    h.window.localize (P := fun s => ContinuousAt (c.pushAlong p g t y) s)
      fun _ hs => h.pass_ct hg ⟨h.port, hs, h.op⟩
  evt [hu, h.pass_int hg, sail_self (delivery h.port) h.here] with hu hi hself
  have hd := intervalIntegral.integral_hasDerivAt_right hi (by
    obtain ⟨s, hs, hopen, ht⟩ := mem_nhds_iff.mp hu
    exact ContinuousAt.stronglyMeasurableAtFilter hopen (fun _ h => hs h) t ht) hu.self_of_nhds
  rw [pushAlong, hself, Matrix.one_mulVec] at hd
  exact hd

theorem collect_diff :
    Ev (HasDerivAt (fun u => c.collect p g u y)
      (helm (c.tube p) (X.cons t y) *ᵥ c.collect p g t y + g (c.spot p t y)) t) := by
  have he : Ev ((fun u => c.collect p g u y) =ᶠ[nhds t]
                fun u => sailMap (c.tube p) t u y *ᵥ ∫ r in c.lo..u, c.pushAlong p g t y r) := by
    apply h.window.localize
    exact fun _ hu => h.split_collect hg ⟨h.port, hu, h.op⟩
  evt [sail_end_deriv (delivery h.port) h.here h.here, h.integral_diff hg, he,
    sail_self (delivery h.port) h.here] with hd hi he hself
  have hh := mv_deriv hd hi
  rw [hself, mul_one, Matrix.one_mulVec] at hh
  exact hh.congr_of_eventuallyEq he

end Passage

/-! ## Writing -/

abbrev PathData := Port → ℤ → TY → Ten ℂ

section
omit [BeamOK]
variable [Cur] (c : Cell)

open Classical in
/-- Use cell path expressions where available, cutting off and
converting to Eulerian fields. -/
def writeOut (f : PathData) : Entry
  | .harm p n => fun x => if c.Has p then
      rayBelt ((c.tube p).labels x) • f p n ((c.tube p).time x, (c.tube p).labels x)
    else 0
  | _ => 0

/-- Incoming homogeneous solution from prescribed profiles. -/
def incoming (u : Feed) : PathData :=
  fun p n q => if c.slot p ∈ c.inputs then
      sailMap (c.tube p) c.center q.1 q.2 *ᵥ u (c.slot p) n (toLocal p c.vertex q.2)
    else 0

/-- Inhomogeneous solution with zero data. -/
def evolving (v : Entry) : PathData :=
  fun p n q => c.collect p (v (.harm p n)) q.1 q.2

theorem lift_write (u : Feed) : c.liftIn u = c.writeOut (c.incoming u) := by
  funext q
  cases q with
  | harm p n =>
    funext x
    by_cases hp : c.Has p
    · by_cases hi : c.slot p ∈ c.inputs <;> simp [liftIn, writeOut, incoming, hp, hi]
    · simp [liftIn, writeOut, hp]
  | lf | mixed => rfl

theorem primitive_write (v : Entry) : c.primitive v = c.writeOut (c.evolving v) := by
  funext q
  cases q <;> rfl

end

/-- In a cell view, either written expressions are identically
zero near the point, or a genuine path is there to evaluate. -/
theorem write_cases (hx : (view c).has x) (q : ℋ Far.Charge) :
    Ev (∀ f, c.writeOut f q =ᶠ[nhds x] 0) ∨
    ∃ (p : ℋ Port) (n : ℋ ℤ), Ev (q = .harm p n) ∧
      Passage c p ((c.tube p).time x) ((c.tube p).labels x) := by
  rcases split_charge q with he|⟨p, n, he⟩|⟨_, _, he⟩
  · left; evt [he]; intro; rw [he]; exact EventuallyEq.rfl
  · by_cases hp : Ev (c.Has p)
    · by_cases hy : Opening ((c.tube p).labels x)
      · exact .inr ⟨p, n, he, hp, view_window hx hp, hy⟩
      left
      have hb := (map_back (delivery hp) le_rfl (view_inside hx hp)).tail
      evt [hp, he, belt_far' hy, hb.uc 0 le_top] with hp he hy hc
      intro f
      rw [he]
      have h' : ContinuousAt (c.tube p).labels x := hc.continuousAt
      filter_upwards [h'.eventually hy] with y h
      simp only [writeOut, ite_eq_left hp, h, Pi.zero_apply, zero_smul]
    · left
      evt [he, Ev.not_iff.mpr hp] with he hp
      intro f
      exact Eventually.of_forall fun y => by simp [he, writeOut, hp]
  · left; evt [he]; intro; rw [he]; exact EventuallyEq.rfl

omit [BeamOK] in
theorem On.move {y : ℋ (X 4)} (h : On q x) (he : Ev (x = y)) : On q y :=
  ⟨h.mem, h.radius.congr (by evt [he]; rw [he]), h.tight⟩

variable {f : ℋ PathData}

theorem belt_negl (y : ℋ (X 3)) {u : ℋ (Ten ℂ)} (h : K.Negl u) :
    K.Negl (rayBelt y • u) := by
  intro d
  simpa only [zero_add] using (belt_bd y).smul (h d)

/-- To get envelope bounds it suffices to check at genuine path positions. -/
theorem write_env (he : z ≤ e)
    (hf : ∀ (p : ℋ Port) (n : ℋ ℤ), Mem (.harm p n) →
      ∀ (t : ℋ ℝ) (y : ℋ (X 3)), Passage c p t y →
        Pin e b (f p n) (t, y) ∧
        (¬On (.harm p n) (c.spot p t y) → K.Negl (f p n (t, y)))) :
    (view c).Env carrier e b (c.writeOut f) := by
  refine point_env (positive he) (fun q hq x hx => ?_)
  rcases write_cases hx q with h | ⟨p, n, hq', h⟩
  · exact Point.of_zero (by evt [h]; exact h _)
  obtain ⟨hi, ho⟩ := hf p n (hq.congr hq') _ _ h
  have hb := map_back (delivery h.port) he (view_inside hx h.port)
  have hs : Pin e b
      (fun x => rayBelt ((c.tube p).labels x) • f p n ((c.tube p).time x, (c.tube p).labels x)) x :=
    (hb.tail.pull (belt_pin he _)).smul₀ ((hb.head.pair hb.tail).pull hi)
  refine Point.congr ⟨hs, fun hn => ?_⟩ ?_
  · have hg : ¬On (.harm p n) (c.spot p ((c.tube p).time x) ((c.tube p).labels x)) :=
      fun hv => hn ((hv.move ((spot_actual h.port hx).mono Eq.symm)).congr (hq'.mono Eq.symm))
    exact belt_negl _ (ho hg)
  · evt [hq', h.port] with hq' hp
    exact Eventually.of_forall fun x => by simp only [hq', writeOut, ite_eq_left hp]

theorem write_plot {f : ℋ (ℝ → PathData)}
    (hf : ∀ (p : ℋ Port) (n : ℋ ℤ), Mem (.harm p n) →
      ∀ (t : ℋ ℝ) (y : ℋ (X 3)), Passage c p t y → K.Plot m (fun w => f w p n (t, y))) :
    EntryPlots (view c) m (fun w => c.writeOut (f w)) := by
  intro q hm x hx
  rcases write_cases hx q with h|⟨p, n, hq, h⟩
  · refine Scale.Plot.zero.congr fun w _ => ?_
    evt [h]; exact (h _).eq_of_nhds.symm
  refine (Scale.Plot.smul (.const (belt_bd ((c.tube p).labels x)).modt)
    (hf p n (Mem.congr hm hq) _ _ h)).congr fun w _ => ?_
  evt [h.port, hq] with hp hq
  simp only [hq, writeOut, ite_eq_left hp]

theorem evolve_env (he : z ≤ e) (hv : (view c).Env carrier e b v) :
    (view c).Env carrier e (b + duration c + 4*z) (c.primitive v) := by
  simp only [primitive_write]
  refine write_env he fun p n hm t y h => ⟨?_, fun ho => ?_⟩
  · exact (h.collect_pin he fun _ hs => env_pin hv (positive he) hm (h.shorter hs).at_view).inc
      (by price only [pos_z])
  · exact h.collect_negl (offView c (.harm p n)) (hv.support _ hm)
      (fun _ hs => ⟨(h.shorter hs).at_view, fun hh => ho (h.on_of hs hh)⟩)

theorem evolve_plot {v : ℋ (ℝ → Entry)} (hv : EntryPlots (view c) m v)
    (hc : ∀ w : ℋ ℝ, K.PlotDom m w → (view c).Env carrier e b (v w)) :
    EntryPlots (view c) m (fun w => c.primitive (v w)) := by
  simp only [primitive_write]
  refine write_plot fun p n hm t y h =>
    Scale.plot_intervalIntegral h.length.modt
      (fun w hw => h.pass_int (env_cont (hc w hw) hm)) (fun s hs => ?_)
  have hs' : Shorter c t s := by
    evt [hs]; exact Set.uIoc_subset_uIcc hs
  exact plot_mv (h.sail hs' le_rfl).bd (hv _ hm _ (h.shorter hs').at_view)

omit [BeamOK] in
theorem received (hl : Loaded c p) :
    Ev (∀ u n q, c.incoming u p n q =
      sailMap (c.tube p) c.center q.1 q.2 *ᵥ u (c.slot p) n (toLocal p c.vertex q.2)) := by
  evt [hl]; simp [incoming, hl]

omit [BeamOK] in
theorem dark (hl : ¬Loaded c p) : Ev (∀ u n q, c.incoming u p n q = 0) := by
  evt [Ev.not_iff.mpr hl] with hn
  simp [incoming, hn]

theorem incoming_plot {u : ℋ (ℝ → Feed)} (hu : FedPlots c.inputs m u) :
    EntryPlots (view c) m (fun w => c.liftIn (u w)) := by
  simp only [lift_write]
  refine write_plot fun p n _ t y h => ?_
  by_cases hl : Loaded c p
  · refine (plot_mv (h.sail_in le_rfl).bd (hu _ hl n (toLocal p c.vertex y))).congr fun w _ => ?_
    evt [received hl] with hh; rw [hh]
  refine Scale.Plot.zero.congr fun w _ => ?_
  evt [dark hl] with hh; rw [hh]

omit [BeamOK] in
theorem at_vertex (hp : Ev (c.Has p)) : Ev (board.AtVertex c.vertex p) := by
  evt [hp]; exact hp.vertex

theorem width_label (hp : Ev (c.Has p)) :
    K.Bd 0 (toLocal p c.vertex y) ↔ K.Bd (-a) y := by
  constructor
  · intro hy
    have hb := (has_inCut hp).from_bd hy
    refine hb.congr ?_
    evt [from_to (at_vertex hp)] with he
    exact he _
  · intro hy; simpa using toLocal_bd (at_vertex hp) le_rfl hy

theorem Passage.incoming_negl (h : Passage c p t y)
    (hu : Loaded c p → K.Negl (u (c.slot p) n (toLocal p c.vertex y))) :
    K.Negl (c.incoming u p n (t, y)) := by
  by_cases hl : Loaded c p
  · refine (negl_mv (h.sail_in le_rfl).bd (hu hl)).congr ?_
    evt [received hl] with hd; exact (hd u n _).symm
  refine Scale.Negl.zero.congr ?_
  evt [dark hl] with hd; exact (hd u n _).symm

omit [BeamOK] in
private theorem safe_off {f : ℋ HTrace} (hf : Safe e b f)
    (h : ¬(Tone n ∧ K.Bd 0 Y)) : K.Negl (f n Y) := by
  by_cases hn : Tone n
  · exact (hf.rapid n).support _ (fun hb => h ⟨hn, hb⟩)
  exact hf.tight n hn _

theorem incoming_env (he : z ≤ e) (hu : Fed c.inputs e b u) :
    (view c).Env carrier e (-b + duration c + 4*z) (c.liftIn u) := by
  simp only [lift_write]
  refine write_env he fun p n _ t y h => ⟨?_, fun ho => ?_⟩
  · by_cases hl : Loaded c p
    · have hr := (hu _ hl).rapid n
      have hs : Pin e (2*z + duration c)
          (fun q => sailMap (c.tube p) c.center q.1 q.2) (t, y) :=
        ((IMap.fixed c.center).pair IMap.id).pull (h.sail_in he)
      have hm : IMap e (e-a) (fun q => toLocal p c.vertex q.2) (t, y) :=
        (IMap.id.map (ContinuousLinearMap.snd ℝ ℝ (X 3))).thenDo (map_toLocal (at_vertex h.port))
      refine ((hs.mv (hm.pull (hr.band.all_sym (sub_nonneg.mpr (over_a he)) _))).inc
        (by price only [pos_z])).congr ?_
      evt [received hl] with hd
      exact Eventually.of_forall (hd u n)
    refine Pin.zero.congr ?_
    evt [dark hl] with hd
    exact Eventually.of_forall (hd u n)
  · refine h.incoming_negl fun hl => safe_off (hu _ hl) fun ⟨ht, hy⟩ => ho ?_
    exact h.on_iff.mpr ⟨ht, (width_label h.port).mp hy, loaded_woke h.port hl h.window⟩

/-! ## Eulerian transport equation -/

/-- Transport operator (clock derivative minus generator). -/
def advect [Cur] (d : Duct) (g : CTenF) (x : X 4) : Ten ℂ :=
  pd 0 (g ∘ d.emb) (d.back x) - helm d (d.back x) *ᵥ g x

namespace Passage
open StableAttractors.Extensions
variable (h : Passage c p t y)
include h

theorem ray_diff (hg : Ev (CAt 1 g (c.spot p t y))) :
    Ev (HasDerivAt (fun s => g (c.spot p s y))
      (helm (c.tube p) (X.cons t y) *ᵥ g (c.spot p t y) +
        advect (c.tube p) g (c.spot p t y)) t) := by
  have he := map_emb (delivery h.port) le_rfl h.here
  evt [hg, he.uc 1 le_top, h.back] with hg he hb
  rw [advect, hb, add_sub_cancel]
  have hd : CAt 1 (g ∘ (c.tube p).emb) (X.cons t y) :=
    hg.chain (f := (c.tube p).emb) (x := X.cons t y) he
  exact hd.diff1.along_time

theorem unpack (hy : K.Bd (-a) y) :
    Ev (∀ f n, (fun s => c.writeOut f (.harm p n) (c.spot p s y)) =ᶠ[nhds t]
      fun s => f p n (s, y)) := by
  evt [h.port, belt_one hy, ((clear h.port).sound h.here).works] with hp hb hw
  intro f n
  filter_upwards [(cont_cons y t).eventually hw.back] with s hs
  change (c.tube p).back (c.spot p s y) = X.cons s y at hs
  simp only [writeOut, ite_eq_left hp, Duct.time, Duct.labels, hs, X.cons_zero, X.tail_cons,
    hb, one_smul]

theorem write_advect (he : K.Bd (-a) y) {r : ℋ (Ten ℂ)}
    (hg : Ev (CAt 1 (c.writeOut f (.harm p n)) (c.spot p t y)))
    (hd : Ev (HasDerivAt (fun s => f p n (s, y))
      (helm (c.tube p) (X.cons t y) *ᵥ f p n (t, y) + r) t)) :
    Ev (advect (c.tube p) (c.writeOut f (.harm p n)) (c.spot p t y) = r) := by
  evt [hd, h.ray_diff hg, h.unpack he] with hd hr hu
  have hi := hr.unique (hd.congr_of_eventuallyEq (hu f n))
  have he' : c.writeOut f (.harm p n) (c.spot p t y) = f p n (t, y) :=
    (hu f n).eq_of_nhds
  rw [he'] at hi
  exact add_left_cancel hi

theorem evolving_deriv (hg : Cont c (v (.harm p n))) :
    Ev (HasDerivAt (fun s => c.evolving v p n (s, y))
      (helm (c.tube p) (X.cons t y) *ᵥ c.evolving v p n (t, y) +
        v (.harm p n) (c.spot p t y)) t) := h.collect_diff hg

theorem incoming_deriv (u : ℋ Feed) (n : ℋ ℤ) :
    Ev (HasDerivAt (fun s => c.incoming u p n (s, y))
      (helm (c.tube p) (X.cons t y) *ᵥ c.incoming u p n (t, y) + 0) t) := by
  have he : Duct.Here (c.tube p) (X.cons c.center y) :=
    (has_inCut h.port).here_ref h.op.bd'
  evt [sail_end_deriv (delivery h.port) he h.here] with hd
  unfold incoming
  by_cases hm : c.slot p ∈ c.inputs
  · have h' := mv_deriv hd (hasDerivAt_const t (u (c.slot p) n (toLocal p c.vertex y)))
    rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec] at h'
    simp only [ite_eq_left hm]; exact h'
  simp only [ite_eq_right hm, Matrix.mulVec_zero, add_zero]
  exact hasDerivAt_const t 0

end Passage

theorem through (hx : (view c).has x) (ho : On (.harm p n) x) :
    ∃ (t : ℋ ℝ) (y : ℋ (X 3)), Passage c p t y ∧ K.Bd (-a) y ∧ Ev (x = c.spot p t y) := by
  obtain ⟨hp, _, hy, _⟩ := (charge hx).harmonic.mp ho
  exact ⟨_, _, ⟨hp, view_window hx hp, opening_a hy⟩, hy, spot_actual hp hx⟩

theorem incoming_advect (he : z ≤ e) (hu : Fed c.inputs e b u)
    (hx : (view c).has x) (ho : On (.harm p n) x) :
    Ev (advect (c.tube p) (c.liftIn u (.harm p n)) x = 0) := by
  obtain ⟨t, y, h, hy, hx'⟩ := through hx ho
  have hg := ((incoming_env he hu).band _ ho.mem).uc _ h.at_view 1 le_top
  simp only [lift_write] at hg ⊢
  evt [hx', h.write_advect hy hg (h.incoming_deriv u n)]; rwa [hx']

theorem evolve_advect (he : z ≤ e) (hv : (view c).Env carrier e b v)
    (hx : (view c).has x) (ho : On (.harm p n) x) :
    Ev (advect (c.tube p) (c.primitive v (.harm p n)) x = v (.harm p n) x) := by
  obtain ⟨t, y, h, hy, hx'⟩ := through hx ho
  have hg := ((evolve_env he hv).band _ ho.mem).uc _ h.at_view 1 le_top
  simp only [primitive_write] at hg ⊢
  evt [hx', h.write_advect hy hg (h.evolving_deriv (env_cont hv ho.mem))]; rwa [hx']

/-! ## Starting section -/

/-- A narrow start datum on an arc. Not necessarily loaded;
on a new arc it will be negligible instead. -/
structure Launch (c : ℋ Cell) (p : ℋ Port) (n : ℋ ℤ) (Y : ℋ (X 3)) : Prop where
  port : Ev (c.Has p)
  tone : Tone n
  thin : K.Bd 0 Y

section
variable [Cur]

/-- Read entry at one harmonic label of the starting trace. -/
def launch (c : Cell) (p : Port) (n : ℤ) (Y : X 3) (v : Entry) :=
  (c.inCut p).grab v n Y

omit [BeamOK] in
theorem launch_linear (c : Cell) (p : Port) (n : ℤ) (Y : X 3) :
    IsLinearMap ℂ (c.launch p n Y) := by
  unfold launch
  constructor
  · intro u v; rw [(grab_linear _).map_add]; rfl
  · intro s u; rw [(grab_linear _).map_smul]; rfl

/-- Physical label for start data. -/
def home (c : Cell) (p : Port) (Y : X 3) : X 3 := fromLocal p c.vertex Y

end

namespace Launch

variable (h : Launch c p n Y)
include h

theorem mem : Mem (.harm p n) :=
  h.tone.mem_harm (by evt [h.port] with hp; exact hp.out)

theorem width : K.Bd (-a) (c.home p Y) :=
  (has_inCut h.port).from_bd h.thin

theorem start : Passage c p c.lo (c.home p Y) :=
  ⟨h.port, window_start (ok_of_has h.port), opening_a h.width⟩

theorem grab :
    Ev (∀ v, c.launch p n Y v =
      sailMap (c.tube p) c.lo c.center (c.home p Y) *ᵥ
        v (.harm p n) (c.spot p c.lo (c.home p Y))) :=
  (has_inCut h.port).grab h.tone h.thin

theorem at_spot :
    Ev (∀ v : Entry, v (.harm p n) (c.spot p c.lo (c.home p Y)) =
      sailMap (c.tube p) c.center c.lo (c.home p Y) *ᵥ c.launch p n Y v) :=
  (has_inCut h.port).at_point h.tone h.thin

theorem write_eq :
    Ev (∀ f, c.launch p n Y (c.writeOut f) =
      sailMap (c.tube p) c.lo c.center (c.home p Y) *ᵥ f p n (c.lo, c.home p Y)) := by
  evt [h.grab, h.start.unpack h.width] with hg hu
  intro f
  have he : c.writeOut f (.harm p n) (c.spot p c.lo (c.home p Y)) = _ :=
    (hu f n).eq_of_nhds
  rw [hg, he]

theorem primitive : Ev (∀ v, c.launch p n Y (c.primitive v) = 0) := by
  evt [h.write_eq] with he
  intro v
  simp only [primitive_write, he, evolving, collect, intervalIntegral.integral_same,
    Matrix.mulVec_zero]

theorem lift (hl : Loaded c p) :
    Ev (∀ u, c.launch p n Y (c.liftIn u) = u (c.slot p) n Y) := by
  have hd : Duct.Here (c.tube p) (X.cons c.center (c.home p Y)) :=
    (has_inCut h.port).here_ref h.start.op.bd'
  evt [h.write_eq, received hl, to_from (at_vertex h.port),
    sail_mul (delivery h.port) hd h.start.here hd, sail_self (delivery h.port) hd]
    with he hr ht hm hs
  intro u
  have hy : toLocal p c.vertex (c.home p Y) = Y := ht Y
  simp only [lift_write, he, hr, hy, Matrix.mulVec_mulVec, hm, hs, Matrix.one_mulVec]

end Launch

/-- Start trace agreement at tones and thin labels on input slots. -/
def Takes (c : ℋ Cell) (v : ℋ Entry) (u : ℋ Feed) : Prop :=
  ∀ {p : ℋ Port} {n : ℋ ℤ} {Y : ℋ (X 3)}, Launch c p n Y → Loaded c p →
    K.Negl (c.launch p n Y v - u (c.slot p) n Y)

theorem takes_of (h : FedEq c.inputs (c.take v) u) : Takes c v u := by
  intro p n Y hg hl
  refine (h _ hl n Y).congr ?_
  evt [hg.port, cellNet] with hp hC
  simp only [Pi.sub_apply, take_grab, hp.port]; rfl

theorem Takes.take {r d : ℝ} (ht : Takes c v u) (hc : Ev c.Ok)
    (hv : (view c).Env carrier e b v) (hu : Fed c.inputs r d u) :
    FedEq c.inputs (c.take v) u := by
  intro i hi n Y
  have hi' : Ev (i ∈ c.slots) := by evt [hi]; exact c.inputs_sub hi
  have hp := slot_has hc hi'
  simp only [Pi.sub_apply, take_grab]
  by_cases hy : Tone n ∧ K.Bd 0 Y
  · have hs : Ev (c.slot (c.port i) = i) := by evt [hc, hi', cellNet]; exact hc.slot hi'
    have hl : Loaded c (c.port i) := by evt [hs, hi]; rwa [hs]
    refine (ht ⟨hp, hy.1, hy.2⟩ hl).congr ?_
    evt [hs]; rw [hs]; rfl
  refine ((has_inCut hp).grab_off (has_inCut hp).samples hv (fun h => hy ⟨h.1, h.2.1⟩)).sub ?_
  exact safe_off (hu _ hi) hy

/-! ## Duhamel estimate -/

/-- Weighted bound at a point. -/
abbrev HereBd {F : Type} [Norm F] (c : ℋ Cell) (x : ℋ (X 4)) (b : ℝ) (u : ℋ F) :=
  K.g.Dom u ((viewGain c).w x * K.val ^ b)

namespace HereBd

variable {F : Type} [Norm F] {u : ℋ F} {d : ℝ}

omit [BeamOK] in
theorem inc (h : HereBd c x b u) (hb : b ≤ d) : HereBd c x d u :=
  h.trans ((kdom hb).mul_left _)

theorem of_bd (hx : (view c).has x) (hu : K.Bd (b - duration c) u) :
    HereBd c x b u := by
  rw [sub_eq_neg_add] at hu
  refine hu.dom.trans ?_
  simp only [kpow_add]
  apply Gauge.Dom.mul_right
  refine (viewGain_lo hx).dom.trans (.of_le ?_)
  evt []
  simp

theorem of_negl (hx : (view c).has x) (hu : K.Negl u) : HereBd c x b u :=
  of_bd hx (hu _)

end HereBd

namespace Passage

variable (h : Passage c p t y)
include h

theorem clock_gap : Ev (‖c.spot p t y 0 - t‖ < 1) := by
  evt [clock_small h.port (view_inside h.at_view h.port), h.back] with hg hb
  rwa [Duct.time, hb, X.cons_zero] at hg

theorem here_iff {F : Type} [Norm F] {u : ℋ F} :
    HereBd c (c.spot p t y) b u ↔ K.g.Dom u (Real.exp (t - c.hi) * K.val ^ b) := by
  obtain ⟨h₁, h₂⟩ := By.pair h.clock_gap
  exact ⟨(·.trans ((h₁.dom _).mul_right _)), (·.trans ((h₂.dom _).mul_right _))⟩

/-- Weighted estimate on one Duhamel source. -/
theorem gain_mv {u : ℋ (Ten ℂ)} (hs : Shorter c t s)
    (hu : HereBd c (c.spot p s y) b u) :
    HereBd c (c.spot p t y) (b+2*z) (sailMap (c.tube p) s t y *ᵥ u) := by
  have hb := (sail_sym (delivery h.port) (h.shorter hs).here h.here
    (radius_z h.port) (h.since hs)).val
  apply h.here_iff.mpr
  refine (hb.bilinear ((h.shorter hs).here_iff.mp hu) pushV).congr_right ?_
  evt []
  rw [← mul_assoc, mul_assoc _ (Real.exp (t-s)), ← Real.exp_add, sub_add_sub_cancel, kpow_add]
  ring

theorem pass_diff (hs : Passage c p s y)
    (hg : Ev (CAt 1 g (c.spot p s y))) :
    Ev (HasDerivAt (c.pushAlong p g t y)
      (sailMap (c.tube p) s t y *ᵥ advect (c.tube p) g (c.spot p s y)) s) := by
  evt [sail_start_deriv (delivery h.port) hs.here h.here, hs.ray_diff hg] with hd hg
  have hi := mv_deriv hd hg
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, neg_add_cancel_left] at hi
  exact hi

/-- Control the transported field with cost two duct exponents. The weight exactly
absorbs exponential time gain (`gain_mv`). Estimate at t by fixing endpoint t,
varying starting time and applying mean value. -/
theorem gain
    (ha : ∀ s : ℋ ℝ, Shorter c t s →
      Ev (CAt 1 g (c.spot p s y)) ∧
      HereBd c (c.spot p s y) b (advect (c.tube p) g (c.spot p s y)))
    (hg : HereBd c (c.spot p c.lo y) b (g (c.spot p c.lo y))) :
    HereBd c (c.spot p t y) (b+2*z) (g (c.spot p t y)) := /-impl-/ by
  have hi : HereBd c (c.spot p t y) (b+2*z) (c.pushAlong p g t y t) :=
    Gauge.Dom.mvt_end (f := c.pushAlong p g t y)
      (h.gain_mv (Ev.all Set.left_mem_uIcc) hg) (Scale.Bd.zero_iff.mp h.length)
      fun s hs => ⟨_, h.pass_diff (h.shorter hs) (ha _ hs).1, h.gain_mv hs (ha _ hs).2⟩
  refine hi.congr ?_
  evt [sail_self (delivery h.port) h.here] with hs
  rw [pushAlong, hs, Matrix.one_mulVec]

end Passage

theorem Launch.bound (h : Launch c p n Y) (hb : K.Bd b (c.launch p n Y v)) :
    K.Bd (2*z+b) (v (.harm p n) (c.spot p c.lo (c.home p Y))) := by
  refine (bd_mv ((has_inCut h.port).sail_back h.start.op.bd') hb).congr ?_
  evt [h.at_spot] with he; exact (he v).symm

theorem Passage.via_launch (h : Passage c p t y)
    (ho : On (.harm p n) (c.spot p t y)) :
    ∃ Y : ℋ (X 3), Launch c p n Y ∧ Ev (y = c.home p Y) := by
  obtain ⟨hn, hy, _⟩ := h.on_iff.mp ho
  refine ⟨_, ⟨h.port, hn, (width_label h.port).mpr hy⟩, ?_⟩
  evt [from_to (at_vertex h.port)] with he
  exact (he y).symm

theorem spot_20_start (hp : Ev (c.Has p)) (ho : Opening y) :
    Ev (c.spot p c.lo y ∈ work 20) := by
  have h : Passage c p c.lo y := ⟨hp, window_start (ok_of_has hp), ho⟩
  refine (duct_bounds hp).work_core (h.near.aperture (by norm_num)) ?_
  evt [h.back] with hb
  right
  rw [Duct.time, hb, X.cons_zero]
  exact le_add_of_nonneg_right cut_pos.le

theorem samples20 (hp : Ev (c.Has p)) :
    HasCut.Samples (c.inCut p) (.of K (work 20)) :=
  fun hy => spot_20_start hp hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
