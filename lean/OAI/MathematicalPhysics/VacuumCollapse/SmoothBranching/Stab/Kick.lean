module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationChart
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingFill
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Kick

open Stabilization

/-!
# Physical detuning disk at the final station

Use a station chart. Its second coordinate adjusts targets including the
readings of the east device; we run on a slice changing just those.
Cube bounds give the Lipschitz control. The chart is made by a solver
which respects the site graft; this allows the strong persistence and
stability conclusions. Barrier inversion again makes each pair vacuum.
-/

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.UPar
open Stabilization.Branching Stabilization.Branching.Stab

open Stabilization.Branching.Cal Set Filter Topology Ultra
open scoped FastInstances Weyl.Fast

/-! ## Lipschitz slice of a chart -/

/-- From hyperfinite box control to ordinary Lipschitz control on the slice.
In fact we only need one-dimensional boxes. -/
private lemma slice_bound
    {E F : Type} [NormedAddCommGroup E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge F} (hp : p.Valid) {S : Set E} {g : E → F}
    (test : ∀ (b : Hy Ultra.Box), Ev (b.dim ≤ 1) → ∀ x : HC E,
      Ev (b.Aff 1 x) → Ev (b.At (x ∈ S)) → g x ≲g[Budget.base, p.box b] 1) :
    ∃ c, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → p (g x - g y) (c * dist x y) := by
  have cube : g ≲g[Budget.base, p.cube 1 S] 1 :=
    hp.evValid.cube_box_iff.mpr test
  obtain ⟨c, hc⟩ := ev_const.mp cube.mem
  refine ⟨c, fun x hx y hy d => ?_⟩
  by_cases h : x = y
  · rw [h, dist_self, mul_zero, sub_self]
    exact hp.zero
  have delta := Gauge.cube_delta hc (dist_pos.mpr h) d (a := x - y) (by rw [dist_eq_norm])
  simpa using Gauge.cube_apply delta (x := y) ⟨hy, by simpa using hx⟩

variable {e : Env} [Cusp.Engine]

private lemma lip {X : Type} [MetricSpace X]
    {n : ℕ} {B : Finset Meter} {a : Atelier e.θ n B}
    {s R U V} (chart : a.Chart s R U V) (good : e.θ.Valid)
    {y : X → Volts B} (hy : ∀ x z, dist (y x) (y z) ≤ dist x z)
    {W : Set X} (hW : ∀ x ∈ W, (0, y x) ∈ U ∧ ‖y x‖ ≤ 1 / 2) :
    Headliner.Lip e (fun x => (a.play (0, y x)).toShow) W := by
  let S := {z | (0, z) ∈ U ∧ ‖z‖ ≤ 1 / 2}
  have play (b : Hy Ultra.Box) (hd : Ev (b.dim ≤ 1)) (z : HC (Volts B))
      (ha : Ev (b.Aff 1 z)) (hz : Ev (b.At (z ∈ S))) :
      Shot.Boxed Budget.base b (a.play (0, z)) := by
    refine chart.play_box (hd.mono fun h => h.trans (by decide))
      (hz.mono fun h _ i => (h i).1) ⟨fun i => ⟨1, ?_, .refl _⟩, ⟨1, ?_, .refl _⟩⟩
    · exact .of_forall ((Page.gauge_valid _).box_const
        ((Page.gauge_valid _).zero_of_nonneg zero_le_one) _)
    · exact (ha.and hz).mono fun h =>
        h.1.box fun _ i => (h.2 i).2.trans (by norm_num)
  obtain ⟨c, hc⟩ := slice_bound Ground.Iso_valid (g := fun z => (a.play (0, z)).u)
    (fun b hd z ha hz => (play b hd z ha hz).u)
  obtain ⟨d, hd⟩ := slice_bound Ground.Iso_valid (g := fun z => (a.play (0, z)).v)
    (fun b hb z ha hz => (play b hb z ha hz).v)
  have drop : e.θ.pitch ≤ e.θ.S - 100 := by
    unfold Turf.pitch Turf.sound Turf.cash
    upar at good.tower
  have pos : 0 < max 1 (max c d) := by positivity
  refine ⟨_, pos, fun x hx z hz => ?_⟩
  have small : dist (y x) (y z) ≤ 1 := (dist_le_norm_add_norm _ _).trans <|
    (add_le_add (hW _ hx).2 (hW _ hz).2).trans (by norm_num)
  exact ⟨Ground.Iso_valid.mono (Ground.Iso_of_le (hc _ (hW _ hx) _ (hW _ hz) small) drop)
      (mul_le_mul (by simp) (hy x z) dist_nonneg pos.le),
    Ground.Iso_valid.mono (hd _ (hW _ hx) _ (hW _ hz) small)
      (mul_le_mul (by simp) (hy x z) dist_nonneg pos.le)⟩

/-! ## Pin slice -/

section
omit [Cusp.Engine]

variable {θ : Turf} (s : Console θ)

private abbrev Input := s.cmd.device.rows → ℝ

private def target (x : Input s) : Meter → ℝ
  | .pin i => if h : i ∈ s.cmd.device.rows then x ⟨i, h⟩ else 0
  | _ => 0

private def ask (x : Input s) : Volts s.board := fun i => target s x i

private lemma ask_zero : ask s 0 = 0 := by
  funext ⟨i, _⟩
  cases i <;> simp [ask, target]

private lemma ask_dist (x y) : dist (ask s x) (ask s y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  rintro ⟨i, _⟩
  change dist (target s x i) (target s y i) ≤ _
  cases i <;> simp [target]
  split
  · exact dist_le_pi_dist _ _ _
  · simp

private lemma ask_limit : Tendsto (ask s) (𝓝 0) (𝓝 0) := by
  have lip : LipschitzWith 1 (ask s) :=
    .of_dist_le_mul (fun x y => by simpa using ask_dist s x y)
  simpa [ask_zero] using lip.continuous.tendsto 0

end

variable [SiteCore] [SiteData] [Tracks]

private def Played (e : Env) (s : Console e.θ) (x : Input s) (t : Show e.θ) : Prop :=
  Headliner.Sync e s.toShow t ∧
    ∃ z : Hb.Knob → ℝ, s.cmd.device.Live t.site.e z ∧
      ∀ i : s.cmd.device.rows, s.cmd.device.val t.site.e z i = x i

variable [PaletteAPI] [Ha.BarrierAPI]

private lemma played {s : Console e.θ} {n : ℕ} {x : Input s} {t : Shot e.θ n s.board}
    {c} (cast : t.Cast s (s.center c))
    (deck : Decking e true t.toShow)
    (ready : t.Ready) (stable : t.Stable) (golden : t.Golden)
    (built : Page.Built e.θ t.tape)
    (stereo : Stereo e t.toConsole)
    (out : ∀ i ∈ t.board, t.outputs i = target s x i) :
    Played e s x t.toShow := by
  have fort := deck.outline.fort
  have good : e.θ.Valid := deck.duet.story.legit.farm.turf
  obtain ⟨west, east, vac⟩ := fort.clear (by norm_cast; upar at good.tower)
  have head : Headliner e t.toShow :=
    ⟨deck, ready, stable, golden, built, fort, west, east, vac⟩
  have setup : t.setup = s.setup := by rw [Take.setup, cast.scene]; rfl
  refine ⟨⟨head, cast.period, setup, cast.east, cast.cap, cast.rates, cast.damp, cast.cut⟩,
    t.cmd.knobs, cast.device ▸ stereo.live_actual, ?_⟩
  intro i
  have h : i.1 ∈ t.cmd.device.rows := by rw [cast.device]; exact i.2
  have board : Meter.pin i ∈ t.board := by simpa [Console.board, Run.board]
  calc
    _ = t.cmd.device.val t.site.e t.cmd.knobs i := by rw [cast.device]
    _ = t.outputs (.pin i) := stereo.pin _ h
    _ = x i := (out _ board).trans (by simp [target, i.2])

/-! ## Infinitesimal playback -/

variable [Gear.Climate] [BackAPI]

private lemma motion {d : Desk e.θ}
    (plant : d.plant = d.base.graft) (fit : Fitted e true d.base)
    (stable : d.base.Stable)
    {x : Hy (Input d.base)} {c : Hy Recipe} {t : Hy (Shot e.θ d.n d.B)}
    (flow : d.Flow (d.base.center c) (ask d.base x) t)
    (cold : Ev t.Cold) (built : Ev (Page.Built e.θ t.tape)) :
    (d.base.Limit t.toTake ∧ d.base.Near t.toTake) ∧ Ev (Played e d.base x t.toShow) := by
  have r := fit.back flow.close flow.air (plant ▸ flow.site) cold
  refine ⟨⟨r.limit, flow.close.near⟩, ?_⟩
  have out : Ev (∀ i ∈ t.board, t.outputs i = target d.base x i) :=
    (flow.cast.and flow.read).mono fun ⟨cast, read⟩ i h =>
      congrFun read ⟨i, cast.board ▸ h⟩
  -- The pin targets can be nonzero. We keep the deck but haven't
  -- asked for keyedness or rank at the detuned station.
  have deck := r.deck_kick cold
    (out.mono fun h i hi => h (.row i) (by simpa [Console.board, Run.board]))
    (out.mono fun h i hi => h (.alloc i) (by simpa [Console.board, Run.board]))
  filter_upwards [flow.cast, deck, r.ready, r.stable stable, r.golden, built, r.stereo, out]
    with _ h d r s g b l o
  exact played h d r s g b l o

/-! ## Kick disk -/

public theorem provide [DeskService] [DeskFill] [DeskAtelierAPI]
    [Stage] [StoryAPI] [LatchAPI] : KickDiskAPI where
  disk {f s} h hk hs := by
    have fit : Fitted f true s := h.bare.fitted hk
    obtain ⟨d, rfl, w, b, plant, -⟩ := DeskFill.desk fit.latch h.built
    obtain ⟨a, U, V, -, chart, -, flow⟩ := DeskAtelierAPI.make w b 1 one_pos
    let slice (x : Input d.base) : View d.B := (0, ask d.base x)
    let t x := (a.play (slice x)).toShow
    have near : Tendsto slice (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds (ask_limit _)
    have plays (x : Hy (Input d.base)) (hx : Near (𝓝 0) x) :
        (d.base.Limit (t x).toTake ∧ d.base.Near (t x).toTake) ∧
        Ev (Played f d.base x (t x)) := by
      have hn : Near (𝓝 0) (slice x) := near.comp hx
      have hu : Ev (slice x ∈ U) := hn.eventually (chart.open_u.mem_nhds chart.zero)
      exact motion plant fit hs (flow (slice x) hn)
        (hu.mono fun hx => chart.play_cold hx)
        (hu.mono fun hx => chart.play_built hx)
    let W := {x | (slice x ∈ U ∧ ‖ask d.base x‖ ≤ 1 / 2) ∧ Played f d.base x (t x)}
    refine ⟨t, W, ?_, ?_, ?_, fun x hx => (plays x hx).1, fun _ hx => hx.2⟩
    · have sm : ∀ᶠ x in 𝓝 0, ‖ask d.base x‖ ≤ 1 / 2 :=
        (ask_limit _).norm.eventually (ge_mem_nhds (by norm_num))
      exact ((near.eventually (chart.open_u.mem_nhds chart.zero)).and sm).and
        (eventually_iff_near.mpr fun x hx => (plays x hx).2)
    · have z : slice 0 = 0 := Prod.ext rfl (ask_zero _)
      simp only [t, z, chart.play_zero]
    · exact lip chart fit.latch.deck.duet.story.legit.farm.turf (ask_dist _) (fun _ hx => hx.1)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Kick.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Kick
