module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# The creased horizon construction

After calibration, launch, merging and placement: build pre and its
horizon. This file combines paint, pin dynamics and communication
results, and calls the workspace theorem. See Ii–Ik,
`Crease.Tests`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

public section

open Filter Set Topology World

section
variable {w : Workspace} {m : V 4 → Mat 4 4} {F : Sky w.N}
  (G : Geometry w) (g : w.Good) (box : BoxMatch w.g w.ec w.ann m)
  {T : ℝ} {U : Set (V 3)} [Lor.PathTheory]

include G g box

private theorem box_chron {p q : V 4} (h : (Lor.ofSlice m).Chron eCoords p q) :
    w.h.Chron w.W (w.ec.symm p) (w.ec.symm q) := by
  rw [← g.same.chron]
  exact (box.chron_symm g.ebox (G.ann.symm ▸ h)).mono g.e_W

/-- Every point on the guide is painted (Ii1.1). -/
theorem chain_paint (hT : 0 < T) (z : ℕ → V 3)
    (chain : ∀ k, (Lor.ofSlice m).Chron eCoords
      (tx (pinTime T (k + 1)) (z (k + 1))) (tx (pinTime T k) (z k))) (k : ℕ) :
    w.ec.symm (tx (pinTime T k) (z k)) ∈ w.paint := by
  let p n := tx (pinTime T n) (z n)
  have ha (n) : p n ∈ w.ann := G.ann.symm ▸ (chain n).right_mem
  have he (n) := g.ebox.mapsTo_symm (ha n)
  intro t
  obtain ⟨l, hl, ht⟩ := ((eventually_ge_atTop k).and
    ((tendsto_pinTime hT).eventually (eventually_lt_atBot t))).exists
  refine ⟨_, he l, ?_, ?_⟩
  · rw [Workspace.t, g.ebox.right_inv (ha l)]
    exact ht
  · clear ht
    induction l, hl using Nat.le_induction with
    | base => exact .refl (g.e_W (he k))
    | succ n _ ih =>
      exact ((box_chron G g box (chain n)).causal g.good_W).trans ih

/-- From exterior and stop tests to paint positivity. -/
theorem Exterior.hot {k : ℕ} (ext : Exterior w F (pinTime T k) U)
    (hT : 0 < T) (z : ℕ → V 3)
    (chain : ∀ k, (Lor.ofSlice m).Chron eCoords
      (tx (pinTime T (k + 1)) (z (k + 1))) (tx (pinTime T k) (z k)))
    (mem : z k ∈ U)
    (stops : ∀ t ≤ 0, ∀ x, rad x = stop →
      ∃ k, (Lor.ofSlice m).Chron eCoords (tx (pinTime T k) (z k)) (tx t x)) :
    Hot w := by
  intro x hx
  have paint := chain_paint G g box hT z chain
  have stop' (he : x ∈ w.E) (hr : rad (sp (w.ec x)) = stop) :
      ∃ q ∈ w.paint, w.h.Chron w.W q x := by
    obtain ⟨j, hj⟩ := stops _ (g.t_nonpos he) _ hr
    refine ⟨_, paint j, ?_⟩
    simpa only [Workspace.t, tx_sp, g.ebox.left_inv he] using box_chron G g box hj
  rcases hx with hx | ⟨he, hr⟩
  · rcases G.temp g hx with hu | ⟨he, hr⟩
    · exact ⟨_, paint k, ext.side _ ⟨hu, hx.2⟩ _ mem⟩
    · exact stop' he hr
  · exact stop' he hr

end

namespace Exterior
variable {w : Workspace} {F : Sky w.N} {t : ℝ} {U : Set (V 3)}
  (ext : Exterior w F t U) (ht : t < 0) (G : Geometry w) (g : w.Good)
  [Lor.LimitAPI]

include G g ht

private theorem pre_of_early {x : w.N} (hx : x ∈ w.D \ w.P)
    (early : x ∉ reach w t) : x ∈ w.preC := by
  refine ⟨g.DW hx.1, fun hp => early ?_⟩
  obtain ⟨q, hq, eq, _, _, h⟩ := G.ancestor_D g hx hp ht
  exact ⟨q, hq, eq, h.mono g.DW⟩

include ext

/-- Early/late bracket and reachability from physical paint.
Late uses only closure of pre missing the artificial boundary. -/
theorem paint (ok : F.Ok w.g w.h w.P w.D) (ends : SkyEnds w F)
    (pre : w.Pre w.preC) :
    F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D where
  ok := ok
  reg := g.regular
  eq := rfl
  sub := pre.subset
  nhds _ hx := eventually_nhdsWithin_iff.mp (pre.nhds_D g hx)
  past := pre.pastSet_D g
  bracket θ := by
    obtain ⟨u, hu, heu⟩ := ext.early θ
    refine ⟨⟨u, hu, pre_of_early ht G g (ok.e_mem hu) heu⟩, ?_⟩
    obtain ⟨x, hx, hx'⟩ := ends θ
    by_contra! h
    apply hx.2
    apply pre.closure_subset
    apply closure_mono _ hx'
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  reaches x hx hx' := by
    have hp : x ∈ w.paint := of_not_not fun hn => hx' ⟨g.DW hx.1, hn⟩
    obtain ⟨q, _, _, hq, hqp, h⟩ := G.ancestor_D g hx hp ht
    exact ⟨q, ⟨hq, fun h' => h'.1.2 hqp⟩, h⟩

/-- Visibility of Σ (Ij2.1): if a point can signal to every seam-reachable
point of Scri it can signal in particular to the last cut. -/
theorem visible [Sky.API] [Lor.PathTheory]
    (paint : F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D)
    (x) (hx : x ∈ range w.σ) : w.h.Visible (w.preC ∩ w.P) w.preC x := by
  rcases ext.vision x hx with ⟨y, hy, hye, h⟩ | hsig
  · exact paint.visible_of_chron hy (subset_closure (pre_of_early ht G g hy hye))
      (G.past_D.chron g.good_W h hy.1)
  · obtain ⟨y, hy, hyc, hyn⟩ := paint.exists_last
    have reach : y ∈ reach w t := of_not_not fun e => hyn (pre_of_early ht G g hy e)
    exact paint.visible_of_chron hy hyc (G.past_D.chron g.good_W (hsig y hy reach) hy.1)

end Exterior

/-! ## Verifying the deep end criteria -/

section
open Merger
open BaseStation (P)
open ECore (src)
open scoped Matrix.Norms.Elementwise

variable [BaseStation] [ECore] [IField] [EField] [Orbital]

/-- Arcs on individual cycles feed the chain condition carried through
all seams. We first use the original cycle length, then pass to stride. -/
lemma guide [Lor.PathTheory] [PinChoice] [PinArcs] :
    Guide.HasChain annulus P (src 0) EField.phys := by
  intro S hS U hU
  obtain ⟨q, h⟩ := PinArcs.arcs
  have ck := isCompact_Icc.image Orbital.cont (s := Icc 0 P)
  have sub : src '' Icc 0 P ⊆ interior annulus :=
    image_subset_iff.mpr fun t _ => Orbital.mem t
  obtain ⟨a, ha, hball⟩ := ck.exists_cthickening_subset_open isOpen_interior sub
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [h.good,
    (eventually_deeper.mp (h.close (min a b) (lt_min ha hb))).1] with n hg hc
  refine ⟨fun k => q (n, -(k : ℤ)) 0, fun k => ?_⟩
  refine ⟨hbU ((lt_min_iff.mp (hc _ 0 ⟨le_rfl, h.pos.le⟩)).2), ?_⟩
  let l : ℤ := -((k+1 : ℕ) : ℤ)
  let s := (l : ℝ) * P
  have step : s + P = -(k * P) := by dsimp [s, l]; push_cast; ring
  have edge : q (n, l) P = q (n, -(k : ℤ)) 0 := by
    rw [(hg l).1, show l + 1 = -(k : ℤ) by dsimp [l]; omega]
  dsimp only
  rw [← step, ← edge,
    show -(((k + 1 : ℕ) : ℝ) * P) = s + 0 by dsimp [s, l]; push_cast; ring]
  refine Guide.chron_of_energy h.pos (q := q (n,l)) ?_
  intro t ht
  obtain ⟨cd, -, neg⟩ := (hg l).2 t ht
  refine ⟨cd, hS _ ?_ _ ?_, ?_⟩
  · exact (add_le_add_right ht.2 s).trans
      (step.trans_le (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) h.pos.le)))
  · apply interior_subset
    apply hball
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem src ht)
      ((lt_min_iff.mp (hc l t ht)).1.le)
  · rw [Guide.energy, EField.phys, expanding, smul_bil]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) neg

open Stride

variable [Stride] [Run] [ITracks] [ETracks]
  [BiSeries] [BiGauge] [ESuccess] [StopCore]

lemma pinSetup : ∀ᶠ n in atTop, PinSetup (EField.phys n) T (src 0) := by
  obtain ⟨z, hz, hs⟩ := Orbital.station
  let r (j : ℕ) : ℤ := -((j : ℤ) * reps)
  have deep' : Tendsto r atTop atBot := by
    refine tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop)
    exact fun _ => le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast pos)
  have rt (j) : (r j : ℝ) * P = pinTime T j := by
    simp [r, pinTime, T, neg_mul, mul_assoc]
  filter_upwards [ETracks.reg, ESuccess.slow_window] with n hreg slow
  let L j := IField.unit n (-(pinTime T j))
  have pw : pinWindow T (EField.phys n) L =
      fun j => Coord.window (EField.phys n) ((r j : ℝ) * P)
        (IField.unit n (-((r j : ℝ) * P))) := by
    funext j; rw [rt]; rfl
  refine ⟨fun p _ => hreg.2 p, BaseStation.ge, z, L, hz, hs, ?_, ?_, ?_⟩
  · exact .of_forall fun _ => IField.unit_pos _ _
  · intro u hu x hx
    refine ⟨?_, hs.metric u hu x hx, ?_⟩
    · rw [pw]
      have h : Tendsto (fun j => (n, r j)) atTop deep := tendsto_deeper_of_snd deep'
      exact ((ETracks.window _).reindex h).of_le
        (by exact_mod_cast (show 2 ≤ order Run.r by unfold order; omega))
    · exact .of_forall fun _ => (hreg.2 _).isSymm.smul _
  · intro u _ x hx
    have hr : rad (sp (tx u x)) ∈ Set.Icc rim stop := by rw [sp_tx]; exact hx
    have hclear := ESuccess.pos.trans ESuccess.small
    have hg := through_gap (p := tx u x)
      (hr.2.trans (le_add_of_nonneg_right hclear.le))
    rw [pw]
    exact ((slow _ hr.1 hg.le).reindex deep').time_le (B := 0)
      (by exact_mod_cast pos : (0 : ℝ) < reps) (.of_forall fun j => by
        simp [r, mul_comm])

theorem coreTests [BaseOK] [Lor.PathTheory] [PinChoice] [PinArcs] :
    @CoreTests chamberPair corePin :=
  @CoreTests.mk chamberPair corePin pinSetup (guide.mul _ pos)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.coreTests

end

/-! ## Assembling -/

open Chambers
variable [Run] [Worlds] [Skies] [Chambers] [EmitterStart] [PinData]
  [OutdoorC] [OuterWalls] [SkyTop] [OuterTests]
  [CoreTests] [Beacons] [EmitterGO false]
  [Lor.PathTheory] [Lor.LimitAPI] [Lor.PushAPI] [Sky.API] [Signals] [FinishAPI]
  [Family.API] [ObstructionAPI] [PanelAPI] [History.API]

/-- For all sufficiently late launches, there is a horizon with
the crease, panels and causal conclusions wanted in Theorem C. -/
theorem principalRun : PrincipalRun := by
  obtain ⟨U, hU, k, hk, exterior⟩ := OuterTests.tests
  have ht : pinTime period k < 0 := neg_neg_of_pos (mul_pos (by exact_mod_cast hk) period_pos)
  obtain ⟨W, hW, stops⟩ := Beacons.stops.transfer period_pos
  have guides := CoreTests.chain eCoords (fun _ ht _ hx => tx_mem_eCoords.mpr ⟨ht, hx⟩)
    _ (inter_mem hU hW)
  constructor
  filter_upwards [OutdoorC.ready, OuterWalls.walls, SkyTop.ends, exterior, stops, guides,
    CoreTests.pin, Beacons.beacon, EmitterGO.engine (wind := false), History.API.final]
    with n ready walls ends ext stop guide pin beacon emission history
  let w := Worlds.w n
  obtain ⟨G, box⟩ := walls
  have g := ready.toGood
  have hot : Hot w := by
    obtain ⟨q, hq⟩ := guide
    refine ext.hot G g box period_pos q (fun i => (hq i).2) (hq k).1.1 ?_
    intro t ht x hx
    obtain ⟨i, hi⟩ := stop t ht x hx
    exact ⟨i, hi _ (hq i).1.2⟩
  have pre := G.pre g hot
  -- Pin dynamics and its uses in communications and geometry
  obtain ⟨sliced, _, z, _, hz, station, actual⟩ := pin
  have reg := ready.vacuum.toRegular
  obtain ⟨par, approach⟩ :=
    Family.API.param_and_approach (G.family g hot reg box sliced) station actual
  have bc : w.Broadcast period EmitterStart.x w.HC := by
    refine beacon.broadcast_pin period_pos g ready.i_match.boxMatch box G.ann.ge ?_
    intro p hp V hV
    rw [← hz] at hV
    filter_upwards [approach p hp V hV] with i hi
    obtain ⟨x, hx, hx', _, c⟩ := hi
    rw [g.same.causal_rel] at c
    exact ⟨x, hx', interior_subset hx, c.mono (g.PD.trans g.DW)⟩
  obtain ⟨x, _, crease⟩ := G.exists_crease g hot par
  obtain ⟨_, sub, panels, ae⟩ :=
    PanelAPI.of_param reg (pre.open_M g) (pre.pastSet_physical g) rfl par
  -- Cut at Scri and the final causal conclusions
  have sky := ext.paint ht G g ready.sky ends pre
  have complete := FinishAPI.finishC ready pre rfl rfl sub panels ae rfl emission bc
    sky ⟨x, crease⟩ (ext.visible ht G g sky)
  obtain ⟨_, _, chips⟩ := complete.chips
  obtain ⟨_, _, facts, _⟩ := complete.conclusion _ _ chips
  exact ⟨complete, history ready box G hot par sky facts.sky, G, box, hot, par, sky, facts.sky⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.principalRun

theorem winC : WinC := by
  let : PrincipalRun := principalRun
  constructor
  filter_upwards [PrincipalRun.film] with n v
  exact ⟨_, _, v.complete, v.historical⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.winC

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
