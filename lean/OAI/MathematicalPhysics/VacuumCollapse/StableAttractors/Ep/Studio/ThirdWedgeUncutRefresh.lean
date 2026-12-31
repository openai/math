module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutGallery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.Kick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice

/-!
# Refreshing with slow forces

For the rough inverse of the reduced operator, rather than a separate
PDE propagation argument we redo coupling at the linear level. Each
refresh step plots the lab field and emitted wave field through the
given solution. The plot derivative solves the linear equation up to
a smaller slow force and negligible errors. We check this at the level
of values; iteration, closure and getting higher discrepancy estimates
are handled by the general framework of `Gallery`.

In the ribbon plot we can hold seed and incoming fixed (no planning
variation, only a draft perturbation); and once again we have no need
to differentiate a full implicit solve.

Endpoint: `Show.response_red`
(used in `RetAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped EvRW

open ER Wedge Function Filter Topology
open scoped Accelerate FastAdditive

/-! ## Extracting Eulerian derivatives -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Speaks.moving {z : X 2 → X 4 → E} {a b : X 4 → E} {r : X 2 → X 4} {y : X 4}
    (h : Speaks 0 y z a b)
    (d : DifferentiableAt ℝ r 0) (e : r 0 = y) :
    DifferentiableAt ℝ (fun q => z q (r q)) 0 ∧
      pd (0 : Fin 2) (fun q => z q (r q)) 0 =
        b y + fderiv ℝ a y (pd (0 : Fin 2) r 0) := by
  subst y
  have hz := h.cat.diff1
  refine ⟨hz.comp (f := fun t => (t, r t)) _ (differentiableAt_id.prodMk d), ?_⟩
  rw [← h.base.fderiv_eq, ← h.vel.eq_of_nhds]
  simpa only [pd_id] using! pd_chain₂ z (a := fun t => t) (b := r)
    hz differentiableAt_id d (0 : Fin 2)

/-- Differentiate a plotted equation with negligible error (order-zero
and parameter derivatives). One side is at a moving point, but its
field `a` in the base fiber is itself negligible through one derivative;
hence the transport term is negligible (relative to the lane price). -/
theorem charge_off
    {x y : ℋ (X 4)} {z f : ℋ (X 2 → X 4 → E)} {r : ℋ (X 2 → X 4)}
    {a b u v : ℋ (X 4 → E)} {c : ℋ (X 2)}
    (hf : Ev (Speaks 0 x f u v)) (hz : Ev (Speaks 0 y z a b))
    (hr : K.g.Drift ⊤ r 0 c 1)
    (eqn : ∀ t : ℝ, K.g.Sym ⊤ (fun q => f q x - z q (r q)) 0 c (K.val ^ t) Mask.simple)
    (e : Ev (r 0 = y))
    (ha : Evap 1 a y) :
    Ghost (c 0) (v x - b y) := by
  have d : Ghost (c 0) (pd (0 : Fin 2) (fun q => f q x - z q (r q)) 0) := by
    intro t
    simpa using! (eqn t).bound [0] le_top (by simp [Mask.mem_simple])
  have k : K.g.Dom (pd (0 : Fin 2) r 0) (c 0) := by
    simpa using hr.p1 le_top 0
  have g : Ghost (c 0) (fderiv ℝ a y (pd (0 : Fin 2) r 0)) :=
    fun t => ((ha.power t).drift.d1_one le_rfl).clm_apply k
  apply (d.add g).congr
  evt [hf, hz, hr.uc.diff le_top, e] with s h p i
  obtain ⟨diff, o⟩ := h.moving p i
  rw [pd_sub _ s.localDiff.self_of_nhds diff, ← s.vel.eq_of_nhds, o, ← sub_sub, sub_add_cancel]
  rfl

end

/-! ## The linearized operator -/

variable [Epoch]

abbrev driver (k : ℋ Knob) : Op (Ten ℝ) := rule.linF (gUOn k)

/-- Test set where we can compute with draft plots. -/
abbrev Deck (k : ℋ Knob) : Paper := fun x => Floor k x ∧ Bay k x

namespace Show
variable [Climate] [Ladder] {k : ℋ Knob} (h : Show k)
include h

theorem deck : Lab (Deck k) :=
  ⟨h.channel, fun _ m => (h.lab false).tube m.1, fun _ m =>
    ⟨(h.lab false).patch_in m, h.patch_bay h.read m⟩⟩

theorem deck_plot {g : ℋ (X 2 → TenF)} {v : ℋ TenF}
    (r : Speech (Deck k) 2 g (gUOn k) v) :
    Speech (Deck k) 0 (rule.F ∘ g) (rule.F (gUOn k)) (driver k v) := by
  have b := (h.screen h.roll_u false).restrict (D' := Deck k) (fun _ m => m.1)
  have l : (0 : ℕ∞) + 2 ≤ limit false := on_page
  exact (Machine.red h.deck (b.lower l).twin).plot r

theorem driver_artist : Artist k (driver k) := by
  have l : (kOut : ℕ∞)+1+2 ≤ kHost := by rw [add_assoc]; exact out_room
  have low : (3 : ℕ∞) ≤ kHost := on_host
  have b := (h.screen h.roll_u false).lower host_page'
  have m := Machine.red (h.lab false) (b.lower l).twin
  exact {
    add := fun _ i j _ =>
      m.plus (fun _ t => b.ink.uc t 3 low) (fun _ t => i.uc t 3 low) (fun _ t => j.uc t 3 low)
    write := fun hw i => m.push hw (i.lower l)
  }

end Show

/-! ## One refresh -/

abbrev twinCost (u : ℋ (ℝ → ℝ)) : ℋ (ℝ → X 2) := fun t => ![u t, u t]

omit [Epoch] in
theorem twin_step {u : ℋ (ℝ → ℝ)} (b : K.g.StepEnv u) (i : Fin 2) :
    K.g.StepEnv (fun t => twinCost u t i) := by
  fin_cases i <;> exact b

/-- Data for a refresh: knob, price, sample direction, ribbon plot.
Around the selected sample at `k` we plot in the direction `d`, priced at `u`.
We use our usual panels, just duplicating lanes since we'll only extract
one derivative. -/
structure Session where
  k : ℋ Knob
  u : ℋ (ℝ → ℝ)
  d : ℋ Sample
  Q : ℋ (Fabric 2)

namespace Session
variable (s : Session)

abbrev path : ℋ (X 2 → Sample) := panel (duo s.k) s.d s.d
abbrev x : ℋ (X 2 → Draft) := fun q => (s.path q).1.trim
abbrev m := openMill s.k (inked s.path) (twinCost s.u)

/-- Total lab field. -/
def total : ℋ (X 2 → TenF) := fun q => (s.x q).lab + s.m.signal s.Q q

/-- Slow model of the total acceleration, in the aligned coordinates.
It's small in the base fiber, so in particular there's a negligible
transport term in differentiating it against a moving point. -/
def slow : ℋ (X 2 → TenF) := fun q => (s.x q).acc + s.m.output s.Q q

/-- Successful plot: around parameter zero we have a valid canvas
and filled ribbons through the given solution (estimates at zero). -/
structure Refresh : Prop extends Show s.k where
  canvas : Canvas wheel (twinCost s.u) 0 s.path
  start : Ev (s.x 0 = uDraftOn s.k)
  filled : s.m.Filled 0 s.Q
  hits : s.m.Hits 0 s.Q s.k (uDraftOn s.k)

namespace Refresh
open scoped Dominance
variable [Climate] [Ladder] {s} (g : s.Refresh) {z : ℋ (X 4)}
include g

omit [Climate] [Ladder] in
theorem back_start : Ev ((s.x 0).back = chartInvOn s.k) := by
  evt [g.start] with e
  rw [e]
  rfl

omit [Climate] [Ladder] in
theorem back_95 (b : EuInside s.k z) : Ev ((s.x 0).back z ∈ (drum 95).wedge) := by
  evrw [g.back_start]
  exact b

theorem turns (z : ℋ (X 4)) :
    Ev (∀ᶠ q in 𝓝 0, (s.x q).chart ((s.x q).back z) = z) := by
  evt [(g.canvas.plumed (z 0)).right (x := z)] with h
  have t : Tendsto (fun q => (q, z)) (𝓝 (0 : X 2)) _ :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact t.eventually h

theorem drift (z : ℋ (X 4)) :
    K.g.Drift ⊤ (fun q => (s.x q).back z) 0 (twinCost s.u (z 0)) 1 := by
  have h := g.canvas.plumed (z 0)
  exact (h.drift .back).onBase.mono (by dominance only [h.lo])

/-- Estimates after adding host and waves. -/
theorem total_at (b : EuInside s.k z) :
    K.g.Sym kPage (uncurry s.total) (0, z)
      (Sum.elim (Reel.speed • twinCost s.u (z 0)) (fun _ => Reel.speed)) 1 Mask.simple.left := by
  have i : Ev ((s.x 0).back z ∈ wheel.slow.wedge) := by
    evt [g.back_95 b, wedge95_subset] with a sub; exact sub a
  have w := g.filled.signal g.reels (z := z) (.inl le_rfl)
  have a := (g.canvas.direct.host _).sym_low
    (g.canvas.ok.good Climate.rim) i le_rfl rem_depth
  have lab := a.fiber (g := fun y => (s.x y.1).back y.2) (x := z)
    (((g.canvas.plumed (z 0)).fits .back).lower le_top)
  refine Gauge.Sym.lower ?_ (WithTop.coe_le_coe.mpr (page_le.trans wide_rem))
  apply Gauge.Sym.add _ (w.mono (by unfold Reel.gain; dominance only))
  refine (lab.mask (fun _ _ => trivial)).cost ?_
  rintro (i|i)
  · change K.g.Dom (twinCost s.u (z 0) i) (Reel.speed * twinCost s.u (z 0) i)
    unfold Reel.speed; dominance only
  · change K.g.Dom RSolver Reel.speed
    unfold RSolver σSolver Reel.speed; dominance only

theorem plot_total : Speech (Deck s.k) 2 s.total (gUOn s.k) (pulse s.total) := by
  rintro z ⟨m, b⟩
  evt [(g.total_at m).uc 3 on_page, g.start, g.hits.signal, g.germ b] with h e w G
  refine ⟨h, ?_, EventuallyEq.rfl⟩
  unfold Session.total
  rw [e, w, total_eq, waves_eq]
  exact G.symm.add EventuallyEq.rfl

theorem size : Sketch s.k (tab s.u (-4)) (pulse s.total) := by
  intro z b
  have h := g.total_at b
  have u := Snap.slope_joint (i := 0) (m := Mask.simple) (by simp [Mask.mem_simple])
    h (l := kHost) host_room
  have v := u.onFiber.congr ((h.uc.ev_one on_page).mono fun a => pulse_joint a)
  refine (v.cost (fun _ => ?_)).mono ?_
  · change K.g.Dom Reel.speed (H.val ^ 5)
    unfold Reel.speed; dominance only
  · change K.g.Dom (1 * (Reel.speed * s.u (z 0))) (ε (-4) * s.u (z 0))
    unfold Reel.speed ε
    dominance only

omit [Ladder] in
/-- Base fiber and velocity of the slow model. -/
theorem speaks_slow (j : Ev (z ∈ wheel.slow.wedge)) :
    Ev (Speaks 0 z s.slow
      ((uDraftOn s.k).acc + uNoiseOn s.k ∘ chartOn s.k)
      ((uDraftOn s.k).dacc s.d.1 + pulse (s.m.output s.Q))) := by
  have a := ((g.canvas.direct.acc z).uc j).ev_one (le_add_left (by decide))
  have y := ((g.filled.output g.reels z).uc j).ev_one le_top
  evt [a, y, g.start, g.hits.output] with h p e w
  have b : Speaks 0 z (fun q => (s.x q).acc) (uDraftOn s.k).acc ((uDraftOn s.k).dacc s.d.1) :=
    ⟨h, by rw [e], pulse_panel (A := fun x : Sample => x.1.trim.acc) (d := s.d) (e := s.d)
      (p := duo s.k) h⟩
  exact b.add ⟨p, by rw [w, noise_eq], EventuallyEq.rfl⟩

/-- Equation of the plotted field: from ledger, converting the
two slow terms into one model in aligned coordinates. -/
theorem equation (b : EuInside s.k z) (a : ℝ) :
    K.g.Sym ⊤ (fun q => rule.F (s.total q) z - s.slow q ((s.x q).back z))
      0 (twinCost s.u (z 0)) (K.val ^ a) Mask.simple := by
  have j : (s.m.reel 0 s.Q).Joined s.m.L z :=
    fun _ _ _ => Ev.all (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
  refine ((g.filled.ledger g.reels).equation (s.m.paid _ _ z) (g.back_95 b) j a).congr ?_
  evt [g.turns z] with t
  refine t.mono fun q e => ?_
  change rule.F (s.total q) z -
    (rule.F (s.x q).lab ((s.x q).chart ((s.x q).back z)) +
      (s.m.reel 0 s.Q).noise q ((s.x q).chart ((s.x q).back z))) = _
  rw [e, ← sub_sub]; rfl

/-- Applying the operator to the velocity thus yields `dacc` plus
noise velocity, modulo negligible. -/
theorem equation_pulse :
    Blank s.k s.u (driver s.k (pulse s.total) -
      display s.k ((uDraftOn s.k).dacc s.d.1 + pulse (s.m.output s.Q))) := by
  intro z b bay
  have i : Ev (chartInvOn s.k z ∈ wheel.slow.wedge) :=
    bay.mono fun m => interior_subset m
  have low : 1 ≤ kAcc := by unfold kAcc; have := root_large; omega
  have m := charge_off (g.deck_plot g.plot_total ⟨b, bay⟩) (g.speaks_slow i)
    (g.drift z) (g.equation b) (g.back_start.mono fun p => congrFun p _)
    ((g.residual_low i).lower (by exact_mod_cast low))
  exact m

omit [Ladder] in
/-- Noise velocity is small even as a slow force. -/
theorem noise_force : wheel.Force (tab s.u 0.76) (pulse (s.m.output s.Q)) := by
  have p := (g.filled.output g.reels).extract [0] (by simp [Mask.mem_simple])
    (k' := kAcc) le_top
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at p
  exact ⟨_, p.order (g.canvas.ok.good Climate.rim)
    (Ev.all (sub_le_self _ zero_le_one))⟩

end Session.Refresh

/-! ## Plotting the station response through the solution -/

namespace Show
variable [Climate] [Ladder] {k : ℋ Knob} (h : Show k) {u w : ℋ (ℝ → ℝ)}
include h

/-- Realize this for any chargeable direction. -/
theorem run (r : K.g.StepEnv u) {d : ℋ Sample} (c : Charge wheel u d) :
    ∃ y e : ℋ TenF, Sketch k (tab u (-4)) y ∧ wheel.Force (tab u 0.76) e ∧
      Blank k u (driver k y - display k ((uDraftOn k).dacc d.1 + e)) := by
  let x : ℋ (X 2 → Sample) := panel (duo k) d d
  have C : Canvas wheel (twinCost u) 0 x :=
    plot_panel_zero c c h.wheeled.toBase
  have fit := reader h.workshop.toCatalogued le_rfl fastest (twin_step r) C (inked x) (Ev.all rfl)
  have b : Ev ((x 0).1.trim = uDraftOn k) := by
    simpa only [x, panel_zero] using! h.wheeled.fixed
  obtain ⟨Q, made, hit⟩ := h.open_through fit (b.mono fun e => congrArg loom e)
  let s : Session := ⟨k, u, d, Q⟩
  have g : s.Refresh := ⟨h, C, b, made, hit⟩
  exact ⟨_, _, g.size, g.noise_force, g.equation_pulse⟩

/-- Taking the direction from the station inverse: solve with the
given force, less a smaller force (errors from transfer and noise). -/
theorem repair (r : K.g.StepEnv u) {f : ℋ TenF} (hf : wheel.Force u f) :
    ∃ y v : ℋ TenF, Sketch k (tab u (-5)) y ∧ wheel.Force (tab u 0.5) v ∧
      Blank k u (driver k y - (display k f - display k v)) := by
  obtain ⟨d, _, pair, _⟩ := Kick.force_pair h.inv h.wheeled.toBase r hf
  have c : Charge wheel (tab u (-0.001)) d := by
    unfold tab ε
    rw [neg_neg]
    exact pair.billed r.soft
  obtain ⟨y, e, s, g, b⟩ := h.run (tab_step r _) c
  let a : ℋ TenF := (uDraftOn k).dacc d.1 - f
  have p : wheel.Force (tab u 0.5) a := ⟨_, pair.error.acc⟩
  refine ⟨y, -a-e, s.mono (tab_two _ (by norm_num)),
    p.neg.sub (g.mono (tab_two _ (by norm_num))), b.paid.congr ?_⟩
  intro x _ _
  evt []
  simp only [display, a, comp_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  abel

/-- Get the rough solver: ascend (saturating just rough witnesses
of solvability) with slow forces as remainders. -/
theorem response_red (r : K.g.StepEnv w) {f : ℋ TenF} (hf : Challenge w f) :
    Response k w (driver k) f := by
  have m := h.driver_artist.medium r
  apply h.respond h.driver_artist r hf
  apply m.ascend id (fun i => i.blank) (display k)
    (fun b => wheel.Force (tab w b)) 0 (fun s => h.display_force s)
  · have p : wheel.Force w (align k f) := h.align_split hf
    refine ⟨_, p.mono (tab_zero _), m.free ?_⟩
    evrw [h.display_align (u := f)]
    simpa using Blank.zero
  · intro b v l t _
    obtain ⟨y, z, s, a, e⟩ := h.repair (tab_step r _) t
    exact ⟨z, a.mono (tab_two _ (by linarith only)), y,
      s.mono (tab_two _ (by linarith only [l])), e.paid⟩

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
