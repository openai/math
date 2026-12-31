module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Volume
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailShowcase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteCell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailBelowStage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BoothBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp

-- end internal

/-!
# Mean residual as a macro force

The exterior tells us the field near the axis; here we need genuine
wedge-smoothness, even a force in lab coordinates.

1. Near the axis the mean residual has a smooth regular part (`cap`)
   plus a tail to order `order c - 1`; see `Cast.gap`.
2. Local to global (`cape`): this and the unit bounds away from
   the axis suffice for wedge-smoothness.
3. Return a force to lab coordinates, preserving these estimates.
   This includes regularization through the wedge boundary; as
   usual we only ask it to match requirements in the wedge off-axis.

Result: `Fits.macro_force`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped Accelerate -- internal

noncomputable section

-- begin internal

section

open ER Stem Gauge Set Filter Topology Veil

variable {c : Source.Config} {j : Job c} {G : Gauge} {I : Set ℝ}

/-!
## Exterior force in the mean mode

In a narrow disk around the axis:

* Regular part (`cap`): a coefficient of the pedal's regular force
  (with sign). Unit bounds on the full disk.
* On the exterior: compare to the actual required coefficient of mean
  force. Crucially, we can test this difference on plots *after division*
  (`response`, using lower-degree vanishing).
* The difference vanishes on the lower sector (`quiet_closed`); the ribbon
  is there purely regular.
* Elsewhere it has high order by the wave expansion (`Cast.gap`).
  The fast amplitude terms drop out at linear order in the mean.

`Median`: setting for these identities. `Cast`: expenses on a given lid.
-/

section
open Band
variable {a : Tone} {d : ℝ} {v : j.Venue} {pin : Bool}

namespace Band.Fits
variable {P : Panel} {B : Plot} {x : Pt}

private lemma trace (P : Panel) (x : Pt) :
    ((P.base x).G, (P.base x).g) = (P.g 0 x, P.g 0 x) := by
  congr 1
  change P.g 0 x + (0 : ℝ) • _ = _
  simp

theorem factor (hg : P.g 0 = j.base.pull) : weight (P.base x) = j.factor x := by
  change wt ((P.base x).G, (P.base x).g) = _
  rw [trace, hg]
  rfl

lemma inv (h : Fits a.tick x P B) (ht : Temp (P.g 0 x)) (θ) :
    CAt ⊤ (fun p => (weight (B.pen θ p x))⁻¹) 0 := by
  let f := fun p => ((B.pen θ p x).G, (B.pen θ p x).g)
  have u := at_p h.metric.smooth
  have hf : CAt ⊤ f 0 := u.prodMk (u.add (((h.slot .p).reg θ).smul (at_p (h.amp 0 θ).smooth)))
  have hz : f 0 ∈ bothMet := by
    unfold f
    rw [h.base, trace]
    exact ⟨ht, ht⟩
  exact (wt_inv _ hz).comp _ hf

end Band.Fits

namespace World

/-- Local regular part. -/
def cap (w : World j) (a : Tone) : TenF :=
  -tc a.tick (w.log.pedal j).F

/-- Plotted wave discrepancy: average the divided residual minus
the pedal's force. -/
def motion (w : World j) (a : Tone) : Lane (Ten ℝ) :=
  fun p x => avg a.tick (fun θ => (w.fan a.tick).plot.divided θ p x - (w.log.pedal j).F p x)

/-- `q` is the mean-mode force, connected to the panel by `load`. -/
structure Median (v : j.Venue) (pin : Bool) (a : Tone) (d : ℝ)
    (w : World j) (q : TenF) : Prop extends Ticket v pin a.tick w where
  mode : a.k = 0
  collar : Collar j d
  lit : Lit a.tick w d
  low (t : Tone) : t.tick < a.tick → Wave v w t
  smooth_q : COn ⊤ q j.arena
  load : EqOn q (w.extPanel.force j a) v.exterior

variable [c.Ready]

namespace Median
variable {w : World j} {q : TenF} (h : Median v pin a d w q) {x : Pt}
include h

omit [c.Ready] in
lemma foot : w.extPanel.g 0 = j.base.pull :=
  congrArg Chord.metric h.neat.base

lemma crank (hs : x ∈ shore d) :
    CAt ⊤ (Function.uncurry (w.log.pedal j).F) (0, x) :=
  (localF_smooth _ (h.card.pedal_true h.collar hs)).comp
    (f := Function.uncurry (w.log.pedal j).jet) (0, x) (h.card.pedal_smooth (h.collar.in_tube hs))

lemma c_cap (hs : x ∈ shore d) : CAt ⊤ (w.cap a) x :=
  (reg_plotCoeff (h.crank hs) _).neg

/-- Compare the force to its regular part. -/
lemma response (hx : x ∈ v.exterior) (hs : x ∈ shore d) :
    q x - w.cap a x = -tc a.tick (w.motion a) x := by
  have ht : Temp (w.extPanel.g 0 x) := by rw [h.foot]; exact h.ground.temporal hx.1
  have hf := h.fan hx h.lit hs
  have hw t ht' := (h.wave t).mp (h.low t ht') _ hx
  rw [h.load hx, Panel.force, cap, Pi.neg_apply, smul_neg, ← neg_sub',
    ← Band.Fits.factor h.foot, hf.mean_wave h.mode hw (hf.inv ht) (at_p (h.crank hs))]
  rfl

omit [c.Ready] in
lemma noise_zero (hx : x ∈ below j) (n θ p) :
    (w.fan a.tick).amp n θ p x = 0 := by
  have ha := cove_exterior h.ground h.sound ⟨hx.1.1, below_arena h.ground hx⟩
  have hf := free_tubes h.ground h.sound hx.1.1 (free_below h.ground hx)
  have hz (t) : w.extPanel.a t x = 0 :=
    (h.dark _ ha (fun ht => hf (Job.Venue.rays_tubes _ ht)) t).self_of_nhds
  change packets _ _ _ _ _ = _
  simp [packets, steps, hz]

lemma quiet (hx : x ∈ interior (below j)) (hs : x ∈ shore d) :
    q x = w.cap a x := by
  have hb := interior_subset hx
  have ha := cove_exterior h.ground h.sound ⟨hb.1.1, below_arena h.ground hb⟩
  rw [← sub_eq_zero, h.response ha hs, neg_eq_zero]
  have hz := h.card.pedal_smooth (h.collar.in_tube hs)
  suffices u : (fun p => w.motion a p x) =ᶠ[𝓝 0] 0 by
    unfold tc
    rw [plotCoeff_congr _ u]
    exact plotCoeff_zero _
  filter_upwards [((at_p hz).continuousAt.eventually
    (open_jet.mem_nhds (h.card.pedal_true h.collar hs)))] with p hp
  have nh := mem_interior_iff_mem_nhds.mp hx
  have eq (θ) : (w.fan a.tick).plot.divided θ p x = (w.log.pedal j).F p x :=
    Ribbon.rest hp
      (eventually_of_mem nh (fun _ hy => h.card.swell_below _ _ hy))
      (fun _ => eventually_of_mem nh (fun _ hy => h.noise_zero hy ..))
  simp only [motion, eq, sub_self, avg_const, Pi.zero_apply]

lemma quiet_closed (hx : x ∈ below j) (hs : x ∈ shore d) :
    q x = w.cap a x := by
  have f := (h.smooth_q _ (below_arena h.ground hx)).continuousAt
  have g := (h.c_cap hs).continuousAt
  apply tendsto_nhds_unique_of_frequently_eq f g
  have r := mem_closure_iff_frequently.mp (below_dense h.ground hx.1.1 hx.2)
  exact (r.and_eventually ((shore_open _).mem_nhds hs)).mono
    fun _ hy => h.quiet hy.1 hy.2

end Median

/-- Budget on a single lid. -/
structure Cast (v : j.Venue) (pin : Bool) (a : Tone) (d : ℝ)
    (G : Gauge) (I : Set ℝ) (w : ℋ (World j)) (q : ℋ TenF) : Prop
    extends Show v pin a.tick G I w where
  median : Ev (Median v pin a d w q)

namespace Cast
open scoped EvRW
variable {w : ℋ (World j)} {q : ℋ TenF} (h : Cast v pin a d G I w q)
  {x : ℋ Pt}
include h

omit [c.Ready] in
lemma collar : Collar j d :=
  Ev.const_iff.mp (h.median.mono Median.collar)

lemma cap (ht : Ev (x 0 ∈ I)) (hs : Ev (x ∈ shore d)) :
    UnitSym G (w.cap a) x := by
  refine (plot_est (f := Function.uncurry (w.log.pedal j).F) ?_ a.tick).neg
  simpa only [Sum.elim_one_one] using h.sustain.pedal_F ht h.collar hs

omit h in
lemma inverse (hg : Ground j) (hx : Ev (x ∈ j.D.wedge))
    (u : UnitSym G j.base.pull x) :
    UnitSym G (fun y => (j.factor y)⁻¹) x := by
  obtain ⟨g, hc, ht⟩ := (hg.deck.pull_origin (hx.mono fun m => m.1.1)).2
  exact (u.prodMk u).smooth wt_inv
    (Cv.safe (hc.prodMk_nhds hc) (open_both.mem_nhds ⟨ht, ht⟩))

omit [c.Ready] in
lemma dense (hx : Ev (x ∈ v.exterior)) :
    Ev (x ∈ closure (interior v.exterior)) :=
  hx.mono fun e => h.scene.sound.exterior_dense h.scene.ground.deck e

lemma warm (hx : Ev (x ∈ v.exterior)) (ht : Ev (x 0 ∈ I)) (p : Point.Warm j G x) :
    UnitSym G q x := by
  have hp := h.tame (hx.and ht) p
  have hm := hp.g 0 (by rw [Tone.tick_zero]; exact Tick.zero_le _)
  evrw [h.median.mono Median.foot] at hm
  have hi := inverse p.ground (p.here.mono And.left) hm
  have hf := hp.force (t := a) hi le_rfl
  refine hf.via_thick (UCAt.of_ev ?_) (h.dense hx) ?_
  · evt [h.median, p.here] with m e
    exact m.smooth_q _ e
  exact h.median.mono fun m => .of_forall fun y hy => (m.load hy).symm

lemma cold {z : Center j G} (ha : z.Active)
    (hx : Ev (z.y ∈ v.exterior ∧ z.y 0 ∈ I)) :
    z.glass.Hit (w.motion a) (z.d ^ (Tail.order c - 1)) := by
  have m := h.mast ha (hx.mono And.right)
  have test : Test z.glass (w.fan a.tick) := by
    refine m.test (step_order fun t _ => ?_)
      (fun _ _ => packet_order _ fun t _ => (Center.costs ha).mp (h.amp t _ hx))
    have r := h.phase t _ hx
    evrw [z.cost_eq ha] at r
    exact r
  exact test.mean (k := a.tick) z.room.late m.swell.wave
    (.all fun [Cur] _ _ _ => avg_packets_hot _ _ _ _)

/-- On an exterior inside the disk: mean force discrepancy has the
high order. Pay at small depth by the plot test; transfer by Taylor
extraction and agreement on the thick set. -/
lemma gap (ht : Ev (x 0 ∈ I)) (hs : Ev (x ∈ shore d)) (he : Ev (x ∈ v.exterior)) :
    G.Sym ⊤ (q - w.cap a) x (j.cost x) (j.ρ x ^ (Tail.order c - 1)) := by
  have p : Point j x := ⟨h.scene.ground, he.mono And.left⟩
  refine p.warm_cold (fun u => (h.warm he ht u).sub (h.cap ht hs)) ?_
  rintro z ha rfl
  have b := plot_est (h.cold ha (he.and ht)) a.tick
  refine b.neg.via_thick (UCAt.of_ev ?_) (h.dense he) ?_
  · evt [h.median, he, hs] with m e s
    exact (m.smooth_q _ e.1).sub (m.c_cap s)
  · evt [h.median, hs] with m s
    exact eventually_of_mem ((shore_open _).mem_nhds s) fun _ hz hy =>
      (m.response hy hz).symm

end Cast
end World

end

open Tail

/-!
## Tail estimate

Local to global for a tail split (`cape`). Exploit that a piece
with unit estimates throughout the wedge automatically qualifies
(even though the regular part is required over a whole cove).
-/

section
open Cyl
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit estimates on the wedge suffice by extension and congruence. -/
theorem ws_of_wedge {b : ℝ} [CompleteSpace E] {f : ℋ (Pt → E)}
    (hg : Ground j) (hi : Past I)
    (hf : ∀ x : ℋ Pt, Ev (x ∈ j.D.wedge ∧ x 0 ∈ I) → UnitSym G f x) :
    WSmooth G j.D I 1 b f := by
  have hc : Ev (ContinuousOn f {x | x ∈ j.D.wedge ∧ x 0 ∈ I}) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
      ((hf x hx).uc 0 le_top).mono fun h => h.continuousAt.continuousWithinAt
  have hr := (hg.tidy (G := G)).wedge
  have h : WSmooth G j.D I 1 b (extend j.D.wedge f) :=
    .of_regular fun x hx =>
      sym_extend_past hr .refl (Ev.all hi) (fun _ _ _ _ => .refl) hc
        (fun x hx => (hf x (hx.mono fun h => ⟨interior_subset h.1, h.2⟩)).lower le_top)
        x (hx.mono And.left)
  exact h.congr hg.tidy (Ev.all hi) (hr.1.mono fun h _ _ hx _ => h.eqOn _ hx)
    (fun x hx => (hf x (hx.mono fun h => ⟨h.2.1, h.1⟩)).uc)

variable {d : ℝ}

/-- Static spatial cutoff. -/
private theorem lamps (hd : 0 < d) (G : Gauge) :
    ∃ φ : Pt → ℝ,
      (∀ x : ℋ Pt, bounded x → UnitSym G φ x) ∧
      (∀ x : ℋ Pt, near x → Ev (φ =ᶠ[𝓝 x] 1)) ∧
      (∀ x, x ∉ shore d → φ =ᶠ[𝓝 x] 0) := by
  let f : ContDiffBump focus :=
    ⟨_, _, half_pos (half_pos hd), half_lt_self (half_pos hd)⟩
  refine ⟨fun x => f (X.tail x), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hx.exists_cv
    exact (Drift.id.clm (X.tailL 3)).smooth (fun _ _ => f.contDiff.contDiffAt) (Cv.safe ha univ_mem)
  · intro x hx
    evt [hx.ev f.eventuallyEq_one.eventually_nhds] with h
    exact (X.tailL 3).continuous.continuousAt.eventually h
  · intro x hx
    suffices h : X.tail x ∉ tsupport f from
      (X.tailL 3).continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
    rw [f.tsupport_eq]
    intro e
    apply hx
    change ‖X.tail x - focus‖ < d
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.mp e).trans_lt (half_lt_self hd)

/-- No singularity away from the axis. -/
def Remote (j : Job c) (G : Gauge) (I : Set ℝ) (f : ℋ (Pt → E)) : Prop :=
  ∀ x : ℋ Pt, Ev (x 0 ∈ I) → Ev (x ∈ j.arena) → ¬near x → UnitSym G f x

lemma away_punct (hg : Ground j) {x : ℋ Pt} (hx : ¬near x) : Ev (x ∈ j.D.punct) :=
  Ev.not_iff.mpr fun h => hx
    (cv_const.congr_ev (h.mono fun e => (e.trans hg.deck.sound.center).symm))

lemma Ground.remote_land (hg : Ground j) {x : ℋ Pt} (hx : Ev (x ∈ j.arena)) (hn : ¬near x) :
    Land j x := by
  obtain ⟨n, y, hy, h⟩ := hg.recenter x (hx.mono And.left)
  refine ⟨n, y, ⟨hy, fun e => hn ?_⟩, h⟩
  simpa only [Job.echo_tail, e, hg.deck.sound.center] using
    h.post X.continuous_tail.continuousAt

/-- Local to global via cutoff. -/
theorem cape [CompleteSpace E] {f a : ℋ (Pt → E)} {b : ℝ}
    (hg : Ground j) (hi : Past I) (hd : 0 < d)
    (away : Remote j G I f)
    (reg : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → Ev (x ∈ shore d) → UnitSym G a x)
    (low : Ev (EqOn f a (below j ∩ shore d)))
    (gap : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → Point j x → near x →
      G.Sym ⊤ (f - a) x (j.cost x) (j.ρ x ^ b)) :
    WSmooth G j.D I 1 b f := by
  obtain ⟨φ, smooth, core, rest⟩ := lamps hd G
  have ha : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → bounded x → UnitSym G (φ • a) x := by
    intro x ht hx
    by_cases h : Ev (x ∈ shore d)
    · exact (smooth x hx).scale (reg x ht h)
    exact Sym.zero.congr ((Ev.not_iff.mpr h).mono fun h =>
      (rest _ h).mono fun y hy => by simp [hy])
  suffices h : WSmooth G j.D I 1 b (f - φ • f + φ • f) by simpa only [sub_add_cancel] using h
  apply WSmooth.add
  -- Outer piece: unit estimates.
  · refine ws_of_wedge hg hi fun x hx => ?_
    have hw := hx.mono And.left
    by_cases h : near x
    · exact Sym.zero.congr ((core x h).mono fun h => h.mono fun y hy => by simp [hy])
    have hf := away x (hx.mono And.right) (hw.and (away_punct hg h)) h
    exact hf.sub ((smooth x (wedge_bounded hw)).scale hf)
  -- Inner piece: use the cutoff regular part (paid for in `ha`).
  · refine split_full hg (s := 1) ha ?_ ?_
    · intro x hx
      evt [low, hx]
      by_cases h : x ∈ shore d
      · exact congrArg (φ x • ·) (low ⟨hx, h⟩)
      simp [(rest _ h).self_of_nhds]
    intro x ht p
    simp only [one_mul]
    by_cases h : near x
    · exact (gap x ht p h).congr ((core x h).mono fun h => h.mono fun y hy => by simp [hy])
    -- Away from the axis the gap estimate requested here
    -- follows even by estimating each term at unit cost.
    have u : Point.Warm j G x := by
      have mild : ¬Cv (j.ρ x) 0 := mt p.close h
      rw [cv_zero_iff, not_not] at mild
      exact ⟨p, mild.of_ordinary.trans Dom.refl.norm⟩
    exact u.unit.mpr (((smooth x p.bd).scale (away x ht p.here h)).sub (ha x ht p.bd))

open World
variable [c.Ready] {v : j.Venue} {pin : Bool} {a : Tone}

/-- The mean residual as a tail force. -/
theorem World.Cast.ws {w : ℋ (World j)} {q : ℋ TenF}
    (h : Cast v pin a d G I w q) (away : Remote j G I q) :
    WSmooth G j.D I 1 (order c - 1) q := by
  refine cape h.scene.ground (Ev.const_iff.mp (lid_past h.sustain.lid)) h.collar.pos away
    (fun _ => h.cap) (h.median.mono fun m _ hx => m.quiet_closed hx.1 hx.2) ?_
  intro x ht p hx
  refine h.gap ht (disk hx h.collar.pos) ?_
  evt [near_cove p.ground hx, p.here] with hc ha
  exact cove_exterior p.ground h.scene.sound ⟨interior_subset hc, ha⟩

end

/-! ## Returning an aligned mean force to the lab -/

namespace Ground
open scoped Source.Config
open Booth

variable [c.Ready] (hg : Ground j)

/-- Change *to* lab components of a covariant 2-tensor, as a function of *aligned* coordinates. -/
private def push (j : Job c) (x : X 4) :=
  carryTensor (jac j.base.phi x).inv

private def align (j : Job c) (q : TenF) : TenF :=
  fun x => push j x (q x)

include hg

private lemma push_periodic : Cyl.Periodic (push j) j.root.L := by
  intro x
  exact congrArg (fun (m : Mat 4) => carryTensor m.inv) (jac_echo hg.deck.play_charts.phi_shift_one x)

private lemma det_nonzero (x) : (jac j.base.phi x).det ≠ 0 :=
  (hg.deck.play_charts.phi_det le_top x).ne'

private lemma push_c (x) : CAt ⊤ (push j) x :=
  ((jac_reg ((hg.deck.play_charts.phi_reg x).lower le_top)).matInv
    (hg.det_nonzero x)).thenPost (carryTensor_cat _)

private lemma push_back (q : TenF) :
    EqOn (pullTen j.base.phi (j.root.patchForce j.D (align j q))) q j.arena := by
  intro x hx
  have h := hg.det_nonzero x
  have e := @carryTensor_inv (jac j.base.phi x).inv (by simpa using h) (q x)
  have hz : j.root.patchForce j.D (align j q) (j.base.phi x) =
      align j q x := hg.deck.patch_eq _ hx
  rw [carryTensor_eq, hz]
  simpa only [Mat.inv_inv h] using! e

private lemma align_ws {G : Gauge} {I : Set ℝ} {q : ℋ TenF}
    (hi : Past I) (hq : WSmooth G j.D I 1 (order c - 1) q) :
    WSmooth G j.D I 1 (order c - 1) (align j q) := by
  have hp : WSmooth G j.D I 1 (order c - 1) (push j) :=
    ws_of_wedge hg hi fun x hx =>
      hg.push_periodic.sym_tube hg.deck.good.pos (fun x _ => hg.push_c x)
        (hx.mono fun h => h.1.1.1)
  have hb : 0 ≤ order c - 1 :=
    sub_nonneg.mpr (le_add_of_le_of_nonneg (by budget c []) (by unfold Source.Config.α; positivity))
  simpa only [one_mul] using! hp.bilin hq (Ev.all hg.deck.sound) hb (ContinuousLinearMap.id _ _)

/-- Read the aligned tensor as one in lab components;
wedge-smoothness is stable by `align_ws`. Patch it through
the axis and out beyond the wedge, then compose into lab. -/
theorem return_force {K : Scale} {late : Bool} {q : ℋ TenF}
    (hp : late = false → Ev (∀ x ∈ j.arena, ∀ n, q (j.echo n x) = q x))
    (hv : late = true → Ev (∀ x ∈ j.arena, x 0 ≤ 0 → q x = 0))
    (smooth : Both K (fun G I => WSmooth G j.D I 1 (order c - 1)) q) :
    ∃ f : ℋ TenF, MacroForce j K late f ∧
      Ev (EqOn (pullTen j.base.phi f) q j.arena) := by
  have h := hg.align_ws .univ smooth.now
  obtain ⟨m, bd, cb⟩ := hg.deck.patch_cb h
  refine ⟨_, ⟨?_, ⟨m, Scale.Bd.zero_iff.mpr bd, cb⟩, ⟨?_, ?_⟩⟩, .all (fun hx => hg.push_back _ hx)⟩
  · cases late
    · evt [hp rfl] with hp
      apply hg.deck.patch_periodic
      intro x hx
      have e := hp x hx 1
      simp only [Job.echo, Int.cast_one, one_mul] at e
      rw [align, hg.push_periodic x, e]
      rfl
    · evt [hv rfl] with hv
      refine fun x hx => hg.deck.patch_zero x fun y hy t => ?_
      rw [align, hv y hy (t.trans hx), map_zero]
  · exact hg.deck.patch_smooth (Ev.all .univ) (.one _ le_rfl _) h
  · evt [smooth.classic] with hc
    intro l
    exact hg.deck.patch_smooth (Ev.all (.Iio l)) (.one _ le_rfl _) (hg.align_ws (.Iio _) (hc l))

end Ground
end

-- end internal

namespace Track
open ER Set World Veil

variable {c : Source.Config} [c.Ready] {j : Job c} {s : Track j} {w : ℋ (World j)}
variable (hs : Fits s)
include hs

/-- [V] K: assuming lower equations, trench through this tick,
and prescribed port reads, we can realize the given residual
as a macro force. We only ask that it be a panel residual on the
exterior; the unit bounds (`hb`) away from the axis and the
echo/support condition are asked on the entire punctured wedge. -/
public theorem Fits.macro_force (hw : s.Healthy w)
    (a : Tone) (ha : a.k = 0)
    (hd : ∀ t ≤ a.tick, Dug s.K w t)
    (hr : ∀ t ≤ a.tick, Ev (Reads s.r w t))
    (hl : ∀ l : Tone, l.tick < a.tick → Ev (Wave s.v w l))
    {late : Bool} (q : ℋ TenF)
    (hq : Ev (COn ⊤ q j.arena))
    (hp : late = false → Ev (∀ x ∈ j.arena, ∀ n, q (j.echo n x) = q x))
    (hv : late = true → Ev (∀ x ∈ j.arena, x 0 ≤ 0 → q x = 0))
    (hb : ∀ x : ℋ Pt, Ev (x ∈ j.arena) → Land j x → UnitSym s.K.g q x)
    (he : Ev (EqOn q (w.extPanel.force j a) s.v.exterior)) :
    ∃ f : ℋ TenF, MacroForce j s.K late f ∧
      Ev (EqOn (pullTen j.base.phi f) q j.arena) := /-impl-/ by
  apply hs.ground.return_force hp hv
  have h := hs.showcase hw hd
  obtain ⟨r, hr, lit⟩ := hs.lit hw hr
  have med : Ev (Median s.v s.pin a r w q) := by
    evt [h.now.ticket, lit, ev_tones_lt hl, hq, he] with ticket lit low hq he
    exact ⟨ticket, ha, hr, lit, low, hq, he⟩
  refine ⟨World.Cast.ws ⟨h.now, med⟩ ?_, ?_⟩
  · exact fun _ _ hx hn => hb _ hx (hs.ground.remote_land hx hn)
  -- Also classic (ordinary lid) bounds: exploit the beat.
  have beat : Ev ((∀ x ∈ j.arena, ∀ n, q (j.echo n x) = q x) ∨
      ∀ x ∈ j.arena, x 0 ≤ 0 → q x = 0) := by
    cases late
    · exact (hp rfl).mono Or.inl
    · exact (hv rfl).mono Or.inr
  evt [h.classic, med, beat] with h med beat
  intro l
  refine World.Cast.ws ⟨h l, Ev.all med⟩ ?_
  intro x ht hx hn
  obtain ⟨_, _, hy, hc⟩ := hs.ground.remote_land hx hn
  exact j.sym_lid (j.arena_dense hs.ground.deck) med.smooth_q beat (hx.and ht) hc
    (fun _ => med.smooth_q _ ((j.echo_arena hs.ground.deck _).mpr hy))

end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
