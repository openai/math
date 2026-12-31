module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Stripe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Bandstand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Stability
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI

/-!
# Still: the warp for all forward estimates

* `station_split`: the station meets our witness requirements. This file
  sees the choice `stillPart`; subsequently abstract.
* `ref_stable`, `ref_exact`: reference solution of the voice system; in
  particular `still_aligned` (frame equation).

These are the inputs for the positive-order plots in `Beat` and beyond.
The full `StillFacts` are established only later (`still_facts`, after trim).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped EvRW

open Wedge Cyl ER Gauge Set Topology _root_.Filter _root_.Function
open scoped Accelerate

variable [Epoch]

attribute [local instance] Setup.ready Setup.ladder Setup.stock

variable [Setup]

/-! ## Regularity budgets -/

theorem budgets :
    10^20 ≤ root ∧ 10^20 * cfg.D ≤ root ∧
    cfg.N + 3 ≤ cfg.arity ∧ cfg.arity ≤ cfg.W ∧ 100 * cfg.W ≤ root := by
  rw [show root = cfg.r from rfl]
  unfold Source.Config.arity Source.Config.W
  cases Setup.ready
  omega

/-- Arithmetic with the regularity budgets. -/
scoped macro &"room" : tactic =>
  `(tactic| (have := budgets; (try dsimp only [kRem, kAcc, kAux]); norm_cast <;> omega))

theorem arity_rem : (cfg.arity : ℕ∞) ≤ kRem := by room

/-! ## Anchor preparation

Use the core extension `stillPart` as witness for both `deck.G` (station metric
in aligned variables) and `still.rem` (same with cusp subtracted). The station
split and replacement lemmas give the tail estimates for this choice of witness,
as there's exact agreement under the band. Also have global ordinary control of
the witness through many derivatives (from station and core aperture); thus
also Temporal margin in the shrinking zone by agreement on the axis.
-/

/-- Frozen settings from the base part of the law. -/
def f₀ : ℋ Frozen := deck.law.base

/-- Reference voice curve. -/
def voices₀ : ℋ (ℝ → Source.Voices cfg) := fun t ↦ (deck.slots t).2

omit [Epoch] [Setup] in
theorem tube_dom {y : ℋ (X 4)} (hy : Ev (y ∈ tube 1)) :
    ordinary.Dom (X.tail y) 1 :=
  Dom.of_le (by evt [hy]; rw [abs_one]; exact (norm_le_len _).trans hy)

theorem sound : Ev (drum 100).Sound := Setup.nominal.tidy.sound

theorem deck_low {y : ℋ (X 4)} (hy : Ev (y ∈ (drum 100).full)) :
    ordinary.Sym kRem deck.G y 1 1 ∧ ordinary.Safe {g | Temporal (unpack g)} (deck.G y) := by
  have hp : Ev (deck.phi y ∈ tube 1) := by
    evt [hy, (StationBounds.pose_safe (y 0)).mem] with hy hv
    exact (Source.chart_mem_tube (p := deck.pose) (x := y) hv (by norm_num)).mpr hy.1
  have hd : ordinary.Drift kRem deck.phi y 1 1 :=
    (Source.chart_drift (z := deck.pose) (x := y)
      (StationBounds.pose _) (StationBounds.pose_safe _)).1
  have hg := StationBounds.g .inner _ hp
  exact ⟨hg.comp hd.fits_one, Safe.preimage hg.val.safe_univ_ord
    (f := unpack) continuous_unpack
    (StationBounds.safe .inner _ hp)⟩

theorem core_repair : Tail.GoodRepair ordinary (drum 100).core :=
  Setup.nominal.tidy.core_other

theorem still_regular (y : ℋ (X 4)) :
    ordinary.Sym ↑(48 * root / 100 : ℕ) stillPart y 1 1 := by
  refine Tail.sym_extend_past core_repair Dom.refl (Ev.all Tail.Past.univ)
    (f := deck.G) (w := 1) (fun _ _ _ _ ↦ Dom.refl) ?_ ?_ y (Ev.all trivial)
  · refine Ev.forall_iff.mpr fun _ ↦ Ev.imp_iff.mpr fun hx ↦ ?_
    exact (deck_low (hx.mono fun hx ↦ hx.1.1)).1.uc.continuous.mono fun h ↦ h.continuousWithinAt
  · intro x hx
    apply (deck_low (hx.mono fun hx ↦ (interior_subset hx.1).1)).1.lower
    room

theorem plain_good : GoodSlow K.g Spool.plain.slow := Spool.plain_ok.good Setup.rims

theorem wedge_axis (t : ℋ ℝ) :
    Ev (X.cons t focus ∈ (drum 100).wedge) :=
  sound.mono fun h ↦ h.axis_mem_wedge _

theorem zone_axis (t : ℋ ℝ) :
    Ev (X.cons t focus ∈ Spool.plain.slow.zone) :=
  plain_good.zone_axis.mono fun h ↦ interior_subset (h _)

omit [Setup] in
theorem zone_subset [Cur] (hs : (drum 100).Sound) :
    Spool.plain.slow.zone ⊆ (drum 100).cove (20 * (drum 100).tail) :=
  hs.cove_mono (show (drum 100).tail ≤ _ by linarith only [hs.tail_pos])

omit [Epoch] [Setup] in
theorem off {φ : ℋ Source.Profile} (h : Tail.Contained K.g φ) : Ev (0 ∉ tsupport φ) := by
  rw [Ev.not_iff]
  intro he
  have := h.off 0 he
  change K.g.Dom _ ‖(0 : X 2)‖ at this
  exact Ev.const_iff.mp (this.ne_of_ne (Ev.all one_ne_zero)) (norm_zero)

omit [Setup] in
theorem cusp_under [Cur] (hs : (drum 100).Sound)
    {φ : Source.Profile} (hf : Tail.FitsLow (drum 100) φ) (ho : 0 ∉ tsupport φ)
    {y : X 4} (hy : y ∈ Spool.plain.slow.under) (g : Ten ℝ) (s : Source.Slots cfg) :
    Source.cusp g s rates Δ (fun _ ↦ φ) (y 0) (X.tail y) = 0 := by
  by_cases hp : X.tail y = focus
  · refine Source.cusp_eq_zero (fun _ ↦ ?_)
    have he (x : ℝ) : dil rates x 0 = 0 := by ext; simp [dil]
    simpa [hp, Source.locate, he] using ho
  · exact ((Tail.silent_lo hs.center hs.weights hp hy.2).self_of_nhds
      cfg (fun _ ↦ φ) (fun _ ↦ hf) Δ).2 g s

theorem rem_still : Ev (still.rem = deck.tail) := by
  evt [Setup.anchored] with h
  unfold Aug.Play.tail Aug.Play.cusp
  rw [show deck.L = Δ from h.period, show deck.rates = rates from h.rate]
  rfl

theorem station_split :
    Spool.plain.Tiny 1 still stillPart ∧
    Splits K.g Spool.plain.slow kRem (Source.m rates) 1 deck.G stillPart := by
  have h := Setup.nominal.splits Setup.flat plain_good Setup.clear
  have no_cost (n : ℝ) : K.g.Dom (1 * 1 ^ ⌈n⌉₊ : ℋ ℝ) 1 := by simpa using Dom.refl
  have hg : Splits K.g Spool.plain.slow kRem (Source.m rates) 1 deck.G stillPart :=
    (h.1.canonical plain_good (fun _ _ _ ↦ Dom.refl)).mono fun _ ↦ no_cost _
  have h2 : Ev (EqOn still.rem stillPart Spool.plain.slow.under) := by
    evt [hg.agrees, sound, Setup.nominal.fits, off Setup.nominal.contained] with h1 hs hf ho
    intro y hy
    rw [← h1 hy]
    exact sub_eq_self.mpr (cusp_under hs hf ho hy _ _)
  have hr : Split K.g Spool.plain.slow kRem nTail 1 still.rem := by
    evrw [rem_still]
    exact h.2
  have hw := hr.replace plain_good (fun y ↦ (hg y).regular) h2
  refine ⟨⟨fun t ↦ (Setup.clear.slots t).fst, hw.mono (fun _ ↦ no_cost _), ?_⟩, hg⟩
  exact ⟨Setup.nominal.fits, Setup.nominal.contained, fun y _ ↦ Setup.nominal.profile y⟩

theorem still_safe {y : ℋ (X 4)} (hy : Ev (y ∈ Spool.plain.slow.zone)) :
    ordinary.Safe {g | Temporal (unpack g)} (stillPart y) := by
  let x : ℋ (X 4) := X.cons (y 0) focus
  have hx := deck_low ((wedge_axis (y 0)).mono fun h ↦ h.1)
  have he : Ev (deck.G x = stillPart x) := by
    evt [station_split.2.agrees, plain_good.under_axis] with h a
    exact h (a _)
  apply (hx.2.congr he).perturb Desk.open_temporal
  simp only [dist_eq_norm_sub]
  rw [← cv_zero_iff]
  have hl : ordinary.Dom (stillPart y - stillPart x) (1 * ‖y - x‖) := by
    apply dom_segment
    intro z _
    have h1 : (1 : ℕ∞) ≤ ↑(48 * root / 100 : ℕ) := by room
    refine ⟨(still_regular z).uc.diff h1, fun i ↦ ?_⟩
    simpa using! (still_regular z).bound [i] h1
  apply hl.cv_zero
  apply Dom.cv_zero _ Setup.rims.patchCv
  apply Dom.of_le
  evt [sound, hy] with hs hy
  have hb := hs.cove_rel (zone_subset hs hy)
  have hd : y - x = X.cons ((y 0) - (y 0)) (X.tail y - focus) := by
    rw [X.cons_sub, X.cons_tail]
  simpa [hd, X.norm_cons] using! hb.le.trans (le_abs_self _)

/-! ### Velocity insensitivity to the singular tail

Because the under-set is thick up to the axis, lab tapes there use only
the witness. We can apply this even without joint regularity: one
configuration and one time at a time.
-/

section
omit [Setup]

/-- Bridge across a change of metric by tape equality. Applied in lab coordinates. -/
abbrev Bridge (g h : TenF) (x : X 4) : Prop := JEq x cfg.arity g h

theorem Bridge.usable {g h : TenF} {f : Frozen} {t : ℝ} {s : Source.Slots cfg}
    (hb : Bridge g h (s.pose.event t)) (hu : Source.Usable cfg.arity f h rates t s) :
    Source.Usable cfg.arity f g rates t s := by
  refine ⟨hu.good, hu.valid, ?_, hb.left, hu.data⟩
  unfold tensor
  rw [hb.value]
  exact hu.temporal

theorem Bridge.velocity {g h : TenF} {f : Frozen} {t : ℝ} {s : Source.Slots cfg}
    (hb : Bridge g h (s.pose.event t)) (hu : Source.Usable cfg.arity f h rates t s) :
    Source.velocity f g rates t s = Source.velocity f h rates t s := by
  rw [Source.velocity_eq (hb.usable hu), Source.velocity_eq hu, hb.tape le_rfl]

theorem stable_of_bridge {g h : ℋ TenF} {T : ℋ ℝ} (s : ℋ (ℝ → Source.Slots cfg))
    (hu : Ode.UStable K.g (fun t ↦ Source.voiceLin f₀ h rates t (s t).1) T)
    (hb : Ev (∀ t, Bridge g h ((s t).pose.event t) ∧
      Source.Usable cfg.arity f₀ h rates t (s t))) :
    Ode.UStable K.g (fun t ↦ Source.voiceLin f₀ g rates t (s t).1) T := by
  have e : Ev ((fun t ↦ Source.voiceLin f₀ g rates t (s t).1) =
      fun t ↦ Source.voiceLin f₀ h rates t (s t).1) := by
    evt [hb]
    funext t
    exact congrArg (fun u ↦ fderiv ℝ u 0) (funext fun w ↦ congrArg Prod.snd
      (Bridge.velocity (s := ((s t).1, w)) (hb t).1 ((hb t).2.change w)))
  evrw [e]
  exact hu

def Thick : ℋ Prop :=
  ∀ t, X.cons t focus ∈ closure (interior Spool.plain.slow.under)

theorem bridge [Cur] (hd : Thick)
    {z : ℝ → Source.Pose cfg} {t : ℝ} (hz : CAt cfg.arity z t) (hv : (z t).Valid)
    {g h : TenF} (hg : CAt cfg.arity g (X.cons t focus))
    (hh : CAt cfg.arity h (X.cons t focus)) (he : EqOn g h Spool.plain.slow.under) :
    Bridge (g ∘ Source.unchart z) (h ∘ Source.unchart z) ((z t).event t) := by
  have e : Source.unchart z ((z t).event t) = X.cons t focus :=
    Source.unchart_chart (x := X.cons t focus) hv
  refine JEq.pre ?_ (Source.unchart_reg hz hv)
  rw [e]
  exact .of_closure hg hh (closure_mono (interior_mono he) (hd t))

end

theorem thick : Ev Thick := by
  evt [plain_good.under_dense, plain_good.under_axis] with hd ha
  exact fun t ↦ hd (ha t)

/-! ### Reference solution

View deck as a Loft and apply voice damping to its conductor, then
transfer to `still` via `stable_of_bridge`.
-/

private def loft : Tail.Loft cfg := ⟨K.g, flatStation, drum 100, deck⟩

private theorem loft_good : loft.Good := ⟨Setup.nominal, Setup.flat⟩

theorem data_low {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym ⊤ f₀.data x (fun _ ↦ 1) 1 :=
  loft_good.settings hx

private theorem leads :
    Ev (∀ t, Source.Usable cfg.arity f₀ deck.g rates t (deck.slots t) ∧
      HasDerivAt deck.slots (Source.velocity f₀ deck.g rates t (deck.slots t)) t) := by
  evt [loft_good.runner_plays] with g
  exact fun t ↦ ⟨(g t).usable.of_le le_self_add, (g t).slots⟩

open Source.Conductor in
private theorem deck_stable (T : ℋ ℝ) :
    Ode.UStable K.g (fun t ↦ Source.voiceLin f₀ deck.g rates t (deck.frame t)) T := by
  constructor
  · evt [loft_good.runner_plays, leads] with g h
    exact fun t _ ↦ voiceA_cont (runs_of_plays (.of_forall g)) (h t).1
  have hκ := Setup.good.pos
  refine ⟨0.01 * cfg.α * rates.κ, by unfold Source.Config.α; positivity, ?_⟩
  intro t _ s hs
  obtain ⟨_, h⟩ := loft_good.secure hs
  simp only [← neg_mul]
  apply Dom.of_ordinary
  apply h.dom_voice
  · exact Safe.const (show rates ∈ {v | Source.Good cfg v} from Setup.good)
  · exact leads.mono fun g x _ ↦ (g x).1
  · intro x _
    exact ((loft_good.g_low (loft_good.ray x)).lower (by room)).tape_dom.safe_univ_ord
  · intro x _
    exact ((loft_good.set_ray x).lower le_top).tape_dom.safe_univ_ord

private theorem still_bridge :
    Ev (∀ t, Bridge still.conf.lab deck.g ((deck.pose t).event t)) := by
  obtain ⟨h, g⟩ := station_split
  rw [Ev.forall_iff]
  intro t
  evt [thick, (StationBounds.pose t).uc _ arity_rem, (StationBounds.pose_safe t).mem,
      (h.rem _).uc (wedge_axis t) _ arity_rem, (g _).uc (wedge_axis t) _ arity_rem,
      h.rem.agrees, g.agrees, Setup.anchored] with hd hz hv hh hg e a anchor
  have hb := bridge hd hz hv hh hg (fun _ hy ↦ (e hy).trans (a hy).symm)
  have e : deck.G ∘ deck.psi = deck.g :=
    funext fun _ ↦ congrArg _ (anchor.host.solves.charts.phi_psi _)
  rw [← e]
  exact hb

/-- On still, the reference voices alongside the frame have zero slot residual. -/
theorem ref_exact : Ev (still.conf.residual rates f₀ voices₀ = 0) := by
  evt [still_bridge, leads] with b h
  funext t
  exact sub_eq_zero.mpr ((h t).2.deriv.trans ((b t).velocity (h t).1).symm)

theorem ref_stable (T : ℋ ℝ) :
    Ode.UStable K.g (still.conf.system rates f₀) T := by
  refine stable_of_bridge deck.slots (deck_stable T) ?_
  evt [still_bridge, leads] with b h
  exact fun t ↦ ⟨b t, (h t).1⟩

theorem still_aligned : Ev still.Aligned := by
  evt [leads, still_bridge] with h b
  funext t
  exact sub_eq_zero.mpr ((h t).2.fst_val.deriv.trans
    (congrArg Prod.fst ((b t).velocity (h t).1).symm))

/-! ## Periodicity -/

omit [Setup] in
theorem cusp_periodic {G : TenF} {s : ℝ → Source.Slots cfg}
    (hg : Cyl.Periodic G Δ) (hs : Function.Periodic s Δ) (φ : Source.Profile) :
    Cyl.Periodic (fun y ↦ Source.cusp (G (X.cons (y 0) focus)) (s (y 0))
      rates Δ (fun _ ↦ φ) (y 0) (X.tail y)) Δ := by
  intro y
  have e : G (X.cons (y 0 + Δ) focus) = G (X.cons (y 0) focus) := by
    simpa [← X.cons_add] using hg (X.cons (y 0) focus)
  simp [X.tail_add, e, hs _, Source.cusp_period]

theorem still_periodic : Ev still.Periodic ∧ Ev (Cyl.Periodic stillPart Δ) := by
  have hg : Ev (Cyl.Periodic deck.G Δ ∧ Function.Periodic deck.slots Δ) := by
    evt [Setup.anchored] with h
    rw [← show deck.L = Δ from h.period]
    refine ⟨fun y ↦ ?_, h.host.solves.periodic.slots⟩
    have he := h.host.solves.charts.phi_shift 1 y
    rw [Int.cast_one, one_mul] at he
    exact (congrArg deck.g he).trans (h.host.solves.periodic.g _)
  constructor
  · evt [hg]
    exact ⟨fun t ↦ congrArg Prod.fst (hg.2 t), fun y ↦ congrArg₂ (· - ·)
      (hg.1 y) (cusp_periodic hg.1 hg.2 still.msg y)⟩
  · obtain ⟨C, hc⟩ := Setup.rims.point
    evt [hg, core_repair.1, hc] with hg h hc
    refine h.periodic (fun y ↦ ?_) hg.1
    have e := hc.echo 100 y
    simp [Drum.core, Drum.cutAt, Drum.below, Drum.full, Drum.rel, Drum.v, Drum.θ, e, tube, rad]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
