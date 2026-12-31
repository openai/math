module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailMeasureScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Macroscopic correction of the trench ([V] K)

After a solve at the tick we adjust the provisional coefficient by
a genuine variation of the station (in lab coordinates) at fixed rates.
The response to a single Taylor insertion is ordinary differentiation
of the note map.
Its input agrees with the differentiated note of the station along
the actual variation, since
* at the axis the metric derivative gives exactly the inserted coefficient,
* we have enough low regularity there to differentiate the tape,
* the regular-lane convention doesn't change the tape.

Thus the error coefficient is preserved, and the cusp coefficient
changes exactly by the pulled-back cusp variation; high-order tail
estimates just come from the macroscopic variation.

Key theorem `Live.response` (via `Live.pitch`, `Live.error`, `Live.cusp`):
exact response to inserting a variation at a positive tick.
Bounds `tame` and `tail` ensure admissibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Reprise

set_option autoImplicit false

@[expose] public section
noncomputable section

open Aug Tail Veil ER Set Filter Topology Cyl
open scoped Accelerate

variable {c : Source.Config} {j : Job c}

open scoped Source.Config

/-! ### Branch of ordinary plays -/

abbrev packChord (p : Play c) : Chord c :=
  (p.pull, p.slots, p.profile)

/-- At one time, can read from the note. -/
structure Sings (j : Job c) (p : Play c) (t : ℝ) : Prop where
  par : p.par = j.base.par
  L : p.L = j.root.L
  rates : p.rates = j.root.v
  audible : (packChord p).Audible t

namespace Sings
variable {p : Play c} {t : ℝ} (h : Sings j p t)
include h

theorem lab : (packChord p).lab =ᶠ[𝓝 ((packChord p).event t)] p.g := by
  filter_upwards [h.audible.undo] with x hx
  rw [Chord.lab_eq]
  change pullSym _ (pullTen p.phi p.g _) = _
  rw [pullTen_eq]
  exact (hx.2 (p.g _)).trans (congrArg p.g hx.1)

theorem value : ((packChord p).pitch t).value = p.g ((packChord p).event t) :=
  (h.audible.pitch_value h.audible.valid).trans h.lab.self_of_nhds

theorem error (hg : j.Acoustic) :
    ((packChord p).pitch t).error j t = deriv p.slots t - p.velocity t := by
  rw [← h.audible.error_eq hg, Play.velocity, h.par, h.rates]
  exact congrArg (deriv p.slots t - ·) (use_congr (h.audible.lab_use hg) h.lab.symm).2.symm

theorem raw {x : Pt} (hx : x 0 = t) :
    ((packChord p).note j x).raw (X.tail x) = p.cusp x := by
  subst t
  have he : p.ray (x 0) = (packChord p).event (x 0) := (packChord p).ray j _
  simp only [Note.raw, Chord.note, Pitch.column, h.value,
    Play.cusp, he, h.rates, h.L]
  rfl

theorem cusp {x : Pt} (hx : x 0 = t) :
    ((packChord p).note j x).cusp (X.tail x) = Pull.dress p p.cusp x := by
  rw [Note.cusp, h.raw hx]
  subst t
  simp only [Chord.note, h.audible.pitch_J h.audible.valid, X.cons_tail]
  rw [pullSym_apply, Pull.dress, Pull.bi_apply]
  rfl

end Sings

/-! ### Variation -/

variable (j) (u : Feed ℝ) (x : Run c ℝ)

/-- Chord from a variation. -/
def insert : Chord c := (j.base.linPull x, x.slots, u.profile)

/-- Corresponding differential of the dressed cusp; should match
the formal Taylor response. -/
def roll := Pull.dDress j.base x j.base.cusp (j.base.linCusp u x)

abbrev chord (a) := packChord (Pull.line j.base u x a)

theorem zero : chord j u x 0 = j.chord :=
  congrArg packChord (Pull.line_zero j.base u x)

theorem slots (a) : (Pull.line j.base u x a).slots = j.base.slots + a • x.slots := rfl

/-- A single linearized solution with regular profile at fixed rates. -/
structure Live : Prop where
  ground : Ground j
  speed : u.speed = 0
  profile : Source.Valid u.profile
  lin : j.base.Lin univ u x

variable {j u x}

private theorem tape_deriv {E F ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {y : E}
    {n : ℕ} (hf : CAt (↑(n+1 : ℕ)) (Function.uncurry f) (0, y)) :
    HasDerivAt (fun a => tape n (f a) y)
      (tape n (fun z => deriv (fun a => f a z) 0) y) 0 := by
  simp only [← pd_real, ← pd_tape_family () hf]
  exact (hf.tape_joint n (l := 1) (by simp [add_comm])).left.diff1.hasDerivAt

variable [c.Ready]

private theorem spread (c) [Source.Config.Ready c] : (c.arity : ℕ∞) + 1 + 1 ≤ c.W := by
  budget c []

namespace Live
variable (h : Live j u x)
include h
local notation "P" => (Pull.line j.base u x)
local notation "Q" => (chord j u x)

theorem spot (t) : Pull.Spot c.W j.base x (X.cons t focus) :=
  Pull.spot h.ground.deck.host.solves h.lin.reg ⟨h.ground.axis_mem t, trivial⟩

theorem tuned (t) : (insert j u x).Tuned t :=
  ⟨(h.spot t).pull_reg c.two_W c.arity_one_W,
    (h.lin.reg.slots t trivial).lower c.arity_one_W⟩

theorem reg_slots (t) :
    CAt c.W (Function.uncurry fun a => (Q a).slots) (0, t) :=
  ((h.spot t).plot u).slots

theorem reg_phi (y) :
    CAt c.W (Function.uncurry fun a => (P a).phi) (0, y) := by
  refine Pull.plot_phi (q := P) ?_ (h.reg_slots (y 0))
  rw [Pull.line_zero]
  exact h.ground.deck.play_charts.pose_valid _

theorem reg_metric (t) :
    CAt (c.arity+1) (Function.uncurry fun a => (Q a).metric) (0, X.cons t focus) :=
  ((h.spot t).plot u).pull (spread c)

/-- We can differentiate all the way to the tape. The derivative of
pitch along the actual variation is the pitch of the inserted field. -/
theorem pitch (t) :
    HasDerivAt (fun a => (Q a).pitch t) (j.key t (insert j u x)) 0 := by
  rw [h.ground.acoustic.key_pitch (h.tuned t)]
  refine (tape_deriv (f := fun a => (Q a).metric)
    ((h.reg_metric t).lower (by simp))).prodMk ?_
  have e := tape_deriv (f := fun a => (Q a).slots) (n := c.arity+1)
    ((h.reg_slots t).lower (by push_cast; exact spread c))
  have : (insert j u x).slots = fun z => deriv (fun a => (Q a).slots z) 0 :=
    funext fun z => (hasDerivAt_affine (j.base.slots z) (x.slots z) 0).deriv.symm
  rw [this]
  exact e

theorem ready (t) : ((Q 0).pitch t).Ready := by
  rw [zero]; exact h.ground.pitch_ready t

theorem sings (t) : ∀ᶠ a in 𝓝 0, Sings j (P a) t := by
  have r := (h.pitch t).continuousAt.eventually (h.ready t).eventually
  have ht := Chord.ev_tuned (p := Q) ((h.reg_metric t).lower (le_self_add ..))
    ((h.reg_slots t).lower c.arity_one_W)
  filter_upwards [r, ht] with a hr ht
  refine ⟨rfl, rfl, ?_, ⟨ht, hr⟩⟩
  change j.base.rates + a • u.speed = j.base.rates
  rw [h.speed, smul_zero, add_zero]

/-- The error doesn't move to first order: we may rewrite it as the
actual error along the curve and apply the linearized equation. -/
theorem error (t) :
    HasDerivAt (fun a => ((Q a).pitch t).error j t) 0 0 := by
  have hg := h.ground.acoustic
  have hp := h.ground.deck.host
  have hv := (h.lin.residual (mem_univ t) hp.stage hp.solves hp.settings hg.good).neg
  rw [neg_zero] at hv
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [h.sings t] with a ha
  exact (ha.error hg).trans (neg_sub ..).symm

theorem note (y : Pt) :
    HasDerivAt (fun a => (Q a).note j y) (j.stamp y (insert j u x)) 0 := by
  have hg := h.ground.acoustic
  refine (h.pitch (y 0)).prodMk
    ((hasDerivAt_affine (Chord.hear j y j.base.profile)
      (Chord.hear j y u.profile) 0).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_))
  change Chord.sound j y (j.root.profile + a • u.profile) = _
  rw [← Chord.hear_eq hg y (h.ground.deck.good.profile.add (h.profile.smul a)),
    map_add, map_smul]
  rfl

/-- The cusp from lab play is differentiable along the variation,
even at the axis: locally it is read from the note by a smooth map. -/
theorem raw (y : Pt) :
    HasDerivAt (fun a => (P a).cusp y) (j.base.linCusp u x y) 0 := by
  suffices DifferentiableAt ℝ (fun a => (P a).cusp y) 0 from this.hasDerivAt
  have hr := Note.reg_raw (n := (Q 0).note j y) (h.ready _) (X.tail y)
  exact ((hr.diff le_top).comp (g := fun n => Note.raw n (X.tail y)) 0
    (h.note y).differentiableAt).congr_of_eventuallyEq
    ((h.sings (y 0)).mono fun _ hs => (hs.raw rfl).symm)

theorem cusp (y : Pt) :
    HasDerivAt (fun a => ((Q a).note j y).cusp (X.tail y)) (roll j u x y) 0 := by
  have ha : HasDerivAt (fun a => jac (P a).phi y) (jac (j.base.linPhi x) y) 0 :=
    Pull.jac_deriv (f := fun a => (P a).phi) ((h.reg_phi y).lower c.two_W)
  have hb := Pull.bi_deriv ha (h.raw y)
  simp only [Pull.line_zero] at hb
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [h.sings (y 0)] with a hs
  exact hs.cusp rfl

/-- Formal response to the top-coefficient adjustment. -/
theorem response {b d : Logbook c} {z} (hz : 0 < z)
    (hb : b.Readable j z) (hd : d.Readable j z) (he : b.chord 0 = j.chord)
    (hl : ∀ t < z, d.chord t = b.chord t) (hi : d.chord z = b.chord z + insert j u x) :
    d.error j z = b.error j z ∧ d.cusp j z = b.cusp j z + roll j u x := by
  constructor
  · funext t
    rw [(hb.error t).along hz.ne' (hd.error t) hl hi _ (h.pitch t) (h.error t), add_zero]
    rw [zero, he, h.ground.key_eq]
  · funext y
    apply (hb.cusp y).along hz.ne' (hd.cusp y) hl hi _ (h.note y) (h.cusp y)
    rw [zero, he, h.ground.acoustic.stamp_note (h.ground.tuned _) h.ground.deck.good.profile]

/-! ### Temporal behavior -/

theorem periodic
    (hg : Periodic x.g j.base.L) (hs : Function.Periodic x.slots j.base.L) :
    (insert j u x).Periodic j := by
  refine ⟨?_, hs⟩
  have e := (show j.base.Host from h.ground.deck.host).solves.linPull_shift x 1
  rw [Int.cast_one, one_mul] at e
  rw [show x.shift j.base.L = x from Prod.ext (funext hg) (funext hs)] at e
  exact fun _ => congrFun e.symm _

theorem late
    (hg : ∀ y : Pt, y 0 ≤ 0 → x.g y = 0) (hs : ∀ t ≤ 0, x.slots t = 0)
    (hu : u.profile = 0) :
    (insert j u x).Late := by
  refine ⟨fun y hy => ?_, hs, hu⟩
  have e (a) : JEq (y 0) 1 j.base.slots (P a).slots := by
    rw [slots]
    have hb : CAt 1 j.base.slots (y 0) := (h.ground.deck.slots _ trivial).lower le_top
    have hx : CAt 1 x.slots (y 0) := (h.tuned _).slots.lower (by simp)
    refine JEq.of_closure hb (hb.add (hx.const_smul a)) ?_
    have hl : y 0 ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact hy
    refine closure_mono (interior_maximal ?_ isOpen_Iio) hl
    intro t (ht : t < 0)
    simp [hs t ht.le]
  have hp (a) : (P a).pull y = j.base.pull y := by
    have hj : JEq y 1 (P a).phi j.base.phi :=
      (Chord.jets_chart (q := j.chord) (r := Q a) (e a) (h.ground.deck.play_charts.pose_valid _)).1.symm
    have he := (jets_jac (k := 0) hj).value
    rw [Pull.pull_bi, he, Pull.pull_bi]
    refine congrArg _ ?_
    change j.base.g ((P a).phi y) + a • x.g ((P a).phi y) = j.base.g (j.base.phi y)
    rw [hj.value, hg _ (by simpa using hy), smul_zero, add_zero]
  change deriv (fun a => (P a).pull y) 0 = _
  rw [funext hp, deriv_const]

end Live

/-! ### Bounds -/

variable {K : Scale} {G : Gauge} {I : Set ℝ}

section
variable {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)} (hg : Ground j) (hi : Lid I)
    (hx : LinClear G j.root.v j.D j.base I 1 u x)
include hg hi hx

theorem tame
    (hp : Ev (tsupport u.profile ⊆ j.box))
    (hs : ∀ y : ℋ (X 3), G.Sym ⊤ u.profile y 1 1) :
    Chord.Tame j G I (insert j u x) :=
  ⟨hp, hs, hx.slots, (Pull.dressed_line hg.deck hx (lid_past hi)).1⟩

theorem tail : WSmooth G j.D I 1 (order c) (j.base.linPull x - roll j u x) :=
  (Pull.dressed_line hg.deck hx (lid_past hi)).2

end

theorem smooth (hg : Ground j)
    (hx : ∀ l, LinClear ordinary j.root.v j.D j.base (Iio l) 1 u x) :
    COn ⊤ x.g (j.base.phi '' j.arena) ∧ COn ⊤ x.slots univ := by
  refine ⟨?_, fun t _ => ((hx (t+1)).slots t (Ev.all (lt_add_one t))).uc.cAt⟩
  rintro _ ⟨y, hy, rfl⟩
  have h : CAt ⊤ (x.g ∘ j.base.phi) y :=
    ((hx (y 0+1)).lab.ucAt (Ev.all hg.deck.sound) (Ev.all ⟨lt_add_one (y 0), hy⟩)).cAt
  exact Pull.uncompose hg.deck.play_charts h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Reprise
