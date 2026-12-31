module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Chronicle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pipe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts

/-!
# The operators and packets for the payment argument

* Convert between periodic and chamber formulations. Use the
  boiler to power the two comparison waves. Compare the oscillatory
  coefficient table to the difference of the operators, also in
  divergence-form presentation. See `Run.link`.
* Localize the offending odd potential to the individual packets
  (`Start.list`).
* Develop a little calculus of profiles with full-angle veiled
  estimates on the finer seats of a given packet and vanishing off
  its track (see `Sound`). Apply it to the two products in the payment
  argument: this pays for the low frequency certificates, using
  odd averaging in one case (`clash_misses`), and in the other
  (`gong`) providing a key input estimate for frequency gap analysis.
* Position the event cutoff (`badge`), echoing and reducing the
  source estimates to those from a single event (see `Swell.peal`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Ultra Stab.Laser Stab.Laser.Focus WJ Filter Set EAlg House
open Cyl (Fabric)
open Render (VField)
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

open Storm

lemma boiler_eq (b : Bool) (g : Fabric) (d : VField) (A : X → Mat 4 4) :
    Ground.curry (divergenceForm A (tilt (Boiler.Pof b g d)) 0) =
      (Boiler.q b g d A).lc := by
  funext t x
  unfold Ground.curry divergenceForm DivLC.lc Boiler.q Boiler.drift toDiv tilt divA
  dsimp only
  rw [Ground.uncurry_curry]
  change (_, _, _) = (_, (fun i =>
    (Boiler.Pof b g d (tx t x)).b i -
      (∑ j, pd j (Ground.curry (fun y => (Boiler.Pof b g d y).a)).uncurry (tx t x) j i) • 1
      + _), _)
  rw [Ground.uncurry_curry, add_comm]
  rfl

lemma body_germ (b : Bool) (g : Fabric) (d : VField) {x : X} (hx : x ∈ Way.field) :
    Boiler.Pof b g d =ᶠ[𝓝 x] outP b g d :=
  (Way.isOpen_field.eventually_mem hx).mono fun _ e =>
    Boiler.Pof_apply b g d (le_trans (le_of_lt e) (by norm_num))

lemma head_germ (b : Bool) (g : Fabric) {x : X} (hx : x ∈ Way.field) :
    Boiler.aof b g =ᶠ[𝓝 x] outA b g :=
  (Way.isOpen_field.eventually_mem hx).mono fun _ e =>
    Boiler.aof_apply b g (le_trans (le_of_lt e) (by norm_num))

end

namespace Course
variable (c : Course)

abbrev Rim (x : Hy X) := Ev (radius x ≤ c.r)

/-- Actual operator. -/
abbrev P : Hy (X → LC SymIx ℝ) := Boiler.Pof c.b c.H c.site.T

def tor : Hy (X → Drift SymIx) := tilt (Boiler.Pof c.b c.site.g c.site.T)

abbrev actualA : Hy (X → Mat 4 4) := Boiler.aof c.b c.H

abbrev slowA : Hy (X → Mat 4 4) :=
  Boiler.expand c.site.g c.b c.pat.g

/-- Actual principal, reference lower order in divergence form. -/
def Q : Hy (X → LC SymIx ℝ) := divergenceForm c.actualA c.tor 0

/-- Both principal and lower order from reference. -/
def Q₀ : Hy (X → LC SymIx ℝ) := divergenceForm c.slowA c.tor 0

def channel : Roll.Channel SymIx where
  W := c.scale
  T := c.site.period
  r := c.r
  R := c.R
  P := c.P
  Q := c.Q
  Q₀ := c.Q₀

abbrev ref : Hy (X → LC SymIx ℝ) := reference c.site c.b c.pat
abbrev drift₀ : Hy (X → Drift SymIx) := drift c.site c.b

variable {c} {x : Hy X}

lemma Run.inside (g : c.Run) (hx : c.Rim x) : Inside x :=
  (hx.and g.rim).mono fun t => t.1.trans (t.2.2.trans (by norm_num))

lemma Run.field (g : c.Run) (hx : c.Rim x) : Field x := (g.inside hx).field

lemma tor_eq (c : Course) (hx : Field x) : Ev (c.tor x = c.drift₀ x) :=
  hx.mono fun h => tilt_congr (body_germ _ _ _ h)

lemma Run.eq_ref (g : c.Run) (hx : c.Rim x) : Ev (c.Q₀ x = c.ref x) := by
  filter_upwards [hx, g.rim, c.tor_eq (g.field hx)] with _ h r t
  have k : c.slowA =ᶠ[𝓝 x] c.pat.g := Boiler.expand_near _ _ _ (h.trans (r.2.trans (by norm_num)))
  unfold Q₀ divergenceForm
  rw [grad_congr k, k.self_of_nhds, t]
  rfl

variable {σ : Hy (X → X)} {φ : Hy (X → ℝ)}
  {A : Hy (X → Ten ℝ × Ten ℝ)} {r : Hy ℝ}

/-! ## Patching the slow principal coefficient -/

lemma Seat.good (s : c.Seat x r σ φ A) : Ev (GoodA (c.pat.g x)) := by
  have d := s.start.report
  obtain ⟨z, e⟩ := d.view (view s.field)
  have n : NearStd 1 (outU c.b c.desk.raw z) (c.pat.V x) := by
    refine (d.base.U e c.b).of_close ?_
    simp only [dist_eq_norm]
    refine Budget.StrictBound.antitone ?_ c.level_le_sub
    exact s.lamp.mean_gap.value.trans_strict (by ugrow [c.scale.a_sub])
  have h : Ev (Reduced.Good (c.pat.V x)) := by
    refine n.ev (.const _) ?_
    filter_upwards [d.raw.slice, e.hz] with _ g z
    exact Reduced.isOpen_good.eventually_mem (good_outU (g c.b _ z))
  exact h.mono fun a => a.goodA

lemma cool (c : Course) : c.a ^ 2 ≺[c.pay] 1 := by unfold a pay; ugrow [c.scale.a_sub]

lemma Start.patch (g : c.Start) : Boiler.Patch c.desk c.b c.R c.pat.g where
  clear := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have h := Inside.field hx
    obtain ⟨_, _, _, _, s⟩ := g.observe h
    refine s.good.and (s.lamp.G.cd.and ?_)
    filter_upwards [g.canon.echo, h] with _ e h
    exact congrArg Reduced.psym (e x h)
  jets j x hx := by
    obtain ⟨_, _, _, _, s⟩ := g.observe (Inside.field hx)
    exact ((s.lamp.G.still 0).unfreeze.jet j).bound
  close x hx := by
    have h := Inside.field hx
    obtain ⟨_, _, _, _, s⟩ := g.observe h
    have k := s.lamp.G_gap.value.trans_strict c.cool
    refine (Budget.Bound.norm_ev_eq (h.mono fun h => ?_)).trans_strict k
    exact congrArg _ (head_germ _ _ h).self_of_nhds
  weighted x hx := by
    have h := Inside.field hx
    obtain ⟨r, _, _, _, s⟩ := g.observe h
    have k : ‖grad c.pat.g x - grad (Boiler.aof c.b c.desk.base) x‖ ≲[c.pay] c.a ^ 2 / r :=
      (Budget.Bound.norm_ev_eq (h.mono fun h => congrArg _ (grad_congr (head_germ _ _ h)))).trans
        s.slope_gap.value
    change _ ≺[c.pay] _
    ugrow [k, s.pays, c.cool]

/-! ## Negligible-error identities inside the chamber -/

abbrev Δ (c : Course) : Hy (X → LC SymIx ℝ) := freeze c.play.change 0
abbrev Δa (c : Course) : Hy (X → Mat 4 4) := fun x => (c.Δ x).a

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma grad_add {u v : X → E} {x : X}
    (u' : DifferentiableAt ℝ u x) (v' : DifferentiableAt ℝ v x) :
    grad (u + v) x = grad u x + grad v x :=
  funext fun _ => pd_add u' v'

private lemma gone_grad {W : Scale} {u v w : Hy (X → E)}
    (h : Gone W x (u - v - w))
    (v' : Ev (ContDiffAt ℝ ∞ v x)) (w' : Ev (ContDiffAt ℝ ∞ w x)) :
    ‖grad u x - grad v x - grad w x‖ ≺[W.poly] 1 := by
  obtain ⟨m, s, j⟩ := h
  have i : JAt False W.poly m (u - v - w) x := ⟨j, False.elim⟩
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict ((Tally.gradient i).val.trans_strict s)
  filter_upwards [(j 1).cd, v', w'] with _ c v' w'
  have eq : u = (u - v - w) + (v + w) := by abel
  conv_lhs => rw [eq]
  have dv := v'.differentiableAt (by decide)
  have dw := w'.differentiableAt (by decide)
  rw [grad_add (c.differentiableAt (by decide)) (dv.add dw), grad_add dv dw]
  abel

end

namespace Run
variable (g : c.Run) (hx : Field x)
include g hx

lemma gone : Gone c.scale x (c.P - c.ref - c.Δ) := by
  obtain ⟨_, _, _, _, s⟩ := g.observe hx
  refine (g.comparison (o := s.obi) hx s.bright).1.congr ?_
  filter_upwards [hx] with _ h
  refine (body_germ c.b c.H c.site.T h).mono fun y e => ?_
  dsimp only [P, Pi.sub_apply, Δ, freeze, Script.change]
  rw [e, g.slow, sub_sub_sub_cancel_right]

lemma pricing :
    ‖c.P x - c.ref x - c.Δ x‖ ≺[c.scale.poly] 1 :=
  (g.gone hx).value

lemma distance :
    ‖c.actualA x - c.pat.g x - c.Δa x‖ ≺[c.scale.poly] 1 := by
  obtain ⟨_, s, j⟩ := g.gone hx
  exact j.fst.val.trans_strict s

lemma moment :
    ‖grad c.actualA x - grad c.pat.g x - grad c.Δa x‖ ≺[c.scale.poly] 1 := by
  obtain ⟨_, s, j⟩ := g.gone hx
  obtain ⟨_, _, _, _, u⟩ := g.observe hx
  exact gone_grad ⟨_, s, j.fst⟩ u.lamp.G.cd (u.bright.change_a.pan 0).unfreeze.sm

lemma bend :
    ‖(c.P x).b - (c.Q x).b - c.play.bend (x, 0)‖ ≺[c.scale.poly] 1 := by
  let D := divPrincipal SymIx
  have v : ‖D (grad c.actualA x - grad c.pat.g x - grad c.Δa x)‖ ≺[c.scale.poly] 1 := by
    vgrow [g.moment hx]
  obtain ⟨_, s, j⟩ := g.gone hx
  have p : ‖(c.P x).b - (c.ref x).b - (c.Δ x).b‖ ≺[c.scale.poly] 1 :=
    j.snd.fst.val.trans_strict s
  have k : ‖(c.P x).b - (c.ref x).b - (c.Δ x).b -
      D (grad c.actualA x - grad c.pat.g x - grad c.Δa x)‖ ≺[c.scale.poly] 1 := by
    vgrow [p, v]
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict k
  filter_upwards [c.tor_eq hx] with _ t
  change (c.P x).b - (D (grad c.actualA x) + c.tor x) - ((c.Δ x).b - D (grad c.Δa x)) =
    (c.P x).b - (D (grad c.pat.g x) + c.drift₀ x) - (c.Δ x).b - _
  rw [t, map_sub, map_sub]
  abel

lemma potential :
    ‖(c.P x).c - (c.Q x).c - (c.Δ x).c‖ ≺[c.scale.poly] 1 := by
  obtain ⟨_, s, j⟩ := g.gone hx
  exact j.snd.snd.val.trans_strict s

end Run

/-! ## Reference actual bounds on the rim -/

lemma via_bound {b : Budget} {E : Type} [SeminormedAddCommGroup E] {u v : Hy E} {m : Hy ℝ}
    (h : ‖u - v‖ ≲[b] m) (k : ‖v‖ ≲[b] m) : ‖u‖ ≲[b] m := by
  simpa using h.norm_add k

lemma a_pos (c : Course) : Ev (0 < c.a) := c.scale.a_pos
lemma a_small (c : Course) : c.a ≺[c.pay] 1 := c.scale.a_sub

namespace Seat
variable (u : c.Seat x r σ φ A) (g : c.Run)
include u

lemma changeA :
    ‖c.Δa x‖ ≲[c.pay] c.a ^ 5 / r := by
  refine (u.bright.change_a.pan 0).value.trans ?_
  change c.scale.a * (c.scale.K * r)⁻¹ ≲[c.pay] c.scale.a ^ 5 / r
  ugrow [c.scale.a_pow]

lemma changeGrad :
    ‖grad c.Δa x‖ ≲[c.pay] c.a / r := by
  refine (u.bright.change_a.gradient.pan 0).value.trans ?_
  change c.a * (c.K * r)⁻¹ * c.K ≲[c.pay] c.a / r
  ugrow []

include g

lemma shiftA :
    ‖c.actualA x - c.pat.g x‖ ≲[c.pay] c.a ^ 5 / r := by
  refine via_bound ?_ u.changeA
  have h : 1 ≲[c.scale.poly] c.a ^ 5 / r := by
    unfold a
    ugrow [c.scale.a_poly, u.cost.mono c.scale.sub_le, u.pos]
  exact (((g.distance u.field).trans_bound h).antitone c.scale.sub_le).bound

lemma actual_cost : ‖c.actualA x‖ ≲[c.pay] 1 := by
  refine via_bound ((u.shiftA g).trans ?_) u.lamp.G.value
  have p : Ev (c.a ^ 4 = c.K⁻¹) := c.scale.a_pow
  ugrow [p, c.a_small, u.normal]

lemma grad_cost : ‖grad c.actualA x‖ ≲[c.pay] r⁻¹ := by
  refine via_bound (via_bound ?_ (u.changeGrad.trans (by ugrow [c.a_small])))
    (u.slope.value.trans (by ugrow [u.cost, u.pos, c.cool]))
  exact ((g.moment u.field).antitone c.scale.sub_le).bound.trans (by ugrow [u.cost, u.pos])

lemma Q_lower : ‖(c.Q x).b‖ ≲[c.pay] r⁻¹ := by
  have d : ‖c.tor x‖ ≲[c.pay] r⁻¹ :=
    (Budget.Bound.norm_ev_eq (c.tor_eq u.field)).trans
      (((g.reference_bounds.drift_bound x u.field).val.mono c.level_le_sub).trans
        (by ugrow [u.cost, u.pos]))
  change ‖divPrincipal SymIx (grad c.actualA x) + c.tor x‖ ≲[c.pay] _
  vgrow [u.grad_cost g, d]

end Seat

/-! ## Powers for the channel -/

namespace Run
variable (g : c.Run)
include g

lemma rates : c.channel.Rates where
  time := g.climate.regular.mono fun h => h.one_le_period
  size := (g.climate.ticks.map fun n => Cyl.shift n).level_bound.mono c.level_le_sub
  rim := g.rim.mono fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  range := c.range
  lip := .of_forall (Site.lipschitz_radius _ _)

lemma pipe [Boiler.PipeAPI] :
    Boiler.Pipe c.K c.site.ticks c.R c.slowA (Ground.curry c.Q) (Ground.curry c.Q₀) := by
  simp only [Q, Q₀, tor, boiler_eq]
  exact Boiler.PipeAPI.gale g.online.cert.toRawOK g.online.cert.stock
    g.weight g.gust _ g.patch

lemma clearQ [Boiler.PipeAPI] : Ev (Boiler.Clear 1 c.site.ticks c.Q) := by
  simpa only [Ground.uncurry_curry, Nat.cast_one] using g.pipe.actual.clear 1

lemma clearQ₀ [Boiler.PipeAPI] : Ev (Boiler.Clear ∞ c.site.ticks c.Q₀) := by
  simpa only [Ground.uncurry_curry] using g.pipe.smooth

lemma clearP [Boiler.PlateAPI] : Ev (Boiler.Clear 1 c.site.ticks c.P) := by
  have m := Boiler.PlateAPI.pantry g.online.cert.toRawOK
  exact ((m.gust g.weight g.gust).pde c.b).clear 1

variable [Boiler.PipeAPI] [Boiler.PlateAPI]

lemma mild : c.channel.Mild where
  continuousP := g.clearP.mono fun h => h.cd.continuous
  regularQ := g.clearQ.mono fun h => h.cd
  smoothQ₀ := g.clearQ₀.mono fun h => h.cd
  a x h := by
    obtain ⟨_, _, _, _, u⟩ := g.observe (g.field h)
    exact u.actual_cost g
  grad x h := by
    obtain ⟨_, _, _, _, u⟩ := g.observe (g.field h)
    change c.R x * ‖grad c.actualA x‖ ≲[c.pay] 1
    ugrow [u.grad_cost g, u.pays]
  lower x h := by
    obtain ⟨_, _, _, _, u⟩ := g.observe (g.field h)
    constructor
    · change c.R x * ‖(c.Q x).b‖ ≲[c.pay] 1
      ugrow [u.Q_lower g, u.pays]
    · change c.R x ^ 2 * ‖(0 : Square SymIx)‖ ≲[c.pay] 1
      rw [norm_zero]
      ugrow []
  contrast x h := by
    obtain ⟨r, _, _, _, u⟩ := g.observe (g.field h)
    have v : ‖c.actualA x - (c.Q₀ x).a‖ ≲[c.pay] c.a ^ 5 / r :=
      (Budget.Bound.norm_ev_eq ((g.eq_ref h).mono fun e => congrArg
        (fun z : LC SymIx ℝ => c.actualA x - z.a) e)).trans (u.shiftA g)
    change c.R x * ‖c.actualA x - (c.Q₀ x).a‖ ≲[c.pay] c.a ^ 5
    ugrow [v, u.pays]

lemma link {z : Hy ℂ} (twist : Ev (1 ≤ ‖z‖)) (cost : ‖z‖ ≲[c.pay] 1) :
    c.channel.Link z where
  toRates := g.rates
  toMild := g.mild
  weight := g.weight.weight c.b
  perP := g.clearP.mono fun h => ⟨h.per, h.time⟩
  perQ := g.clearQ.mono fun h => ⟨h.per, h.time⟩
  perQ₀ := g.clearQ₀.mono fun h => ⟨h.per, h.time⟩
  twist := twist
  cost := cost
  gale := g.pipe.gale g.std g.rim twist (cost.mono c.scale.sub_le)

end Run

end Course

/-! ## The packet list

On any packet strip we know the packet uniquely, even in a germ.
Off these strips we may be on a boundary of a strip, but in that
case the profile is silent (all oscillatory terms used are locally
zero). So we can localize without paying any cutoff derivatives.
-/

namespace Course
variable (c : Course)

abbrev Seen (x : Hy X) := Ev (∃ i, Strip c.site c.b i x)

/-- The odd potential, broken into packets. -/
def note : Hy (UnitID → Room → Square SymIx) := fun i =>
  {p : Room | Strip c.site c.b i p.1}.indicator fun p => (c.play.odd p).c

abbrev issue : Hy (UnitID → X → Square SymIx) := fun i => freeze (c.note i) 0

abbrev odd : Hy (X → LC SymIx ℝ) := freeze c.play.odd 0
abbrev even : Hy (X → LC SymIx ℝ) := freeze c.play.even 0
abbrev bend : Hy (X → Drift SymIx) := freeze c.play.bend 0
abbrev song : Hy (X → Square SymIx) := freeze c.play.song 0

variable {c} {x : Hy X} {i : Hy UnitID}

section
variable [UIdx] {x : X} {i : UnitID} {θ : ℝ}

lemma note_on (h : Strip c.site c.b i x) :
    c.note i (x, θ) = (c.play.odd (x, θ)).c := by unfold note; apply indicator_of_mem; exact h

lemma note_off (h : ¬Strip c.site c.b i x) :
    c.note i (x, θ) = 0 := by unfold note; apply indicator_of_notMem; exact h

lemma note_of_zero (h : c.play.odd (x, θ) = 0) :
    c.note i (x, θ) = 0 := by
  by_cases k : Strip c.site c.b i x
  · rw [note_on k, h]
    rfl
  · exact note_off k

end

namespace Start
variable (g : c.Start)
include g

lemma parity (hx : Field x) :
    Ev (∀ θ,
      c.play.odd (x, θ + π) = -c.play.odd (x, θ) ∧
      c.play.even (x, θ + π) = c.play.even (x, θ)) :=
  (g.period_germ hx).mono fun p => c.play.parity p

lemma parity_note (hx : Field x) (i : Hy UnitID) :
    Ev (∀ θ, c.note i (x, θ + π) = -c.note i (x, θ)) := by
  filter_upwards [g.parity hx] with _ p θ
  by_cases k : Strip c.site c.b i x
  · rw [note_on k, note_on k, (p θ).1]; rfl
  · rw [note_off k, note_off k, neg_zero]

lemma harmonic (hx : Field x) :
    Ev (∀ θ δ, c.play.song (x, θ + δ) =
      wavelet (c.play.song (x, θ), c.play.song (x, θ + π / 2)) δ) := by
  obtain ⟨_, _, _, _, u⟩ := g.observe hx
  exact u.bright.harmonic (g.period_germ hx)

lemma silent (hx : Field x) (k : ¬ c.Seen x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ θ, c.play.odd (y, θ) = 0 ∧ c.play.song (y, θ) = 0) := by
  have n := ev_not.mpr k
  have v := (g.canon.edge _ hx).outer (n.mono (mt ThinBox.strip))
  filter_upwards [v.quiet (n.mono (mt Active.strip))] with _ a
  exact a.2.eventually_nhds.mono fun _ e => c.play.silent e

lemma note_mute (hx : Field x) (k : ¬ c.Striped i x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ θ, c.note i (y, θ) = 0) := by
  by_cases s : c.Seen x
  · filter_upwards [s, ev_not.mpr k, g.good] with _ s n g
    obtain ⟨j, jx⟩ := s
    refine (jx.around g).mono fun _ v _ => note_off fun t => n ?_
    rw [t.unique g v]
    exact jx
  · exact (g.silent hx s).mono fun e => e.mono fun _ z θ => note_of_zero (z θ).1

lemma lane_note (h : c.Lane i x) :
    Ev (∀ θ, c.note i (x, θ) = (c.play.odd (x, θ)).c) := by
  by_cases s : c.Seen x
  · filter_upwards [s, h, g.good] with _ s h g θ
    obtain ⟨j, jx⟩ := s
    rw [← jx.on_unique g h.choose_spec.1]
    exact note_on jx
  · have hx : Field x := (g.good.and h).mono fun w => w.1.on_field w.2.choose_spec.1
    filter_upwards [g.silent hx s] with _ e θ
    rw [note_of_zero (e.self_of_nhds θ).1, (e.self_of_nhds θ).1]
    rfl

end Start

variable {σ : Hy (X → X)} {φ : Hy (X → ℝ)} {A : Hy (X → Ten ℝ × Ten ℝ)} {r : Hy ℝ}

lemma Seat.pan_note (u : c.Seat x r σ φ A) (i : Hy UnitID) (θ : Hy ℝ) :
    u.obi.Pan θ r⁻¹ (c.note i) := by
  by_cases t : c.Striped i x
  · have k : u.obi.Pan θ r⁻¹ (fun z => (c.play.odd z).c) :=
      (u.bright.odd θ).snd.snd
    refine k.joint ?_
    filter_upwards [t, u.start.good] with _ t g
    exact (continuousAt_fst.eventually (t.around g)).mono fun _ v => note_on v
  · have k : u.obi.Pan θ r⁻¹ (fun _ => (0 : Square SymIx)) := JAt.zero
    refine k.joint ?_
    filter_upwards [u.start.note_mute u.field t] with _ e
    exact (continuousAt_fst.eventually e).mono fun _ z => z _

/-- A packet on the list. -/
structure Agent (c : Course) (i : Hy UnitID) : Prop where
  has : Ev (c.site.has i)
  time : Cyl.shift i.slot ≲[c.pay] 1

structure ListOK (c : Course) (S : Hy (Finset UnitID)) : Prop where
  card : ↑S.card ≲[c.pay] 1
  agent (i : Hy UnitID) : Ev (i ∈ S) → c.Agent i
  account : Ev (∀ x ∈ Way.field, |x 0| ≤ 2 * c.site.period → (c.odd x).c = ∑ i ∈ S, c.issue i x)

lemma Start.list (g : c.Start) : ∃ S, c.ListOK S := by
  obtain ⟨S, n, a, b⟩ := Pool.exists_bag g.climate c.b
  refine ⟨S, n, fun i h => ⟨(a i h).1, (a i h).2⟩, ?_⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => ?_
  by_cases s : c.Seen x
  · filter_upwards [s, g.good, b] with _ s g b t
    obtain ⟨i, e⟩ := s
    rw [Finset.sum_eq_single_of_mem i (b i x e t)]
    · exact (note_on e).symm
    · exact fun j _ n => note_off (fun k => n (k.unique g e))
  · filter_upwards [g.silent h s] with _ a _
    have z : c.odd x = 0 := (a.self_of_nhds 0).1
    have n (i) : c.issue i x = 0 := note_of_zero z
    rw [Finset.sum_eq_zero (fun i _ => n i), z]; rfl

/-! ## Polynomials in veiled profiles -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def snap (f : Room → E) (z : Room) : Jet2 E :=
  j2 (freeze f z.2) z.1

variable {f : Hy (Room → E)} {m : Hy ℝ}

/-- Veiled regularity on a packet, with some polynomial price.
We impose no vanishing. -/
def Cloud (c : Course) (i : Hy UnitID) (f : Hy (Room → E)) : Prop :=
  ∃ m : Hy ℝ, c.Swell i m f

abbrev Track (c : Course) (i : Hy UnitID) (x : Hy X) :=
  Inside x ∧ c.Striped i x

def Cache (c : Course) (i : Hy UnitID) (f : Hy (Room → E)) : Prop :=
  ∀ x : Hy X, ¬ c.Track i x → Ev (∀ᶠ y in 𝓝 x, ∀ θ, f (y, θ) = 0)

/-- And vanishing off that packet track. Thus global
regularity and crude estimates, window estimates on the strip.
Together with parity, suffices for missing low frequencies. -/
def Sound (c : Course) (i : Hy UnitID) (f : Hy (Room → E)) :=
  c.Cloud i f ∧ c.Cache i f

lemma Swell.at_track (g : c.Start) (u : c.Swell i m f) (hx : c.Track i x) (θ : Hy ℝ) :
    Ev (ContDiffAt ℝ ∞ f (x, θ)) ∧ SmoothJetAt c.scale.poly 1 (freeze f θ) x := by
  rcases g.window hx.1 hx.2 with H | V
  · obtain ⟨b, e⟩ := H.into .rfl
    obtain ⟨_, _, _, o⟩ := H.station.watch b.small
    have k := u.bay H.station _ b
    refine ⟨?_, ((o.closer.freeze_poly k θ).mono u.cost).congr_point e⟩
    filter_upwards [e, o.closer.cd k θ] with _ e s
    rw [← e]; exact s
  · have w := V.water .rfl
    have l := (g.sea w).seat.obi.plain_closer (.of_forall rfl)
    exact ⟨l.cd (u.sea _ w) θ, (l.freeze_poly (u.sea _ w) θ).mono u.cost⟩

lemma Swell.snap (g : c.Start) (u : c.Swell i m f) :
    c.Swell i (m * c.scale.K ^ 4) (snap f) where
  cost := by ugrow [u.cost, c.scale.K_poly]
  sea _ w := ((g.sea w).seat.obi.plain_closer (.of_forall rfl)).jet (u.sea _ w)
  bay h _ b := by
    obtain ⟨_, _, _, o⟩ := h.watch b.small
    exact o.closer.jet (u.bay h _ b)

lemma Swell.mono {n : Hy ℝ} (u : c.Swell i m f) (h : m ≲[c.pay] n) (cost : n ≲[c.scale.poly] 1) :
    c.Swell i n f :=
  ⟨cost, fun _ w => (u.sea _ w).mono h, fun s _ b => (u.bay s _ b).mono h⟩

namespace Cloud

lemma add {v : Hy (Room → E)} (u : c.Cloud i f) (k : c.Cloud i v) :
    c.Cloud i (fun z => f z + v z) := by
  obtain ⟨m, h⟩ := u
  obtain ⟨n, j⟩ := k
  have t : |m| + |n| ≲[c.scale.poly] 1 := by ugrow [h.cost, j.cost]
  have h := h.mono (by ugrow []) t
  have j := j.mono (by ugrow []) t
  exact ⟨_, t, fun _ w θ => (h.sea _ w θ).add (j.sea _ w θ),
    fun s _ b θ => (h.bay s _ b θ).add (j.bay s _ b θ)⟩

lemma bilinear {v : Hy (Room → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (u : c.Cloud i f) (k : c.Cloud i v) :
    c.Cloud i (fun z => L (f z) (v z)) := by
  obtain ⟨m, h⟩ := u
  obtain ⟨n, j⟩ := k
  exact ⟨m * n, by ugrow [h.cost, j.cost],
    fun _ w θ => (h.sea _ w θ).bilinear L (j.sea _ w θ),
    fun s _ b θ => (h.bay s _ b θ).bilinear L (j.bay s _ b θ)⟩

lemma const (i : Hy UnitID) (p : m ≲[c.scale.poly] 1) :
    c.Cloud i (fun _ => m) :=
  ⟨m, p, fun _ _ _ => .const (by vgrow []), fun _ _ _ _ => .const (by vgrow [])⟩

lemma scaled {v : Hy (Room → Jet2 E)} (k : c.Cloud i v) :
    c.Cloud i (fun z => scaleJ c.K⁻¹ (v z)) := by
  obtain ⟨m, k⟩ := k
  have t (v : Hy (Room → Jet2 E)) (h : SmoothJetAt c.scale.sub m v 0) :
      SmoothJetAt c.scale.sub m (fun z => scaleJ c.K⁻¹ (v z)) 0 := by
    refine .prodMk (.prodMk h.fst.fst ((Tally.smul _ h.fst.snd).mono ?_))
      ((Tally.smul _ h.snd).mono ?_)
    all_goals unfold K; ugrow [c.scale.K_sub]
  exact ⟨m, k.cost, fun _ w θ => t _ (k.sea _ w θ),
    fun s _ b θ => t _ (k.bay s _ b θ)⟩

end Cloud

namespace Sound
variable (u : c.Sound i f)
include u

lemma point (g : c.Start) (x : Hy X) (θ : Hy ℝ) :
    Ev (ContDiffAt ℝ ∞ f (x, θ)) ∧ SmoothJetAt c.scale.poly 1 (freeze f θ) x := by
  obtain ⟨⟨m, h⟩, k⟩ := u
  by_cases t : c.Track i x
  · exact h.at_track g t θ
  · refine ⟨(k x t).mono fun e => (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      ((continuousAt_fst.eventually e).mono fun _ e => e _),
      JAt.zero.congr ((k x t).mono fun e => e.mono fun _ e => e _)⟩

lemma smooth (g : c.Start) : Ev (ContDiff ℝ ∞ f) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun z => (u.point g z.1 z.2).1

lemma poly (g : c.Start) (x : Hy X) (θ : Hy ℝ) :
    SmoothJetAt c.scale.poly 1 (freeze f θ) x :=
  (u.point g x θ).2

lemma misses [CompleteSpace E] (g : c.Start)
    (odd : ∀ x : Hy X, Field x → Ev (∀ θ, f (x, θ + π) = -f (x, θ))) :
    c.Misses (freeze f 0) := by
  obtain ⟨_, h⟩ := u.1
  refine h.misses ?_ (u.smooth g) g fun x n => ?_
  · refine ev_forall.mpr fun x => ?_
    by_cases k : c.Track i x
    · exact odd x k.1.field
    · filter_upwards [u.2 x k] with _ z θ
      simp [z.self_of_nhds]
  · by_contra k
    exact ev_not.mp n ((u.2 x k).mono fun e => e.self_of_nhds 0)

lemma snap (g : c.Start) : c.Sound i (snap f) := by
  obtain ⟨_, h⟩ := u.1
  refine ⟨⟨_, h.snap g⟩, fun x k => (u.2 x k).mono fun e =>
    e.eventually_nhds.mono fun y e θ => ?_⟩
  exact (j2_congr (e.mono fun _ e => e θ)).trans j2_zero

lemma add {v : Hy (Room → E)} (k : c.Sound i v) :
    c.Sound i (fun z => f z + v z) := by
  refine ⟨u.1.add k.1, fun x e => ?_⟩
  filter_upwards [u.2 x e, k.2 x e] with _ a b
  filter_upwards [a, b] with y a b θ
  simp [a, b]

lemma bilinear (L : F →L[ℝ] E →L[ℝ] G) {v : Hy (Room → F)} (k : c.Cloud i v) :
    c.Sound i (fun z => L (v z) (f z)) :=
  ⟨k.bilinear L u.1, fun x e => (u.2 x e).mono fun a =>
    a.mono fun _ z θ => by simp only [z, map_zero]⟩

lemma smul {v : Hy (Room → ℝ)} (k : c.Cloud i v) :
    c.Sound i (fun z => v z • f z) :=
  u.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) k

end Sound

lemma Sound.scaled {v : Hy (Room → Jet2 E)} (k : c.Sound i v) :
    c.Sound i (fun z => scaleJ c.K⁻¹ (v z)) :=
  ⟨k.1.scaled, fun x e => (k.2 x e).mono fun a => a.mono fun _ z θ => by simp only [z, scaleJ_zero]⟩

/-! ## The veiled products for the certificates -/

lemma Start.cloud (g : c.Start) (i : Hy UnitID)
    (cost : m ≲[c.scale.poly] 1)
    (pan : ∀ {x : Hy X} {r : Hy ℝ} {σ : Hy (X → X)} {φ : Hy (X → ℝ)}
      {A : Hy (X → Ten ℝ × Ten ℝ)} (u : c.Seat x r σ φ A),
      ∀ θ : Hy ℝ, u.obi.Pan θ m f) :
    c.Cloud i f := by
  refine ⟨m, cost, fun x h => ?_, fun s y b => ?_⟩
  · have u := (g.sea h).seat
    exact (u.obi.plain_closer (.of_forall rfl)).veil (pan u)
  · obtain ⟨_, _, u, o⟩ := s.watch b.small
    exact o.closer.veil (pan u)

lemma k_poly (c : Course) : c.K ≲[c.scale.poly] 1 := c.scale.K_poly.1

lemma Seat.inverse (u : c.Seat x r σ φ A) : r⁻¹ ≲[c.pay] c.K :=
  u.obi.inv

namespace Start
variable (g : c.Start) (i : Hy UnitID)
include g

lemma odd_cloud : c.Cloud i c.play.odd :=
  g.cloud i c.k_poly fun u θ => (u.bright.odd θ).lower u.inverse

lemma note_cloud : c.Cloud i (c.note i) :=
  g.cloud i c.k_poly fun u θ => (u.pan_note i θ).lower u.inverse

lemma even_cloud : c.Cloud i c.play.even := by
  refine g.cloud i c.k_poly ?_
  intro x r σ φ A u θ
  refine (u.bright.even θ).lower ?_
  change c.a / r ≲[c.pay] _
  ugrow [u.inverse, c.a_small]

lemma ref_cloud : c.Cloud i (fun z => c.ref z.1) := by
  refine g.cloud i c.k_poly ?_
  intro x r σ φ A u θ
  refine (u.ref_cost.still θ).lower ?_
  have l : 1 ≲[c.pay] c.K := (by exact c.scale.K_sub.bound)
  ugrow [u.inverse, c.cool, l]

lemma song_cloud : c.Cloud i c.play.song := by
  refine g.cloud (m := c.K ^ 2) i (by ugrow [c.k_poly]) ?_
  intro x r σ φ A u θ
  refine (u.bright.song θ).lower ?_
  change c.a * c.K / r ≲[c.pay] _
  ugrow [u.inverse, c.a_small]

end Start

def actor (v : X → E × E) (z : Room) : E :=
  wavelet (v z.1) z.2

lemma actor_zero (v : X → E × E) : freeze (actor v) 0 = fun x => (v x).1 := by
  funext x; simp [freeze, actor, wavelet]

lemma actor_flip (v : X → E × E) (x : X) (θ : ℝ) :
    snap (actor v) (x, θ + π) = -snap (actor v) (x, θ) := by
  have h : freeze (actor v) (θ + π) = -freeze (actor v) θ :=
    funext fun x => wavelet_add_pi (v x) θ
  dsimp only [snap]
  rw [h, j2_neg]

lemma actor_cache {v : Hy (X → E × E)}
    (t : ∀ x : Hy X, Ev (x ∈ tsupport v) → c.Track i x) :
    c.Cache i (actor v) := by
  intro x h
  filter_upwards [ev_not.mpr (mt (t x) h)] with _ h
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y e θ
  dsimp only [actor]
  rw [e, Pi.zero_apply, wavelet_zero]

lemma neg_scaleJ (s : ℝ) (j : Jet2 E) : scaleJ s (-j) = -scaleJ s j := by
  simp [scaleJ]

lemma fee (c : Course) : c.a * c.K ≲[c.scale.poly] 1 := by
  ugrow [c.a_small.bound.mono c.scale.sub_le, c.k_poly]

lemma Cloud.of_magnify (i : Hy UnitID) {w : Hy (X → E)} (mh : m ≲[c.scale.poly] 1)
    (wz : ∀ x : Hy X, Magnify c.pay (h c.scale) (h c.scale) x m w) :
    c.Cloud i (fun z => w z.1) :=
  ⟨m, mh, fun _ _ => Veil.still (wz _),
    fun s _ b => Veil.still (s.pull c.h_length b.small.tile (wz _))⟩

variable {w : Hy (X → Ten ℝ)} {v : Hy (X → Ten ℝ × Ten ℝ)}

lemma Start.issue_sound (g : c.Start)
    (k : c.Cloud i (fun z => w z.1))
    (wt : ∀ x : Hy X, Ev (x ∈ tsupport w) → Inside x) :
    c.Sound i (fun z => c.note i z *ᵥ w z.1) := by
  refine ⟨(g.note_cloud i).bilinear FCalc.mulVec k, fun x n => ?_⟩
  by_cases t : Ev (x ∈ tsupport w)
  · have h := wt x t
    filter_upwards [g.note_mute h.field (show ¬ c.Striped i x from fun e => n ⟨h, e⟩)] with _ z
    exact z.mono fun _ e θ => by rw [e, Matrix.zero_mulVec]
  · filter_upwards [ev_not.mpr t] with _ h
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y e θ
    rw [e, Pi.zero_apply, Matrix.mulVec_zero]

section
variable (c i w v)

/-- The odd obstruction. -/
def clash : Hy (Room → Ten ℝ) := fun z =>
  (c.a * c.K) • (c.note i z *ᵥ w z.1) +
  FCalc.resid (c.ref z.1) (snap (actor v) z) +
  (c.a * c.K) • FCalc.resid (c.play.even z) (scaleJ c.K⁻¹ (snap (actor v) z))

/-- Even echo source, `l` the core cutoff. -/
def gong (l : Hy (X → ℝ)) : Hy (Room → Ten ℝ) := fun z =>
  l z.1 • (c.a * c.K) • FCalc.resid (c.play.odd z) (scaleJ c.K⁻¹ (snap (actor v) z))

lemma clash_zero [UIdx] (x : X) :
    c.clash i w v (x, 0) =
      (c.a * c.K) • (c.issue i x *ᵥ w x) + wc c.ref (fun y => (v y).1) x +
      (c.a * c.K) • (c.even x).resid (scaleJ c.K⁻¹ (j2 (fun y => (v y).1) x)) := by
  dsimp only [clash, snap]
  rw [actor_zero]
  rfl

lemma gong_zero (l : Hy (X → ℝ)) [UIdx] (x : X) :
    c.gong v l (x, 0) = l x • (c.a * c.K) • (c.odd x).resid
      (scaleJ c.K⁻¹ (j2 (fun y => (v y).1) x)) := by
  dsimp only [gong, snap]
  rw [actor_zero]
  rfl

end

lemma Start.clash_misses (g : c.Start) (a : c.Sound i (actor v))
    (k : c.Cloud i (fun z => w z.1))
    (wt : ∀ x : Hy X, Ev (x ∈ tsupport w) → Inside x) :
    c.Misses (freeze (c.clash i w v) 0) := by
  have b := a.snap g
  have p := Cloud.const i c.fee
  have u : c.Sound i (c.clash i w v) :=
    (((g.issue_sound k wt).smul p).add (b.bilinear FCalc.resid (g.ref_cloud i))).add
      ((b.scaled.bilinear FCalc.resid (g.even_cloud i)).smul p)
  refine u.misses g fun x hx => ?_
  filter_upwards [g.parity hx, g.parity_note hx i] with _ e n θ
  dsimp only [clash]
  rw [n, (e θ).2, actor_flip, Matrix.neg_mulVec, smul_neg, map_neg,
    neg_scaleJ, map_neg, smul_neg, ← neg_add, ← neg_add]

variable {l : Hy (X → ℝ)}

lemma Start.gong_sound (g : c.Start) (a : c.Sound i (actor v))
    (k : c.Cloud i (fun z => l z.1)) :
    c.Sound i (c.gong v l) :=
  (((a.snap g).scaled.bilinear FCalc.resid (g.odd_cloud i)).smul (Cloud.const i c.fee)).smul k

lemma Start.gong_parity (g : c.Start) (p : c.Sound i (c.gong v l)) :
    Ev (∀ x θ, c.gong v l (x, θ + π) = c.gong v l (x, θ)) := by
  refine ev_forall.mpr fun x => ?_
  by_cases t : c.Track i x
  · filter_upwards [g.parity t.1.field] with _ e θ
    dsimp only [gong]
    rw [(e θ).1, actor_flip, neg_scaleJ, map_neg, map_neg, neg_apply, neg_neg]
  · filter_upwards [p.2 x t] with _ e θ
    rw [e.self_of_nhds, e.self_of_nhds]

end Course

/-! ## Cutting out the angular core

In a box we seal the even source to a small part of this specific
event. The cutoff is 1 throughout the inner regime on the support
of the traveling correction. We use a product of a fixed time
cutoff and a radial cutoff; the radial scale is the seam used by
the diffraction estimates.
-/

namespace Badge

abbrev pad : ℝ := Way.L / 300
abbrev middle : ℝ := Way.L / 350

private lemma space : middle < pad := by norm_num [middle, pad, Way.L]

def drop (t : ℝ) := Real.smoothTransition ((pad - t) / (pad - middle))

private lemma cd_drop : ContDiff ℝ ∞ drop :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma drop_one {t : ℝ} (h : t ≤ middle) : drop t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr space)).mpr (by linarith only [h]))

private lemma drop_core {t : ℝ} (h : drop t ≠ 0) : t ≤ pad := by
  by_contra! k
  exact h (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k.le) (sub_pos.mpr space).le))

def stamp (t : ℝ) := drop t * drop (-t)

lemma cd_stamp : ContDiff ℝ ∞ stamp :=
  cd_drop.mul (cd_drop.comp contDiff_id.neg)

def core (d : ℝ) (y : X) := stamp (y 0) * (1 - shell (d / 4) y)

section
variable {d : ℝ} {y : X}

private lemma mul_bound {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩

lemma bound : core d y ∈ Icc 0 1 :=
  mul_bound (mul_bound ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

lemma one (p : 0 < d) (t : |y 0| ≤ middle) (r : radius y ≤ d / 4) : core d y = 1 := by
  rw [core, shell_zero (by positivity) r, stamp, drop_one (abs_le.mp t).2,
    drop_one (neg_le.mp (abs_le.mp t).1)]
  simp

private lemma radial : ContDiff ℝ ∞ (fun t => 1 - Real.smoothTransition (t / (d / 4) - 1)) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma cd (p : 0 < d) : ContDiff ℝ ∞ (core d) := by
  refine (cd_stamp.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).mul (contDiff_iff_contDiffAt.mpr fun z => ?_)
  by_cases h : 0 < radius z
  · exact radial.comp_contDiffAt _ (cd_radius h)
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have t : radius z < d / 4 := (not_lt.mp h).trans_lt (by positivity)
    have e : ∀ᶠ y in 𝓝 z, radius y < d / 4 :=
      continuous_radius.continuousAt.eventually (gt_mem_nhds t)
    exact e.mono fun i k => by simp only [shell_zero (by positivity) k.le, sub_zero]

lemma rotation (i j : Fin 3) : rot i j (core d) y = 0 := by
  by_cases h : 0 < radius y
  case neg => exact rot_axis _ _ h _
  have a := cd_stamp.contDiffAt (x := y 0) |>.differentiableAt (by decide)
  have t : DifferentiableAt ℝ (fun z => z 0) y := by fun_prop
  have b := (radial (d := d)).contDiffAt (x := radius y) |>.differentiableAt (by decide)
  have r := (cd_radius (n := 1) h).differentiableAt (by decide)
  refine (rot_smul (c := stamp ∘ fun z => z 0) i j (a.comp y t) (b.comp _ r)).trans ?_
  rw [rot_comp _ _ a t, rot_comp _ _ b r, rot_radius, map_zero, smul_zero, add_zero]
  have k : rot i j (fun z => z 0) y = 0 := by simp [rot, pd_proj, i.succ_ne_zero.symm, j.succ_ne_zero.symm]
  rw [k, map_zero, zero_smul]

end

def Small (d : ℝ) := 0 < d ∧ d ≤ Way.L / 1000
def Inner (d : ℝ) : Set X := {y | |y 0| ≤ pad ∧ radius y ≤ d / 2}

lemma closed_inner (d : ℝ) : IsClosed (Inner d) :=
  (isClosed_le (continuous_apply _).abs continuous_const).inter
    (isClosed_le continuous_radius continuous_const)

namespace Small
variable {d : ℝ} (s : Small d) {y : X}
include s

lemma norm (h : y ∈ Inner d) : ‖y‖ ≤ pad :=
  calc
    _ = max |y 0| ‖sp y‖ := by simpa using norm_tx (y 0) (sp y)
    _ ≤ pad := max_le h.1 ((norm_le_rad _).trans (h.2.trans ((half_le_self s.1.le).trans
      (s.2.trans (by norm_num [pad, Way.L])))))

lemma disk (h : y ∈ Inner d) : y ∈ disk :=
  (s.norm h).trans_lt (by norm_num [pad, Way.L])

lemma compact : IsCompact (Inner d) :=
  (isCompact_closedBall 0 pad).of_isClosed_subset (closed_inner d)
    (fun _ h => by simpa using s.norm h)

lemma mem (h : core d y ≠ 0) : y ∈ Inner d := by
  unfold core stamp at h
  have a := left_ne_zero_of_mul h
  refine ⟨abs_le.mpr ⟨neg_le.mpr (drop_core (right_ne_zero_of_mul a)),
    drop_core (left_ne_zero_of_mul a)⟩, ?_⟩
  by_contra! k
  exact (right_ne_zero_of_mul h) (sub_eq_zero.mpr
    (shell_one (div_pos s.1 (by norm_num)) (by linarith only [k])).symm)

end Small

/-! ## Magnifying the badge -/

section
variable {b : Budget}

private lemma sj_drop {f : Hy (X → ℝ)} (h : SmoothJetAt b 1 f 0) :
    SmoothJetAt b 1 (fun z => drop (f z)) 0 := by
  have a : SmoothJetAt b 1 (fun z => (pad - f z) / (pad - middle)) 0 := by
    simp only [div_eq_mul_inv]
    exact (((JAt.const (.const _)).sub h).mul (.const (.const _))).mono (by ugrow [])
  exact sj_transition (a.sm.mono fun c => c.continuousAt) (fun _ => a)

lemma mag {y : Hy X} {d r t : Hy ℝ} (p : Ev (0 < d))
    (yc : ‖y‖ ≲[b] 1) (rc : r ≲[b] d) (tc : t ≲[b] 1) :
    Magnify b t r y 1 (core d) := by
  have i := ((sj_id_zero X).mono_budget (Budget.base_le b)).apply 0
  have w : SmoothJetAt b 1 (fun v => zoom t r y v 0) 0 := by
    simp only [zoom_apply, factor, tx_zero]
    exact (JAt.const (by vgrow [yc])).add
      (((JAt.const (A := 1) (by vgrow [tc])).mul i).mono (by ugrow []))
  have h : SmoothJetAt b 1 (fun v => stamp (zoom t r y v 0)) 0 :=
    ((sj_drop w).mul (sj_drop w.neg)).mono (by ugrow [])
  have z : Magnify b t r y 1 (shell (d / 4)) :=
    mag_shell _ (p.mono fun p => by positivity)
      (by ugrow [p, rc, Ev.of_forall (radius_nonneg y)])
  exact (h.mul ((JAt.const (.const _)).sub z)).mono (by ugrow [])

end

/-! ## Placing the badge -/

end Badge

namespace Course

section
variable (c : Course) [UIdx]

abbrev Post (i : UnitID) := c.site.has i ∧ c.b = i.origin

abbrev Plan := Layout c.site c.b c.radars

abbrev Kit (i : UnitID) := BoxKit c.site c.b i (c.radars i)

lemma Plan.kit {c : Course} (g : c.Plan) {i : UnitID} (p : c.Post i) : c.Kit i :=
  Layout.kit g p.1 p.2

structure Plot (d : ℝ) : Prop where
  plan : c.Plan
  size : Badge.Small d

def fromBox (i : UnitID) : Set X := {x | c.Post i ∧ x ∈ c.χ i '' disk}

def badge (d : ℝ) (i : UnitID) : X → ℝ :=
  (c.fromBox i).indicator (Badge.core d ∘ c.κ i)

def band (d : ℝ) (i : UnitID) : Set X :=
  {x | c.Post i ∧ x ∈ c.χ i '' Badge.Inner d}

lemma badge_bound (d : ℝ) (i : UnitID) (x : X) : c.badge d i x ∈ Icc 0 1 := by
  unfold badge
  by_cases h : x ∈ c.fromBox i
  · rw [indicator_of_mem h]
    exact Badge.bound
  · rw [indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

namespace Plot
variable {c} {d : ℝ} (g : c.Plot d) {i : UnitID} {x y : X}
include g

lemma on (p : c.Post i) (h : y ∈ disk) :
    c.badge d i (c.χ i y) = Badge.core d y := by
  have k : c.κ i (c.χ i y) = y := (g.plan.kit p).left (le_of_lt h)
  have m : c.χ i y ∈ c.fromBox i := ⟨p, _, h, rfl⟩
  rw [badge, indicator_of_mem m, Function.comp_apply, k]

lemma germ (p : c.Post i) (h : y ∈ disk) :
    c.badge d i ∘ c.χ i =ᶠ[𝓝 y] Badge.core d :=
  (disk_open.eventually_mem h).mono fun _ => g.on p

lemma rotation (p : c.Post i) (h : y ∈ disk) (a b : Fin 3) :
    rot a b (c.badge d i ∘ c.χ i) y = 0 :=
  (rot_congr a b (g.germ p h)).trans (Badge.rotation ..)

lemma compact_band (i : UnitID) : IsCompact (c.band d i) := by
  by_cases p : c.Post i
  · have k := g.size.compact.image_of_continuousOn fun _ z =>
      ((g.plan.kit p).cd (le_of_lt (g.size.disk z))).continuousAt.continuousWithinAt
    have t : c.band d i = c.χ i '' Badge.Inner d := Set.ext fun _ => and_iff_right p
    rw [t]
    exact k
  · simp [band, p]

lemma supported : tsupport (c.badge d i) ⊆ c.band d i := by
  refine closure_minimal (fun x h => ?_) (g.compact_band i).isClosed
  change c.badge d i x ≠ 0 at h
  obtain ⟨p, y, e, rfl⟩ := (indicator_apply_ne_zero.mp h).1
  rw [g.on p e] at h
  exact ⟨p, y, g.size.mem h, rfl⟩

lemma compact (i : UnitID) : HasCompactSupport (c.badge d i) :=
  (g.compact_band i).of_isClosed_subset (isClosed_tsupport _) g.supported

lemma cd (i : UnitID) : ContDiff ℝ ∞ (c.badge d i) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : x ∈ tsupport (c.badge d i)
  case neg => exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  obtain ⟨p, y, e, rfl⟩ := g.supported h
  have k := g.plan.kit p
  have l : ‖y‖ ≤ 0.15 := le_of_lt (g.size.disk e)
  have a := k.inv_cd l
  refine ((Badge.cd g.size.1).comp_contDiffAt _ a).congr_of_eventuallyEq ?_
  have m : c.κ i (c.χ i y) ∈ disk := (congrArg (· ∈ disk) (k.left l)).mpr (g.size.disk e)
  filter_upwards [k.right_germ l, a.continuousAt.eventually (disk_open.eventually_mem m)]
    with z r m
  exact indicator_of_mem (show z ∈ c.fromBox i from ⟨p, _, m, r⟩) _

lemma into (h : x ∈ c.band d i) : c.κ i x ∈ Badge.Inner d ∧ c.χ i (c.κ i x) = x := by
  obtain ⟨p, y, e, rfl⟩ := h
  have k : c.κ i (c.χ i y) = y := (g.plan.kit p).left (le_of_lt (g.size.disk e))
  rw [k]
  exact ⟨e, rfl⟩

lemma range (h : x ∈ c.band d i) : NodeRange c.site c.b i (Way.L / 200) x := by
  obtain ⟨p, y, e, rfl⟩ := h
  refine ⟨p.1, p.2, (c.radars i).back y,
    (BoxKit.close_bound (g.plan.kit p).pair.back y).trans_lt
      ((mul_le_mul_of_nonneg_left (g.size.norm e) (by norm_num)).trans_lt
        (by norm_num [Badge.pad, Way.L])), rfl⟩

lemma thin (h : x ∈ c.band d i) : ThinBox c.site c.b x := by
  obtain ⟨a, b, z, e, rfl⟩ := g.range h
  exact ⟨i, z, a, b, e, rfl⟩

end Plot

/-- The travel box condition -/
abbrev NearBox (i : UnitID) (y : X) := c.b = i.origin ∧ ‖y‖ ≤ Way.L / 12

/-- The geometric part of the travel support. -/
abbrev Tuck (i : UnitID) (x : X) :=
  Along c.site c.b i 5 0.1 x ∨
    ∃ y, c.NearBox i y ∧ ‖y‖ ≤ Way.L / 500 ∧ x = c.χ i y

abbrev Shelter (d : ℝ) (i : UnitID) (x : X) :=
  ∃ y, c.NearBox i y ∧ radius y < d / 4 ∧ x = c.χ i y

variable {c} {d : ℝ} {i : UnitID} {x : X}

lemma Plan.strip (g : c.Plan) (a : c.site.has i) (u : c.Tuck i x) : Strip c.site c.b i x := by
  rcases u with h | ⟨y, b, n, rfl⟩
  · exact .inl h
  exact (g.kit ⟨a, b.1⟩).strip n

lemma Plot.one (g : c.Plot d) (a : c.site.has i) (u : c.Tuck i x)
    (k : c.Shelter d i x) : c.badge d i x = 1 := by
  obtain ⟨y, b, r, rfl⟩ := k
  have kit := g.plan.kit ⟨a, b.1⟩
  have l : y ∈ disk := b.2.trans_lt (by norm_num [Way.L])
  refine (g.on ⟨a, b.1⟩ l).trans (Badge.one g.size.1 ?_ r.le)
  rcases u with h | ⟨z, _, n, e⟩
  · exact (kit.short_time b.2 h.choose_spec.1
      ((r.le.trans (by linarith only [g.size.1])).trans g.size.2)).trans
        (by norm_num [Way.L, Badge.middle])
  · have v : y = z :=
      (kit.left (le_of_lt l)).symm.trans ((congrArg _ e).trans
        (kit.left (n.trans (by norm_num [Way.L]))))
    rw [v]
    exact (norm_le_pi_norm _ _).trans (n.trans (by norm_num [Way.L, Badge.middle]))

/-- If any source can contribute, the whole badge (hence any sealed
flux) lies in the needed half-space. -/
lemma Plot.time (g : c.Plot d) (h : x ∈ c.band d i)
    (t : -2 * c.site.period - 0.1 ≤ x 0) {z : X} (k : z ∈ c.band d i) :
    -5 * c.site.period ≤ z 0 := by
  have r (v : X) (b : v ∈ c.band d i) :=
    g.plan.good.tile_slot b.1.1 ((g.range b).tile g.plan.good (by norm_num [Way.L]))
  have a := (r _ h).2
  have b := (r _ k).1
  unfold UnitID.age at a b
  have l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith only [a, b, l, t, g.plan.regular.one_le_period]

end

variable {c : Course} {d : Hy ℝ} {i : Hy UnitID} {x : Hy X}

lemma Start.plan (g : c.Start) : Ev c.Plan := layout g.climate g.radar

lemma Start.plot (g : c.Start) (l : c.Length d) : Ev (c.Plot d) := by
  filter_upwards [g.plan, l.pos,
    Navigate.smaller l.small (show 0 < Way.L / 1000 by norm_num [Way.L])] with _ h p k
  exact ⟨h, p, (abs_lt.mp k).2.le⟩

lemma Box.price (b : Box x) : ‖x‖ ≲ 1 := by unfold Box at b; ugrow [b]

lemma Start.badge_cloud (g : c.Start) (l : c.Length d) (i : Hy UnitID) :
    c.Cloud i (fun z => c.badge d i z.1) := by
  refine ⟨1, .rfl, fun x w => Veil.still ?_, fun s y b => Veil.still ?_⟩
  · have z : Magnify c.pay (h c.scale) (h c.scale) x 1 (fun _ => (0 : ℝ)) := JAt.zero
    refine z.local_eq ?_
    filter_upwards [g.plot l, w] with _ h w
    exact notMem_tsupport_iff_eventuallyEq.mp (fun e => w.2 (h.thin (h.supported e)))
  · change Magnify c.pay (h c.scale) c.fleck y 1 (c.badge d i ∘ c.χ i)
    refine (Badge.mag l.pos (c.pay.of_bound b.price) l.fleck c.h_length.small.bound).local_eq ?_
    filter_upwards [g.plot l, s.node, b] with _ h p b
    exact h.germ p (b.trans_lt (by norm_num [Way.L]))

abbrev Bundle := Ten ℝ × Ten ℝ

variable {v : Hy (X → Bundle)}

lemma snap_zero {v : X → Bundle} {x : X} (h : x ∉ tsupport v) (θ : ℝ) :
    snap (actor v) (x, θ) = 0 := by
  refine (j2_congr ?_).trans j2_zero
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y e
  simp [freeze, actor, e, wavelet_zero]

lemma gong_location {l : Hy (X → ℝ)}
    [UIdx] {x : X} {θ : ℝ} (h : c.gong v l (x, θ) ≠ 0) :
    x ∈ tsupport l ∧ x ∈ tsupport v := by
  dsimp only [gong] at h
  constructor
  · refine subset_tsupport _ (fun e => h ?_)
    rw [e, zero_smul]
  · exact of_not_not fun e => h (by rw [snap_zero e, scaleJ_zero, map_zero, smul_zero, smul_zero])

abbrev Range (c : Course) [UIdx] := NodeRange c.site c.b

structure Localized (c : Course) [UIdx] (i : UnitID) (f : Room → Ten ℝ) : Prop where
  location {x θ} : f (x, θ) ≠ 0 → c.Range i (Way.L / 200) x ∧ -5 * c.site.period ≤ x 0
  parity (x θ) : f (x, θ + π) = f (x, θ)

/-- A lifted event: supported in a small vertex box and vanishing
too far in the past; good veiled estimates; even. -/
structure Event (c : Course) (i : Hy UnitID) (f : Hy (Room → Ten ℝ)) : Prop where
  sound : c.Sound i f
  localized : Ev (c.Localized i f)

abbrev sealedGong (c : Course) (d : Hy ℝ) (i : Hy UnitID) (v : Hy (X → Bundle)) :
    Hy (Room → Ten ℝ) :=
  c.gong v (c.badge d i)

lemma Start.event (g : c.Start) (l : c.Length d)
    (a : c.Sound i (actor v))
    (past : Ev (∀ x ∈ tsupport v, -2 * c.site.period - 0.1 ≤ x 0)) :
    c.Event i (c.sealedGong d i v) := by
  have k := g.gong_sound a (g.badge_cloud l i)
  refine ⟨k, ?_⟩
  filter_upwards [g.gong_parity k, g.plot l, past] with _ e h t
  refine ⟨fun {x θ} n => ?_, e⟩
  obtain ⟨b, w⟩ := gong_location n
  have p := h.supported b
  exact ⟨h.range p, h.time p (t x w) p⟩

/-! ## Echoing an event -/

section
variable (c) [UIdx]

abbrev shift := slide c.site
abbrev nextID := next c.site

/-- Echo an event, summing with coefficients. -/
def peal (f : Room → Ten ℝ) (a : ℤ → ℝ) (z : Room) :=
  ∑' n, a n • f (c.shift n z.1, z.2)

variable {c} {i j : UnitID} {x y : X} {f : Room → Ten ℝ}

lemma Post.next (p : c.Post j) (n : ℤ) : c.Post (c.nextID n j) := p

lemma unshift (x : X) (n : ℤ) : c.shift (-n) (c.shift n x) = x := by
  unfold shift slide
  simp [add_assoc, ← tx_add]

namespace Localized
variable (h : c.Localized i f) (g : c.Plan)
include h

lemma peal_pi (a : ℤ → ℝ) (x : X) (θ : ℝ) :
    c.peal f a (x, θ + π) = c.peal f a (x, θ) :=
  tsum_congr fun _ => congrArg _ (h.parity _ _)

include g

lemma peal_where (a : ℤ → ℝ) {θ : ℝ} (t : c.peal f a (x, θ) ≠ 0) :
    ∃ j, c.Range j (Way.L / 200) x := by
  obtain ⟨n, p⟩ : ∃ n, f (c.shift n x, θ) ≠ 0 := by
    by_contra! e
    exact t (by simp [peal, e])
  obtain ⟨a, b, z, k, r⟩ := (h.location p).1
  have e (m : ℤ) : Cyl.shift (m * c.site.ticks) = m * c.site.period := by
    simp [Site.period, Cyl.shift, mul_assoc]
  refine ⟨c.nextID (-n) i, a, b, z, k, (c.unshift x n).symm.trans ?_⟩
  rw [r]
  unfold shift slide
  rw [← e]
  exact ((g.good.repeat_echo _).chart a z).symm

lemma align (p : c.Post j) (hy : y ∈ disk)
    {n : ℤ} {θ : ℝ} (k : f (c.shift n (c.χ j y), θ) ≠ 0) :
    i = c.nextID n j ∧ ‖y‖ ≤ Way.L / 100 := by
  have e : c.shift n (c.χ j y) = c.χ (c.nextID n j) y :=
    g.slide_chart p.1 p.2 n y
  rw [e] at k
  have r := (h.location k).1
  have kit := g.kit (p.next n)
  refine ⟨Strip.tile_unique g.good (.inr r) kit.has kit.home (kit.tile (le_of_lt hy)), ?_⟩
  obtain ⟨a, b, z, w, r⟩ := r
  exact kit.thin_only (le_of_lt hy) ⟨i, z, a, b, w, r⟩

lemma peal_eq (p : c.Post j) {n : ℤ} (e : i = c.nextID n j)
    (hy : y ∈ disk) (a : ℤ → ℝ) (θ : ℝ) :
    c.peal f a (c.χ j y, θ) = a n • f (c.χ i y, θ) := by
  unfold peal
  dsimp only
  rw [tsum_eq_single n]
  · rw [show c.shift n (c.χ j y) = c.χ (c.nextID n j) y from g.slide_chart p.1 p.2 n y, e]
  · intro k ne
    have z : f (c.shift k (c.χ j y), θ) = 0 :=
      of_not_not fun t => ne (g.next_inj j ((h.align g p hy t).1.symm.trans e))
    rw [z, smul_zero]

lemma peal_germ (p : c.Post j) (a : ℤ → ℝ) (hy : y ∈ disk) (b : c.χ j y 0 ≤ 3 * c.site.period) :
    (∀ᶠ z in 𝓝 y, ∀ θ, c.peal f a (c.χ j z, θ) = 0) ∨
    ∃ n : ℤ, -9 ≤ n ∧ c.Post i ∧ ‖y‖ ≤ Way.L / 12 ∧
      ∀ᶠ z in 𝓝 y, ∀ θ, c.peal f a (c.χ j z, θ) = a n • f (c.χ i z, θ) := by
  have T := g.regular.one_le_period
  have d := disk_open.eventually_mem hy
  by_cases k : ‖y‖ ≤ Way.L / 12 ∧ ∃ n : ℤ, -9 ≤ n ∧ i = c.nextID n j
  · obtain ⟨v, n, pn, e⟩ := k
    exact .inr ⟨n, pn, by rw [e]; exact p.next n, v, d.mono fun _ dz => h.peal_eq g p e dz a⟩
  left
  have t : ∀ᶠ z in 𝓝 y, c.χ j z 0 < 4 * c.site.period :=
    ((continuous_apply 0).continuousAt.comp
      ((g.kit p).cd (le_of_lt hy)).continuousAt).eventually
        (gt_mem_nhds (b.trans_lt (by linarith only [T])))
  have r : ∀ᶠ z in 𝓝 y, ‖y‖ - Way.L / 20 < ‖z‖ :=
    continuous_norm.continuousAt.eventually
      (lt_mem_nhds (sub_lt_self _ (by norm_num [Way.L])))
  filter_upwards [d, t, r] with z dz tz rz θ
  have e (n : ℤ) : f (c.shift n (c.χ j z), θ) = 0 := by
    by_contra v
    obtain ⟨w, l⟩ := h.align g p dz v
    refine k ⟨by linarith only [l, rz, Way.L_pos], n, ?_, w⟩
    have b := (h.location v).2
    simp only [shift, slide, Pi.add_apply, tx_zero] at b
    have u : (-9 : ℝ) ≤ n := le_of_mul_le_mul_right (by linarith only [b, tz])
      (zero_lt_one.trans_le T)
    exact_mod_cast u
  simp [peal, e]

end Localized

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Room → E)} {m : Hy ℝ}

private lemma static {b : Budget} {σ : Hy (X → X)} {q : Hy (X → ℝ)}
    (v : Veil b σ q m f) (θ : Hy ℝ) :
    SmoothJetAt b m (fun y => f (σ y, θ - q y)) 0 :=
  v.along (.of_forall rfl) ((sj_id_zero X).mono_budget (Budget.base_le b))
    (by simp only [sub_self]; exact JAt.zero)

lemma Swell.exterior (v : c.Swell i m f) (t : c.OpenWater i x) (θ : Hy ℝ) :
    Magnify c.pay (h c.scale) (h c.scale) x m (fun y => f (y, θ - c.K * c.pat.Φ y)) :=
  static (v.sea _ t) θ

lemma Swell.radar (v : c.Swell i m f) (s : c.Station i) (t : Box x) (θ : Hy ℝ) :
    Magnify c.pay (h c.scale) c.fleck x m (fun y => f (c.χ i y, θ - c.K * y 0)) :=
  static (v.bay s _ t) θ

end

lemma Swell.peal {m : Hy ℝ} {f : Hy (Room → Ten ℝ)}
    (v : c.Swell i m f) (g : c.Start) (k : Ev (c.Localized i f)) {a : Hy (ℤ → ℝ)}
    (cost : ∀ n : Hy ℤ, Ev (-9 ≤ n) → a n ≲[c.pay] 1)
    {j : Hy UnitID} (p : c.Local j) (hy : Ev (x ∈ disk))
    (t : Ev (c.χ j x 0 ≤ 3 * c.site.period)) (θ : Hy ℝ) :
    Magnify c.pay (h c.scale) c.fleck x m (fun y => c.peal f a (c.χ j y, θ - c.K * y 0)) := by
  rcases ev_or.mp ((((k.and g.plan).and p).and (hy.and t)).mono fun z =>
    z.1.1.1.peal_germ z.1.1.2 z.1.2 a z.2.1 z.2.2) with e | e
  · have z : Magnify c.pay (h c.scale) c.fleck x m (fun _ => (0 : Ten ℝ)) := JAt.zero
    exact z.local_eq (e.mono fun w => w.mono fun _ w => w _)
  · obtain ⟨n, e⟩ := ev_exists.mp e
    obtain ⟨l, p, y, w⟩ := (show Ev (-9 ≤ n) ∧ c.Local i ∧ Box x ∧
        Ev (∀ᶠ z in 𝓝 x, ∀ θ, c.peal f a (c.χ j z, θ) = a n • f (c.χ i z, θ)) from by
      simpa only [ev_and] using e)
    have r : Magnify c.pay (h c.scale) c.fleck x m
        (fun y => a n • f (c.χ i y, θ - c.K * y 0)) :=
      (Tally.smul _ (v.radar (g.station p) y θ)).mono (by ugrow [cost n l])
    exact r.local_eq (w.mono fun w => w.mono fun _ w => w _)

end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
