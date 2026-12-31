module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Paper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlRestForecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery.Saga
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismFieldProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.PRSControlTables
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Publishing the laser games

Read physical metrics from the combined exterior/interior WKB histories
and discharge the interface to synchronization and connector selection
(`Gate.Paper`). The result is `Gate.API`.

The file is in two main parts:

* The picture for snapshots already giving accuracy of all orders:
  `Broadcast` and `Cast` bundle the data. Assemble the full focusing
  pattern; then cover the through-focus regions for the equation
  errors, so we can apply the exterior and sealing results
  (`Broadcast.forecast`, `Cast.dealt`).
* Obtaining such pictures from sequences of finite-order approximations.
  Along tracks the evaluations are Cauchy as in `Gate.Ink.Scored`
  (also estimates for families: `scored`). This enables us to use
  the ordinary selection in `Gate`. The passage to all orders for
  that selection uses saturation (`shadow`, `shadow_cast`).
  Saturation also supplies missing gauge accuracy at *finite*
  orders on the history to be rebased (`muffled`).

We use `Develop` to read physical fields and `Saga` for rebasing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stab Stab.Laser
open Filter EAlg WJ Stab.Laser.GlobalK Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef Cyl Optic
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Games (Gain)
open Control.Stage (Book)

/-! ## Saturated snapshots

### Through-focus accuracy -/

/-- Focusing signature and residual accuracy in one zoom. -/
def Lit (t : Scale) (d : Hy Gain) (n : ℕ) (q : Hy Inlet) (l : Hy Through.Lamp)
    (u : Hy Shop.State) : Prop :=
  let p : Pier := ⟨q.c, Way.L, q.spread, t⟩
  p.Glint reach (l.castLight q d) u ∧ p.Focus reach n (q.c.error t.a u)

lemma Lit.plateau (t : Scale) (d : Hy Gain) (n : ℕ) {α : Type}
    (q : Hy (α → Inlet)) (l : Hy (α → Through.Lamp)) (f : Hy (α → Shop.State)) :
    Plateau (fun x : Hy α => Lit t d n (q x) (l x) (f x)) :=
  .and (Pier.Glint.plateau t Way.L reach (fun x => (q x).c) (fun x => (q x).spread)
    (fun x => (l x).castLight (q x) d) f)
    (Pier.Focus.plateau t Way.L reach n (fun x => (q x).c) (fun x => (q x).spread)
      (fun x => (q x).c.error t.a (f x)))

def Bright (w : Theater) (d : Hy Gain) (n : ℕ) (u : Hy Book) : Prop :=
  ∀ i : Hy UnitID, Ev (w.site.home i) →
    Lit w.scale d n (w.site.inlet i) (w.site.lamp i) (u.1 i)

lemma Bright.plateau (w : Theater) (d : Hy Gain) (n : ℕ) : Plateau (Bright w d n) := by
  unfold Bright
  apply over w.site.home
  exact Lit.plateau w.scale d n (fun z : Book × UnitID => w.site.inlet z.2)
    (fun z => w.site.lamp z.2) (fun z => z.1.1 z.2)

lemma Bright.lit {w : Theater} {d : Hy Gain} {n : ℕ} {u : Hy Book}
    (h : Bright w d n u) (g : Studio w) {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    Lit w.scale d n (w.site.inlet i) (w.site.lamp i) (copy w.site u i) := by
  let j : Hy UnitID := i.reduce w.site.ticks
  have e : Ev ((w.site.inlet i, w.site.lamp i) = (w.site.inlet j, w.site.lamp j)) := by
    filter_upwards [g.pos, hi] with _ p hi
    exact Prod.ext (p.twin_reduce hi).inlet (p.twin_reduce hi).lamp
  exact ((Lit.plateau w.scale d n Prod.fst Prod.snd (fun _ => copy w.site u i)).ev_congr e).mpr
    (h j (g.home hi))

/-- Accuracy on one component for a reply. -/
def BrightD (w : Theater) (r : Ask) (n : ℕ) (b : Bool) (u v : Hy Book) : Prop :=
  ∀ i : Hy UnitID, Ev (r.cue.uses w.site i) → (quay w i).Focus reach n
    ((quay w i).c.dError (Optic.force w r (i, b)) w.scale.a (u.1 i) (v.1 i))

lemma BrightD.plateau (w : Theater) (r : Ask) (n : ℕ) (b : Bool) :
    Plateau (fun z : Hy (Book × Book) => BrightD w r n b z.1 z.2) := by
  unfold BrightD
  apply over (r.cue.uses w.site)
  exact Pier.Focus.plateau w.scale Way.L reach n
    (fun z : (Book × Book) × UnitID => (w.site.inlet z.2).c)
    (fun z => (w.site.inlet z.2).spread)
    (fun z => (w.site.inlet z.2).c.dError (Optic.force w r (z.2, b)) w.scale.a
      (z.1.1.1 z.2) (z.1.2.1 z.2))

section

variable {w : Theater} {d : Hy Gain} {j : Job} {u : Hy Book} {v : Hy (Duo Book)}

abbrev leaf (v : Hy (Duo Book)) : Hy (Duo Film) :=
  fun a => (v a).2

abbrev sign (j : Job) := Ask.reply j

abbrev response (w : Theater) (j : Job) (u : Hy Book) (v : Hy (Duo Book)) : Hy (Duo Fabric) :=
  branch w (sign j) u v

lemma Studio.run (s : Studio w) (l : Limited d) : Proper w .run d :=
  ⟨s.online, l, by simp⟩

lemma Studio.reply (s : Studio w) (l : Limited d) (h : j.Valid w d) : Proper w (sign j) d :=
  ⟨s.online, l, fun _ e => by cases e; exact h⟩

/-- Nonlinear snapshot conditions for publishing.
As well as the expansion estimates to all orders, this bundle
includes the regularity properties deduced at the evaluation. -/
structure Broadcast (w : Theater) (d : Hy Gain) (u : Hy Book) : Prop extends Printing w u where
  limited : Limited d
  leading : Light.Leading w d
  capture : Capture w (w.site.lantern d) u
  rates (n : ℕ) : Rate w .run d n 0 (fun _ => u.2)
  bright (n : ℕ) : Bright w d n u

/-- Saturated linear data at one published snapshot. -/
structure Cast (w : Theater) (d : Hy Gain) (j : Job) (u : Hy Book)
    (v : Hy (Duo Book)) : Prop extends Broadcast w d u where
  valid : j.Valid w d
  wind : Wind w (sign j)
  both : CaptureD w (w.site.lantern d) (sign j) u v
  lines (n : ℕ) : Rate w (sign j) d n u.2 (leaf v)
  accuracy (n : ℕ) (a : Bool) : BrightD w (sign j) n a u (v a)

lemma Broadcast.proper (f : Broadcast w d u) : Proper w .run d :=
  f.toStudio.run f.limited

lemma Cast.line_proper (f : Cast w d j u v) : Proper w (sign j) d :=
  f.toStudio.reply f.limited f.valid

end

section
open Forward

/-! ### Assembling patterns

Combine exterior and zoom descriptions with oscillation-angle
extension, checking agreement (`Canvas.project`). Then verify that
the resulting pattern has all the focusing estimates needed later
(`Broadcast.pattern`).
-/

section
variable (s : Site) (d : Gain) (u : Book)

def projection (i : UnitID) : Pattern :=
  Through.window s d i (copy s u i)

def background (b : Bool) : Pattern where
  U p := shot s u.2 (putAt b p.1) p.2
  V y := u.2.g (putAt b y)
  Φ y := s.carrier (putAt b y) + u.2.p (putAt b y)
  A y := sample (s.lantern d) (putAt b y)
  φ := 0
  trace := 0

open Classical in
def patch (b : Bool) (y : V 4) : Pattern :=
  if putAt b y ∈ s.exterior then background s d u b
  else if h : ∃ i, s.has i ∧ putAt b y ∈ s.diamond i Way.maxT then
    projection s d u h.choose
  else background s d u b

def screening (b : Bool) : Pattern where
  U p := (patch s d u b p.1).U p
  V y := (patch s d u b y).V y
  Φ y := (patch s d u b y).Φ y
  A y := (patch s d u b y).A y
  φ i := (projection s d u i).φ i
  trace i := (projection s d u i).trace i

/-- Finitary conditions for assembling the patterns. -/
structure Canvas : Prop extends Position s, Developed s u where
  copies : Copies s u.2
  light {i} : s.has i → Set.EqOn (s.way.liftV i (s.lantern d)) (s.seed d i)
    (Prod.fst ⁻¹' (s.inlet i).overlap reach)
  layer {i} : s.has i → ∀ z ∈ (s.inlet i).overlap reach, Match s i (copy s u i) u.2 z

variable {s} {y : V 4} {b : Bool} {i : UnitID}

lemma shown (he : putAt b y ∈ s.exterior) :
    Shown s (s.lantern d) u.2 b (screening s d u b) y := by
  have e : patch s d u b y = background s d u b := ite_eq_left he
  constructor <;> try intro
  all_goals dsimp only [screening]; rw [e]; rfl

lemma aperture (he : putAt b y ∈ s.exterior) (ha : Aperture s b y) :
    putAt b y ∈ s.aperture := by
  obtain ⟨i, l, o, a⟩ := ha
  exact ⟨he, b, y, i, l, o, rfl, a⟩

lemma display_radius : 10 * Way.L ≤ reach := by norm_num [reach, Way.L]

lemma field_rad (hy : y ∈ Way.field) : rad (sp y) ≤ 0.139 :=
  (show rad (sp y) < 0.138 from hy).le.trans (by norm_num)

lemma Position.parts (p : Position s) (b : Bool) (hy : y ∈ Way.field) :
    putAt b y ∈ s.exterior ∨ ∃ i, s.has i ∧ b = i.origin ∧ y ∈ s.way.diamond i reach := by
  rcases p.chamber_cover (b := b) ((field_rad hy).trans (by norm_num)) with h | ⟨i, hi, hb, hy⟩
  · exact .inl h
  exact .inr ⟨i, hi, hb, s.way.diamond_mono i reach_range.1 hy⟩

namespace Canvas
variable {d u} (p : Canvas s d u)
include p

/-- Consistency on the diamond. The global phase only has to
coincide within the aperture. -/
lemma project (hi : s.has i) (hy : y ∈ s.way.diamond i reach) :
    let P := screening s d u i.origin
    let Q := projection s d u i
    (∀ θ, P.U (y, θ) = Q.U (y, θ)) ∧ P.V y = Q.V y ∧ P.A y = Q.A y ∧
    (Aperture s i.origin y → P.Φ y = Q.Φ y) := by
  dsimp only
  by_cases he : putAt i.origin y ∈ s.exterior
  case neg =>
    have hd : putAt i.origin y ∈ s.diamond i Way.maxT :=
      ⟨y, s.way.diamond_mono i reach_le hy, rfl⟩
    have h : ∃ j, s.has j ∧ putAt i.origin y ∈ s.diamond j Way.maxT := ⟨_, hi, hd⟩
    have hp : patch s d u i.origin y = projection s d u i := by
      rw [patch, ite_eq_right he, dite_eq_left h,
        p.diamond_unique h.choose_spec.1 hi h.choose_spec.2 hd]
    simp only [screening, hp, implies_true, and_self]
  have a := shown d u he
  let z := s.way.zoom i y
  have e : s.way.here i z = putAt i.origin y := by rw [Way.here, p.good.blow_zoom hi]
  have hd : z ∈ (s.inlet i).c.diamond reach := (p.good.inlet_diamond hi _ reach_le y).mpr hy
  have ho := (p.zoom_overlap hi reach_le hd).mpr (e.symm ▸ he)
  have m := p.layer hi z ho

  have det := (p.laws hi ((s.inlet i).c.diamond_mono reach_le hd)).link_det
  have inv {v r} (hv : v = s.way.link i z *ᵥ r) : r = (s.way.link i z)⁻¹ *ᵥ v := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mulVec]
  refine ⟨fun θ => ?_, ?_, ?_, fun ap => ?_⟩
  · rw [a.U, ← e]
    exact inv (m.shot p.toPosition θ)
  · rw [a.mean, ← e]
    exact inv m.slow
  · rw [a.A, ← e]
    have l (θ) : s.seed d i (z, θ) = s.way.link i z *ᵥ s.lantern d (s.way.here i z, θ) :=
      (p.light hi (x := (z, θ)) ho).symm
    exact Prod.ext (inv (l 0)) (inv (l _))
  · rw [a.Φ, ← e]
    refine (m.phase ?_).symm
    rw [e]
    exact aperture he ap

lemma agrees (hi : s.has i) (hb : b = i.origin) :
    Through.Agrees s d i (copy s u i) (screening s d u b) := by
  rw [hb]
  have h y hy := p.project (y := y) hi (s.way.diamond_mono i display_radius hy)
  exact ⟨fun _ hy => (h _ hy).1, fun _ hy => (h _ hy).2.1,
    fun _ hy => (h _ hy).2.2.1, rfl, rfl, fun _ hy => (h _ hy).2.2.2⟩

lemma physical (b : Bool) (hy : y ∈ Way.field) :
    (screening s d u b).U (y, 0) = image s u (putAt b y) := by
  rcases p.parts b hy with he | ⟨i, hi, rfl, hd⟩
  · rw [(shown d u he).U, shot, add_zero, image_exterior _ he]
    rfl
  rw [(p.project hi hd).1]
  let z := s.way.zoom i y
  have hz : z ∈ (s.inlet i).c.diamond reach := (p.good.inlet_diamond hi _ reach_le y).mpr hd
  have h := (p.film_lift hi hz).mpr (p.zoom hi hz)
  rw [p.film_here hi, Way.here, p.good.blow_zoom hi] at h
  exact h

lemma metric (b : Bool) (hy : y ∈ Way.field) :
    ((screening s d u b).toCanon s b).U (y, 0) = House.outU b (photo s u) y := by
  change Bank.encode (s.mint.frame b y) ((screening s d u b).U (y, 0)) = _
  rw [p.physical b hy]
  unfold House.outU
  rw [gout, met, photo, Bank.Mint.metric, puncture, Set.indicator_of_mem]
  · rfl
  · exact putAt_ne b y

lemma repeats : s.way.Repeat s.ticks := by
  simpa only [one_mul] using! p.good.repeat_echo 1

lemma twin_tick (hi : s.has i) : Twin s i s (i.shift s.ticks) s.ticks := by
  simpa only [one_mul] using p.twin hi 1

omit p in
lemma copy_tick : copy s u (i.shift s.ticks) = copy s u i := by
  unfold copy
  rw [show (i.shift s.ticks).reduce s.ticks = _ by
    simpa only [one_mul] using i.reduce_shift_mul 1 s.ticks]

lemma echo_phase (b : Bool) (hi : s.has i) (j : Bool) (y : V 4) :
    (screening s d u b).φ (i.shift s.ticks) j (y + tx s.period 0) =
    (screening s d u b).φ i j y := by
  simp only [screening, projection, Through.window, Site.period, p.repeats.zoom hi,
    (p.twin_tick hi).inlet, copy_tick]

lemma echo_mean (b : Bool) (hy : y ∈ Way.field) :
    (screening s d u b).V (y + tx s.period 0) = (screening s d u b).V y := by
  rcases p.parts b hy with he | ⟨i, hi, rfl, hd⟩
  · have h : putAt b (y + tx s.period 0) ∈ s.exterior := by
      rw [Site.period, putAt_dy]
      exact p.dy_tick.mpr he
    rw [(shown d u h).mean, (shown d u he).mean, Site.period, putAt_dy]
    simpa only [one_mul] using (p.copies.repeats he 1).1.symm
  have h := p.project (i := i.shift s.ticks) hi ((p.repeats.diamond hi _ _).mpr hd)
  rw [(p.project hi hd).2.1]
  refine h.2.1.trans ?_
  have hs : ‖s.way.zoom i y‖ < 1 :=
    p.zoom_small hi ((p.good.inlet_diamond hi _ le_rfl y).mpr
      (s.way.diamond_mono i reach_le hd))
  simp only [projection, Through.window, Through.Ports.back, p.repeats.zoom hi,
    (p.twin_tick hi).link hs, (p.twin_tick hi).inlet, copy_tick]

end Canvas
end

/-! ### Reading eikonal for the slow canonical state -/

lemma Shown.eik {s : Site} {Γ : WaveFn} {f : Film} {b : Bool} {P : Pattern} {y : V 4}
    (h : ∀ᶠ z in 𝓝 y, Shown s Γ f b P z) :
    Bank.ratio (s.mint.par b y) (f.g (putAt b y)) *
        symb ((P.toCanon s b).g y) (grad P.Φ y) =
      (Head.run s).phase b (small s) 0 (fun _ => f) false y := by
  have e : P.Φ =ᶠ[𝓝 y] (s.carrier + f.p) ∘ putAt b :=
    h.mono fun _ hz => hz.Φ
  simp only [Pattern.g, Pattern.toCanon, h.self_of_nhds.mean]
  rw [grad_congr e, ← symb_smul]
  change symb (Bank.qform.a (s.mint.par b y, f.g (putAt b y))) _ =
    symb (Bank.qform.a (s.mint.param b f.β (-f.j) y, f.g (putAt b y)))
      (grad ((s.carrier + f.p) ∘ putAt b) y)
  rw [Bank.Mint.a_param]

lemma Exposed.eik {w : Theater} {Γ : Hy WaveFn} {f : Hy Film} {b : Bool}
    {P : Hy Pattern} {y : Hy (V 4)}
    (h : Exposed w Γ f b P y) (s : Studio w) (hy : Ev (y ∈ Way.field))
    (r : DelRate w .run 6 0 (fun _ => f)) (ha : Ev (Aperture w.site b y)) :
    symb ((P.toCanon w.site b).g y) (grad P.Φ y) ≲[w.scale.sub] w.scale.a ^ 2 / w.scale.K := by
  have v := (h.mean h.ext).value
  have vr : ‖f.g (putAt b y)‖ ≺[w.scale.sub] 1 := by ugrow [v, w.scale.a_sub]
  have q := s.safe.chamber b (hy.mono fun h => field_rad h)
  have l := (q.margin (fun h => vr (h.mono w.level_le_sub))).ratio_lb.mono w.level_le_sub
  have d := (r.phase b false y (hy.and ((h.ext.and ha).mono fun he =>
    Gallery.aperture he.1 he.2))).val
  simp only [Ask.z, run_weight, mul_one] at d
  have z := Budget.Bound.trans (.norm_ev_eq (h.shown.mono fun h => Shown.eik h)) d
  simp only [Real.norm_eq_abs] at z
  ugrow [z, l, w.scale.a_pow]

/-! ### The assembled pattern -/

namespace Broadcast
variable {w : Theater} {d : Hy Gain} {u : Hy Book}
variable (h : Broadcast w d u)
include h

lemma canvas : Ev (Canvas w.site d u) := by
  filter_upwards [h.toStudio.pos, h.capture.developed, copies_diff h.toStudio h.capture.level,
    h.leading.edge reach_range, h.capture.overlap] with _ p g t l m
  exact ⟨p, g, t.toCopies, fun hi => l _ hi, fun hi => m _ hi⟩

lemma exterior [FieldAPI] (b : Bool) {y : Hy (V 4)} (hy : Ev (y ∈ Way.field))
    (he : Ev (putAt b y ∈ w.site.exterior)) :
    Pattern.Edge w.toLoc b 0 ((screening w.site d u b).toCanon w.site b).g
      (screening w.site d u b) y := by
  have g := h.toStudio
  suffices e : Exposed w (w.site.lantern d) u.2 b (screening w.site d u b) y from
    e.edge (e.eik h.toStudio hy (h.rates 6).accuracy)
  refine ⟨h.capture.toClear, he, within (hy.mono fun h => field_rad h),
    (g.germ he).mono (fun u => u.mono fun _ hz => shown _ _ hz), ?_, ?_, ?_⟩
  · filter_upwards [g.germ he, h.leading.circular] with _ t c
    filter_upwards [t] with z hz using Shown.carrier_form (c.1 _ hz)
  · filter_upwards [g.pos, hy] with _ p hy hn ha
    obtain ⟨_, i, l, o, m, t⟩ := (p.beam_iff hy).mp ha
    exact hn ⟨i, l, o, m, by linarith only [t, p.age_high o.has]⟩
  · filter_upwards [g.pos, hy, he] with _ p hy he ha
    exact p.carrier_eq hy (p.aperture_surround (Rest.Gallery.aperture he ha))

lemma window [Through.Windows] (b : Bool) {i : Hy UnitID}
    (hi : Ev (w.site.has i ∧ b = i.origin)) :
    (∀ y : Hy (V 4), Ev (y ∈ w.site.way.diamond i (10 * Way.L)) →
      Pattern.Edge w.toLoc b 0 ((screening w.site d u b).toCanon w.site b).g
        (screening w.site d u b) y) ∧
      Pattern.Core w.toLoc b 0 ((screening w.site d u b).toCanon w.site b).g
        (screening w.site d u b) i := by
  have has := (ev_and.mp hi).1
  have bld n := (h.bright n).lit h.toStudio has
  refine Through.Windows.good h.toStudio.online hi h.limited
    ((h.capture.stamp has).mono display_radius)
    ((bld 0).1.mono display_radius) (fun n => (bld n).2.mono display_radius) ?_
  filter_upwards [h.canvas, hi] with _ p hi using p.agrees hi.1 hi.2

theorem pattern [Through.Windows] [FieldAPI] (b : Bool) :
    Pattern.Bank w.toLoc b (screening w.site d u b) := by
  refine ⟨fun y hy => ?_, fun _ hi => (h.window b hi).2,
    h.canvas.mono (fun p _ hy => p.echo_mean b hy),
    h.canvas.mono (fun p _ hi _ _ _ _ j => p.echo_phase b hi j _)⟩
  rcases ev_or.mp ((h.toStudio.pos.and hy).mono fun ⟨p, hy⟩ =>
      p.chamber_cover (b := b) ((field_rad hy).trans (by norm_num))) with he | hd
  · exact h.exterior b hy he
  obtain ⟨i, hi⟩ := ev_exists.mp hd
  exact (h.window b (hi.mono fun a => ⟨a.1, a.2.1⟩)).1 y
    (hi.mono fun a => w.site.way.diamond_mono i (by norm_num [Way.L]) a.2.2)

/-- A profile backing the decoded metric.
Here the negligible error required by the forward solve is literally zero. -/
theorem profile [Through.Windows] [FieldAPI] (b : Bool) :
    ∃ P : Hy Pattern, Pattern.Bank w.toLoc b P ∧
      ∀ x : Hy (V 4), Ev (x ∈ Way.field) →
      ∀ j : ℕ, jnorm j (fun y => (P.toCanon w.site b).U (y, 0) -
        House.outU b (photo w.site u) y) x ≺₀[w.scale.poly] 1 := by
  refine ⟨_, h.pattern b, fun x hx j => .inl ?_⟩
  filter_upwards [h.canvas, hx] with _ p hx
  refine (jnorm_congr ?_).trans jnorm_zero_fun
  filter_upwards [Way.isOpen_field.mem_nhds hx] with y hy
  exact sub_eq_zero.mpr (p.metric b hy)

end Broadcast

end

section

variable {w : Theater} {d : Hy Gain} {j : Job} {u : Hy Book} {v : Hy (Duo Book)}

/-! ### Global regularity of linear evaluations -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)}

lemma smooth (z : Ev (f 0 = 0)) (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → Ev (ContDiffAt ℝ ∞ f x)) :
    Ev (IsCd ∞ f) := by
  have e : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) := ev_forall.mpr fun x => ev_imp.mpr (h x)
  exact (z.and e).mono fun ⟨z, e⟩ => ⟨z, e _⟩

lemma cyl_gauge {B : Budget} {A : Hy ℝ}
    (sm : Ev (IsCd ∞ f))
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → CJ B A f x)
    (n : ℕ) : f ≲g[B, cdGauge n] A :=
  .tiny_of_cnorm (sm.mono fun s => s.of_le (by exact_mod_cast le_top))
    fun x hx => ((h x hx).jet n).bound

end

lemma strip_radius {y : Hy (V 4)} (hy : Ev (strip w.site y)) :
    Ev (rad (sp y) ≤ 0.139) :=
  hy.mono fun h => h.1.trans (by norm_num)

namespace Cast
variable (f : Cast w d j u v)
include f

lemma twist : Ev (Twist w.site j.z X (response w j u v)) :=
  f.both.line_developed.mono fun g => g.twist

variable [Through.Kinetics] [FieldAPI]

lemma strip_jets (a b : Bool) (y : Hy (V 4)) (hy : Ev (strip w.site y)) :
    CJ w.scale.poly 1 (response w j u v a) (putAt b y) :=
  line_tile f.toStudio f.both f.wind b a (within (strip_radius hy)) (hy.mono And.right)

lemma cost (a : Bool) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    CJ w.scale.poly (1 * w.site.weight j.z x) (response w j u v a) x :=
  f.wind.price_tiles w.scale.sub_le f.twist
    (fun c b _ h g => f.strip_jets b c _ (h.and g)) a x hx

lemma regular (a : Bool) : Ev (IsCd ∞ (response w j u v a)) :=
  Gallery.smooth (f.both.line_developed.mono fun g => g.void a) fun x hx => (f.cost a x hx).cd hx

lemma poly (a : Bool) (h : ¬j.pin) : CdPoly w.site.K (response w j u v a) :=
  cyl_gauge (B := w.scale.poly) (f.regular a) fun x hx =>
    (f.cost a x hx).mono (.of_ev_eq ((f.valid.ctrl h).mono fun e => by
      rw [w.site.weight_unit e.1, mul_one]))

end Cast

/-! ### Interior residual transfer

We work in a fundamental strip, on diamonds where the zoom
description applies and controls are muted. By the bank zoom laws,
the equation for that zoom is exactly a rescaling and frame change
of the equation to be estimated (`SetUp.raw`). Similarly,
`SetUp.delta` transfers residual *minus* force for the linear
evaluation. So we can pay for these by through-focus accuracy
(`Broadcast.interior`, `Cast.delta`).

For pinning, the estimate is only needed in one chamber; we have
slot data there, not in both.
-/

section

abbrev error (s : Site) (b : Bool) (y : V 4) (u : Book) :=
  Bank.form.resid (stage s b y u.2 (image s u))

abbrev linearError (s : Site) (b : Bool) (y : V 4) (u : Book) (v : Film) (h : Fabric) :=
  fderiv ℝ Bank.form.resid (stage s b y u.2 (image s u)) (dstage b y v h)

def liftForce (s : Site) (i : UnitID) (z : V 4) (v : Ten ℝ) :=
  s.way.span i ^ 2 • (s.way.link i z *ᵥ v)

abbrev full (s : Site) (i : UnitID) (u : Book) :=
  (s.inlet i).c.cam (small s) (u.1 i) 0

abbrev muted (b : Bool) (y : V 4) (f : Film) :=
  Bank.dp b f.β (-f.j) y = 0

structure SetUp (s : Site) (i : UnitID) (b : Bool) (y z : V 4) (u : Book) : Prop where
  origin : i.origin = b
  blow : s.way.blow i z = y
  laws : s.way.ZoomLaws s.T i z
  smooth : ContDiffAt ℝ ∞ (image s u) (putAt b y)
  sound : Bank.Sound (s.mint.par b y) (image s u (putAt b y))
  germ : full s i u =ᶠ[𝓝 z] s.way.fullU i (image s u)
  mute : muted b y u.2

namespace SetUp
variable {s : Site} {i : UnitID} {b : Bool} {y z : V 4} {a : Book}
variable (p : SetUp s i b y z a)
include p

lemma raw : (s.inlet i).c.equation (full s i a) z = liftForce s i z (error s b y a) := by
  obtain ⟨rfl, rfl, g, sm, sound, e, m⟩ := p
  rw [Cove.equation, j2_congr e, error, stage, Bank.Mint.param, m, add_zero]
  exact g.resid sm sound

lemma lin (v : Film) (mv : muted b y v) (h H : Fabric)
    (sm : ContDiffAt ℝ ∞ h (putAt b y)) (germ : H =ᶠ[𝓝 z] s.way.liftU i h) :
    (s.inlet i).c.dEquation (full s i a) H z =
      liftForce s i z (linearError s b y a v h) := by
  obtain ⟨rfl, rfl, g, u, sound, e, m⟩ := p
  rw [Cove.dEquation, j2_congr e, j2_congr germ, linearError, stage, dstage, Bank.Mint.param,
    m, mv, add_zero, Reduced.lin_resid]
  · exact g.dresid u sound sm
  · exact g.fullU_good sound

lemma delta (v : Film) (mv : muted b y v) (h H : Fabric)
    (sm : ContDiffAt ℝ ∞ h (putAt b y)) (germ : H =ᶠ[𝓝 z] s.way.liftU i h)
    (c : ℝ) (f : Fabric) :
    (s.inlet i).c.dEquation (full s i a) H z - c • s.way.liftR i f z =
      liftForce s i z (linearError s b y a v h - c • f (putAt b y)) := by
  rw [p.lin v mv h H sm germ, Way.liftR, Way.liftU, Way.here, p.origin, p.blow]
  simp only [liftForce, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
  rw [smul_comm c]

end SetUp
end

/-! ### Points not handled by exterior evaluations -/

structure Dot (w : Theater) (i : Hy UnitID) (b : Bool) (y : Hy (V 4)) : Prop
    extends Cell w i b y where
  strip : Ev (strip w.site y)

abbrev Inside (w : Theater) (b : Bool) (y : Hy (V 4)) :=
  Ev (strip w.site y ∧ putAt b y ∉ w.site.exterior)

variable {i : Hy UnitID} {b : Bool} {y : Hy (V 4)}

lemma Studio.dot (g : Studio w) (hy : Inside w b y) :
    ∃ i : Hy UnitID, Dot w i b y := by
  obtain ⟨s, e⟩ := ev_and.mp hy
  obtain ⟨i, p⟩ := (g.cover b (within (strip_radius s))).resolve_left (ev_not.mp e)
  exact ⟨i, p, s⟩

abbrev pixel (w : Theater) (i : Hy UnitID) (y : Hy (V 4)) : Hy (V 4) :=
  w.site.way.zoom i y

namespace Dot
variable (p : Dot w i b y)
include p

lemma saved : Ev (w.site.home i) := p.home (p.strip.mono And.right)

lemma used (side : j.pin → b = j.side) :
    Ev ((sign j).cue.uses w.site i) := by
  filter_upwards [p.saved, p.origin] with _ h e
  unfold Cue.uses
  split
  · rename_i pin
    exact ⟨h, e.symm.trans (side pin)⟩
  · exact h

lemma hall : (quay w i).Hall reach :=
  p.toStudio.hall p.has

lemma laws : Ev (w.site.way.ZoomLaws w.site.T i (pixel w i y)) := by
  filter_upwards [p.pos, p.has, p.zoom_max] with _ g h z using g.laws h z

lemma unpack {h : Hy (Ten ℝ)}
    (e : ‖liftForce w.site i (pixel w i y) h‖ ≺[w.scale.poly] 1) :
    ‖h‖ ≺[w.scale.poly] 1 := by
  let L : Hy (Mat 10 10) := w.site.way.link i (pixel w i y)
  change ‖w.site.way.span i ^ 2 • (L *ᵥ h)‖ ≺[_] _ at e
  have s := (p.seat p.has).span.mono (w.level_le_sub.trans w.scale.sub_le)
  have u : ‖L *ᵥ h‖ ≺[w.scale.poly] 1 := by
    simp only [norm_smul] at e
    ugrow [s, e]
  exact Budget.Bound.trans_strict
    (.trans (.norm_ev_eq (p.laws.mono fun g => by
      dsimp only [L]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.link_det),
        Matrix.one_mulVec])) (mv_bound (p.inv_cost.val.mono w.scale.sub_le) .rfl)) u

lemma nhds :
    Ev (∀ᶠ z in 𝓝 (pixel w i y), z ∈ (w.site.inlet i).c.diamond reach) := by
  filter_upwards [(p.core p.has).core, p.zoom] with _ g z
  exact (g.diamond_open reach_le).mem_nhds z

lemma reserve (pin : Prop) :
    Ev (∀ᶠ x in 𝓝 (putAt b y), x ∈ w.settle.reserve pin) := by
  filter_upwards [p.pos, p.has, p.at_y, p.origin, p.online.diamond_reserve] with _ g hi z e r
  have a : putAt b y ∈ w.site.diamond i reach := ⟨y, z, by rw [e]⟩
  exact Eventually.mono ((g.open_diamond hi reach_le).mem_nhds a) fun _ hx =>
    r i hi pin (w.site.diamond_mono i reach_range.2.le hx)

lemma mute [Bank.API] {r : Ask} {h : Hy (Duo Film)} (l : SlowRow w r h) (a : Bool) :
    Ev (muted b y (h a)) := by
  filter_upwards [p.reserve r.pin, l.β.quiet, l.j.quiet] with _ m v g
  refine Eq.trans (Bank.dp_congr (m.mono fun x hx => v x hx a) ?_) (Bank.dp_zero ..)
  rw [Pi.neg_apply, g _ m.self_of_nhds, neg_zero]; rfl

lemma setup [FieldAPI] [Bank.API] (f : Broadcast w d u) :
    Ev (SetUp w.site i b y (pixel w i y) u) := by
  have safe :=
    ((p.safe.chamber b (strip_radius p.strip)).margin (f.toPrinting.low (putAt b y))).sound
  filter_upwards [p.origin, p.blow, p.laws, p.saved, f.toPrinting.shell.cd, safe, p.nhds,
    f.capture.developed, p.mute f.capture.level.toSlowRow false] with _ o e g hi sm safe z d m
  refine ⟨o.symm, e, g, sm.contDiffAt (putAt_ne _ _), safe, ?_, m⟩
  filter_upwards [z] with x hx
  have r := d.zoom hi.1 hx
  rw [copy_home hi, inset, Pi.sub_apply] at r
  exact sub_eq_iff_eq_add'.mp r

end Dot

lemma Broadcast.interior [FieldAPI] [Bank.API] [SnapshotAPI] (f : Broadcast w d u)
    (hy : Inside w b y) :
    ‖error w.site b y u‖ ≺[w.scale.poly] 1 := by
  obtain ⟨i, p⟩ := f.toStudio.dot hy
  have e := SnapshotAPI.cam p.hall (f.capture.stamp_home p.saved)
    (fun n => (f.bright n i p.saved).2) 0 _ p.zoom
  exact p.unpack (Budget.Bound.trans_strict (.norm_ev_eq ((p.setup f).mono fun g => g.raw.symm)) e)

lemma Cast.delta [Bank.API] [SnapshotAPI] [Through.Kinetics] [FieldAPI] (f : Cast w d j u v)
    (p : Dot w i b y) (side : j.pin → b = j.side) (a : Bool) :
    ‖linearError w.site b y u (leaf v a) (response w j u v a)
      - w.scale.a ^ 4 • j.f a (putAt b y)‖ ≺[w.scale.poly] 1 := by
  have h := p.used side
  have e := SnapshotAPI.camD p.hall (f.capture.stamp_home p.saved) (f.both.line_stamp h a)
    (fun n => (f.bright n i p.saved).2)
    (fun n => f.accuracy n a i h) 0 _ p.zoom
  refine p.unpack (Budget.Bound.trans_strict (.norm_ev_eq ?_) e)
  filter_upwards [p.setup f.toBroadcast, p.mute f.both.line.toSlowRow a, f.regular a, p.nhds, h,
    f.both.line_developed] with _ g m sm z h d
  exact (g.delta _ m _ (variation w.site i (u.1 i) ((v a).1 i))
    (sm.contDiffAt (putAt_ne _ _)) (z.mono fun _ hx => d.zoom h a hx) _ (j.f a)).symm

lemma Cast.extra [Payload.Ports] (f : Cast w d j u v) (p : Dot w i b y) (a : Bool) :
    Ev (w.site.post j.side j.z j.band (knob (leaf v)) a (putAt b y) = 0) := by
  have r := f.both.line.slow.q
  have h := Payload.Ports.post _ _ _ _ f.line_proper (r.trans (by
    simpa only [one_pow] using w.scale.a_sub.bound.pow _))
  filter_upwards [p.reserve j.pin, h.quiet] with _ m h using h _ m.self_of_nhds a

/-! ### Applying the exterior and sealing results

The shelf takes care of the remaining region (where the snapshot
development uses literally its exterior film). We're left with
negligible error also for the *unreduced* equations; similarly the
responses meet the output interface, even for pinning.
-/

set_option backward.isDefEq.respectTransparency.types false in
lemma service [Bank.API] [SnapshotAPI] [Through.Kinetics] [FieldAPI] [Payload.Ports]
    (f : Cast w d j u v) :
    Service w d u.2 (image w.site u) j (leaf v) (response w j u v) where
  valid := f.valid
  rate := f.lines
  cam a := .of_forall fun hx => dimage_exterior _ _ _ _ hx a
  twist := f.twist
  shape h := by
    filter_upwards [f.both.line_developed] with _ t a z hz
    apply t.shape
    simpa only [sign, Ask.cue, Cue.shape, ite_eq_left h]
  smooth := f.regular
  jets := f.strip_jets
  poly := f.poly
  interior a b y side hy := by
    obtain ⟨i, p⟩ := f.toStudio.dot hy
    refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (f.delta p side a)
    filter_upwards [f.extra p a] with _ e
    rw [Pi.add_apply, Pi.add_apply, e, add_zero]
    rfl

namespace Broadcast
variable [Bank.API] [SnapshotAPI] [FieldAPI] [Forward.Radii] [Bank.SafeAPI]
variable (f : Broadcast w d u)
include f

lemma item : Item w d u.2 (image w.site u) where
  proper := f.proper
  rate := f.rates
  cam := .of_forall fun hx => image_exterior _ hx
  echo := f.toPrinting.echo
  smooth := f.toPrinting.shell.cd
  poly := (f.toPrinting.shell.mono w.scale.a_sub.bound).poly
  small := f.toPrinting.small
  weather :=
    ⟨_, Forward.Radii.ok w f.proper.online, Forward.Radii.cuff w f.proper.online, f.toPrinting.gust⟩
  interior _ _ := f.interior

lemma last [ShelfAPI] : Rim.Last w d (photo w.site u) u.2 := ShelfAPI.last f.item

lemma muffled [ShelfAPI] [Rim.SealAPI] (n : ℕ) : Rim.Muffled w n u.2 :=
  (Rim.SealAPI.close f.last).2.2.2.2 n

end Broadcast

/-! ### Forecasting

We are interested not in the literal evaluation, but in a
representative agreeing with it modulo negligible terms.
-/

open Gate

lemma negligible {G H : Hy Fabric} (g : Stamp w.scale w.site.ticks G)
    (h : Stamp w.scale w.site.ticks H) (c : ∀ n, Close w.scale n G H) :
    CdNegl w.site.K (G - H) := by
  apply (g.poly.sub h.poly).negl
  intro x
  rcases ev_or.mp (.of_forall (eq_or_ne x 0)) with r | r
  · have e : Ev (‖(G - H) x‖ = 0) := by
      filter_upwards [r, g.smooth, h.smooth] with _ r g h
      rw [Pi.sub_apply, r, g.at_zero, h.at_zero, sub_self, norm_zero]
    ugrow [e]
  · exact shadow_iff.mp (fun n _ => c n) x r

lemma Broadcast.basket [FieldAPI] [Through.Windows] (h : Broadcast w d u)
    (m : CdNegl w.site.K (Rim.actual w.site (photo w.site u) u.2)) :
    Forward.RawBasket w (photo w.site u) := by
  have c (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
      CJ w.scale.sub (w.scale.a ^ 2) (-u.2.β) x := by
    simpa only [Ask.z, run_weight, mul_one] using! (h.capture.level.slow.β false x hx).neg
  have sm : Ev (IsCd ∞ (-u.2.β)) :=
    smooth (h.capture.level.β.puncture.mono fun e => by rw [Pi.neg_apply, e false, neg_zero])
      fun x hx => (c x hx).cd hx
  refine ⟨h.profile, _, sm, cyl_gauge sm c, m.congr (.of_forall ?_)⟩
  intro
  rw [Rim.actual, Bank.Mint.calib, sub_neg_eq_add, sub_eq_add_neg, add_assoc]
  rfl

def Like (w : Theater) (G : Hy Fabric) (u : Hy Book) : Prop :=
  ∀ n, Close w.scale n G (photo w.site u)

variable [Bank.API] [SnapshotAPI] [FieldAPI] [Forward.Radii] [Bank.SafeAPI] [ShelfAPI]
variable {G : Hy Fabric}

lemma Cast.dealt [Through.Kinetics] [Payload.Ports] (f : Cast w d j u v)
    (g : Stamp w.scale w.site.ticks G) (e : Like w G u) : j.Dealt w G := by
  obtain ⟨H, h, a, b⟩ := ShelfAPI.dealt f.toBroadcast.item (service f)
  have n := negligible f.toPrinting.stamp g (fun n => (e n).symm)
  exact ⟨H, h, (a.add n).congr (.of_forall (sub_add_sub_cancel ..)), b⟩

theorem Broadcast.forecast [Rim.SealAPI] [Through.Windows] [House.WeatherAPI]
    (f : Broadcast w d u) (g : Stamp w.scale w.site.ticks G) (e : Like w G u)
    (dealt : ∀ j : Job, j.Valid w d → j.Dealt w G) : Forecast w d G := by
  obtain ⟨m, _, v, r, _⟩ := Rim.SealAPI.close f.last
  have h := f.toStudio.online
  have s := f.toPrinting
  have q := h.cert.toRawOK.report
  have film := q.gust s.gust
  have a := negligible g s.stamp e
  refine ⟨q.gust_transfer (Forward.Radii.ok w h).cover s.gust g.echo a,
    q.dew_transfer film r a, ?_, ?_, dealt⟩
  · have t : CdNegl w.site.K (Render.grav G - Render.grav (photo w.site u)) :=
      (q.fade film a).grav
    exact (t.add v).congr (.of_forall (sub_add_cancel ..))
  exact ⟨_, a.neg.congr (.of_forall (neg_sub ..)), s.loop, f.basket m⟩

end

/-! ## From laser games to saturated snapshots

The constraints on snapshots are designed for two uses:

* extracted at finite orders (`pass`, `more`);
* at all orders they give the all-orders bundles (`broadcast`,
  `casting`).

And to connect these uses, the constraints are Plateau (type
definable by countably many tests). This includes uniformity over
all active fundamental-domain slots.
-/

open Gate (Close ValidRadius)

/-- Evaluate a whole WKB history at the actual small parameter;
then develop the resulting snapshot into a metric. -/
def ink : Gate.Ink Book where
  slate := Stage.slate
  eval s x := photo s.site (x (small s.site))

/-! ### Finite-order data -/

/-- Nonlinear snapshot constraints at order m. -/
def Pass (w : Theater) (d : Hy Gain) (m : ℕ) (u : Hy Book) :=
  Rate w .run d m 0 (fun _ => u.2) ∧ Base w u ∧ Bright w d m u

/-- Additional constraints for a reply. -/
def More (w : Theater) (d : Hy Gain) (j : Job) (m : ℕ) (u : Hy Book) (v : Hy (Duo Book)) :=
  Rate w (sign j) d m u.2 (leaf v) ∧
  (∀ b : Bool, Mirror w (sign j).cue 0 (v b)) ∧
  (∀ b : Bool, BrightD w (sign j) m b u (v b))

variable {w : Theater} {T : ℝ} {n m : ℕ} {d : Hy Gain} {x : Log}
  {j : Job} {u : Hy Book} {v : Hy (Duo Book)}

lemma shorter (t : ValidRadius T) : reach ≤ T :=
  le_trans (by norm_num [reach, Way.L]) t.1

lemma lined {i : Hy UnitID} (h : (Stage.node w).Match T i x) (le : reach ≤ T) :
    Ev (Align w.site i reach ((x w.scale.a).1 i) (x w.scale.a).2) := by
  filter_upwards [Games.Seen.restrict h le, w.scale.a_pos] with _ h a
  exact h _ ⟨a.ne', (abs_of_pos a).le⟩

lemma stamp_zero {p : Pier} {z : Hy Shop.State} (h : p.Stamp T n z) : p.Stamp T 0 z :=
  { h with phase := fun b y hy => (h.phase b y hy).mono (by
      refine Budget.Bound.mul ?_ (.refl _)
      simpa only [pow_zero, one_pow] using p.ω.a_sub.bound.pow n) }

section
variable [Optic.API] [Spindle] [Loom] [Reduced.ReducedAPI]

lemma pass (s : Studio w) (l : Limited d) (le : reach ≤ T) (lo : 2 ≤ n)
    (h : Good w T n d x) (k : m ≤ n) : Pass w d m (x w.scale.a) := by
  refine ⟨Optic.API.rate (s.run l) lo (by simp [Ask.linear, Ask.cue]) h.outside k, ?_, ?_⟩
  · intro i hi
    change Ev (w.site.home i) at hi
    have g := s.hall (hi.mono fun b => b.1)
    exact ⟨Loom.stamp g (Pier.Run.mono (h.inside i hi) le).fit, lined (h.agrees i hi) le⟩
  · intro i hi
    have g := s.hall (hi.mono fun b => b.1)
    have a := Pier.Run.mono (h.inside i hi) le
    exact ⟨Loom.glint g a, (a.focus g).down k⟩

lemma more (s : Studio w) (l : Limited d) (hj : j.Valid w d) (le : reach ≤ T) (lo : 5 ≤ n)
    {y : Hist (Duo Book)}
    (h : (Stage.brief w d j).Good (Stage.node w) T n .a x y)
    (k : m ≤ n) : More w d j m (x w.scale.a) (y w.scale.a) := by
  refine ⟨Optic.API.rate (s.reply l hj) (by omega) (fun _ => lo) h.outside k, ?_, ?_⟩
  · intro b i hi
    have g := s.hall (hi.mono fun a => a.home.1)
    exact ⟨stamp_zero (Loom.stamp g (Pier.Run.mono (h.inside ⟨i, b⟩ hi) le).fit),
      lined (h.agrees ⟨i, b⟩ hi) le⟩
  · intro b i hi
    have g := s.hall (hi.mono fun a => a.home.1)
    have a := ((Pier.Run.mono (h.inside ⟨i, b⟩ hi) le).focus g).down k
    have e : (Ask.reply j).kind ≠ .nonlinear := by rw [Ask.kind]; split <;> simp
    simp only [Cove.active, ite_eq_right e] at a
    exact a

end

section
variable [Light.API] [Through.Kinetics]

lemma Pass.capture (p : Pass w d m u) (s : Studio w) (l : Limited d) :
    Capture w (w.site.lantern d) u :=
  Gallery.capture s ⟨p.1.level, (Light.API.leading s.online l).wave.toRoll, s.carrier⟩ p.2.1

variable [FieldAPI] [Forward.Radii]

lemma broadcast (s : Studio w) (l : Limited d) (p : ∀ m, Pass w d m u) :
    Broadcast w d u := by
  have c := (p 0).capture s l
  exact ⟨c.printing s, l, Light.API.leading s.online l, c,
    fun n => (p n).1, fun n => (p n).2.2⟩

lemma casting [SightAPI] (s : Studio w) (l : Limited d) (hj : j.Valid w d)
    (p : ∀ m, Pass w d m u) (q : ∀ m, More w d j m u v) : Cast w d j u v := by
  have b := broadcast s l p
  have wind := SightAPI.wind (s.reply l hj)
  have nz := wind.lower.mono fun h => norm_pos_iff.mp (zero_lt_one.trans_le h)
  exact ⟨b, hj, wind, captureD s b.capture nz (q 0).1.level (q 0).2.1,
    fun n => (q n).1, fun n => (q n).2.2⟩

end

/-! ### Plateau status -/

lemma pass_pl [Optic.API] (w : Theater) (d : Hy Gain) (m : ℕ) : Plateau (Pass w d m) :=
  .and ((Optic.API.plateau w .run d m).pull (fun u : Book => (0, fun _ => u.2)))
    (.and (Mirror.plateau ..) (Bright.plateau ..))

abbrev Pair := Book × Duo Book

lemma more_pl [Optic.API] (w : Theater) (d : Hy Gain) (j : Job) (m : ℕ) :
    Plateau (fun z : Hy Pair => More w d j m z.1 z.2) :=
  .and ((Optic.API.plateau w (sign j) d m).pull
    (fun z : Pair => (z.1.2, fun b => (z.2 b).2)))
    (.and (.countable fun b => (Mirror.plateau ..).pull (fun z : Pair => z.2 b))
      (.countable fun b => (BrightD.plateau ..).pull (fun z : Pair => (z.1, z.2 b))))

lemma close_pl (w : Theater) (G : Hy Fabric) (m : ℕ) :
    Plateau (fun u : Hy Book => Close w.scale m G (photo w.site u)) := by
  unfold Close
  apply over (fun x => x ≠ 0)
  exact Plateau.sub_bound w.scale (fun z : Book × V 4 => ‖G z.2 - photo w.site z.1 z.2‖)
    (fun _ => w.scale.a ^ (m - 20))

/-! ### Comparing finite-order evaluations -/

lemma blur [EvalAPI] [Spindle] [Loom] (s : Studio w) (le : reach ≤ T)
    (h : Delta w T n x) (k : m ≤ n) : Blur w m (x w.scale.a) := by
  have f : Solder.Change w n (film x) := h.outside
  refine ⟨(f.eval s.open_ext).weaken k, fun {i} hi => ?_⟩
  have g := s.hall (hi.mono fun a => a.1)
  exact (Loom.nick g (Pier.Shift.mono (h.inside i hi) le)).down k

/-! ### Sensitivity to the gains

We don't need an estimate for the polynomial degree, just that it
is standard. Then linear observations of the snapshot depend smoothly
on limited gain parameters with controlled Lipschitz loss, provided
they're controlled at the samples of the grid. Apply inside a slot to
pointwise measurements of phase, mean and wave with radial factors,
and outside to Eulerian fields (cf. `Optic.weave`).
-/

section

variable {e : Hy Gain}

lemma gain_close {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Gain → F} (hf : ContDiff ℝ ∞ f)
    {W : Scale} (ld : Limited d) (le : Limited e) (de : ‖d - e‖ ≺[W.poly] 1) :
    ‖f d - f e‖ ≺[W.poly] 1 := by
  obtain ⟨C, h⟩ := bound_one_iff.mp (ld.add le)
  obtain ⟨K, k⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Gain) C) (isCompact_closedBall ..)
  have p : Ev (‖f d - f e‖ ≤ K * ‖d - e‖) := by
    filter_upwards [h] with _ h
    have a := le_trans (le_add_of_nonneg_right (norm_nonneg _)) ((le_abs_self _).trans h)
    have b := le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((le_abs_self _).trans h)
    simpa only [dist_eq_norm] using k.dist_le_mul d (by simpa using a) e (by simpa using b)
  ugrow [p, de]

lemma mix_nick {p : Pier} {z : Hy (Gain → Shop.State)} (g : Grid Gain)
    (r : Ev (g.Reps z)) (h : ∀ i, p.Stamp T 2 (z (g.node i)))
    (ld : Limited d) (le : Limited e) (de : ‖d - e‖ ≺[p.ω.poly] 1) (m : ℕ) :
    p.Nick T m (z d - z e) := by
  let f : Hy (g.Idx → Shop.State) := fun i => (g.wt i d - g.wt i e) • z (g.node i)
  have eq : Ev (z d - z e = ∑ i, f i) := by
    filter_upwards [r] with _ r
    rw [← r d, ← r e]
    simp only [Grid.mix, f, sub_smul, Finset.sum_sub_distrib]
  refine ((Pier.Nick.plateau p.ω p.L T m (fun _ => p.c) (fun _ => p.spread)
    (fun z : Shop.State => z)).ev_congr eq).mpr ?_
  refine Pier.Nick.sum fun i _ => (h i).nick.by_rate ?_
  have a := gain_close (g.wt_smooth i) ld le de
  simp only [pow_zero, mul_one]
  exact Gate.slow (by ugrow [a]) m

def slotRead (a : ℝ) (i : UnitID) : (ℝ → Book) →ₗ[ℝ] Shop.State where
  toFun x := (x a).1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def topRead : (ℝ → Book) →ₗ[ℝ] (ℝ → Film) where
  toFun := film
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mix_blur [Spindle] [Loom] [EvalAPI]
    (s : Studio w) (lt : reach ≤ T) (g : Grid Gain) {z : HistFam Gain Book}
    (r : Ev (g.Reps z)) (h : ∀ a, Good w T n (Games.frame (g.node a)) (z (g.node a)))
    (ld : Limited d) (le : Limited e) (de : ‖d - e‖ ≺[w.scale.poly] 1) (m : ℕ) :
    Blur w m (z d w.scale.a - z e w.scale.a) := by
  refine ⟨Optic.weave (r.mono fun r => r.map topRead) ?_ ld le de m s.open_ext, ?_⟩
  · exact fun a => Optic.Form.u_shift (Ready.form (h a).outside)
  · intro i hi
    refine mix_nick (p := quay w i) g (r.mono fun r => r.map (slotRead w.scale.a i)) ?_ ld le de m
    intro a
    exact Loom.stamp (s.hall (hi.mono fun t => t.1))
      (Pier.Run.mono ((h a).inside i hi) lt).fit

end

section
variable [Optic.API] [Spindle] [Loom] [Reduced.ReducedAPI] [Light.API] [Through.Kinetics]

lemma caught (s : Studio w) (t : ValidRadius T) (lo : 20 ≤ n) (l : Limited d)
    (h : Good w T n d x) : Capture w (w.site.lantern d) (x w.scale.a) :=
  (pass s l (shorter t) (by omega) h le_rfl).capture s l

lemma scored [EvalAPI] [Bank.API] [Forward.Radii] [FieldAPI] (s : Studio w) :
    ink.Scored w where
  raw := s.raw
  zero _ := .of_ev s.basement
  stamp t n l h := ((caught s t n l h).printing s).stamp
  shift t lo l h h' e := (close s (caught s t (by omega) l h') (caught s t lo l h)
    (blur s (shorter t) e (Nat.sub_le ..))).symm
  family {T n z} g t lo r h d e ld le de := by
    refine close s (caught s t lo ld (h d ld)) (caught s t lo le (h e le)) ?_
    change Blur w (n - 20) (z d w.scale.a - z e w.scale.a)
    have gap := gain_close Games.frame.symm.contDiff ld le de
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      mix_blur s (shorter t) g r (fun _ => h _ (Games.limited_const _))
        (Games.limited_frame_symm ld) (Games.limited_frame_symm le) gap (n - 20)

end

/-! ### From whole tracks to saturation -/

abbrev snap (w : Theater) (q : ℕ → Log) (n : ℕ) : Hy Book :=
  q n w.scale.a

variable {q : ℕ → Log} {G : Hy Fabric}

/-- From any finite order onwards the exterior stories are controlled relative
to their value at that order. -/
lemma spaced (h : Track w T d q) (lo : 2 ≤ m) (hi : m ≤ n) :
    Solder.Change w m (film (q n) - film (q m)) := by
  induction n, hi using Nat.le_induction with
  | base =>
    refine Optic.Shift.zero.congr (.of_forall ?_)
    intro; funext t b; exact (sub_self _).symm
  | succ n hi ih =>
    have a : Solder.Change w n (film (q (n + 1)) - film (q n)) :=
      (h.shift n (by omega)).outside
    refine ((a.weaken hi).add ih).congr (.of_forall ?_)
    intro
    funext t b
    exact sub_add_sub_cancel _ _ _

lemma echo_near [Rim.RestoreAPI] (s : Studio w) (h : Track w T d q) (lo : 2 ≤ m) (hi : m ≤ n) :
    Rim.EchoNear w m (snap w q n).2 (snap w q m).2 :=
  Rim.RestoreAPI.near s.online lo (Ready.form (h.good n (lo.trans hi)).outside)
    (Ready.form (h.good m lo).outside) (spaced h lo hi)

variable [Optic.API] [Spindle] [Loom] [Reduced.ReducedAPI] [Light.API]
  [Through.Kinetics] [FieldAPI] [Forward.Radii]

lemma limit (s : Studio w) (l : Limited d) (t : ValidRadius T) (h : Track w T d q)
    {P : ℕ → Hy Book → Prop} (pl : ∀ m, Plateau (P m))
    (holds : ∀ n m, m + 20 ≤ n → P m (snap w q n)) :
    ∃ u : Hy Book, Broadcast w d u ∧ ∀ m, P m u := by
  obtain ⟨u, p⟩ := Plateau.diag (fun m => (pass_pl w d m).and (pl m))
    (fun n => ⟨snap w q (n + 20), fun m lo =>
      ⟨pass s l (shorter t) (by omega) (h.good (n + 20) (by omega)) (by omega),
        holds _ m (by omega)⟩⟩)
  exact ⟨u, broadcast s l (fun m => (p m).1), fun m => (p m).2⟩

/-- Pass to all orders for nonlinear snapshots, insisting also on
the metric closeness property at all scales. -/
lemma shadow (s : Studio w) (l : Limited d) (t : ValidRadius T) (h : ink.Score w T d q G) :
    ∃ u : Hy Book, Broadcast w d u ∧ Like w G u :=
  limit s l t h.track (close_pl w G)
    (fun n _ lo => (h.close n (by omega)).lower (by omega))

/-- Repeat, this time with the linear data as well. -/
lemma shadow_cast [SightAPI] [Stage.API] (s : Studio w) (l : Limited d) (t : ValidRadius T)
    (h : ink.Score w T d q G) (hj : j.Valid w d) :
    ∃ (u : Hy Book) (v : Hy (Duo Book)), Cast w d j u v ∧ Like w G u := by
  have tt : Games.Tighten Way.L T reach :=
    ⟨t.range, reach_range, lt_of_lt_of_le (by norm_num [reach, Way.L]) t.1⟩
  let P (m : ℕ) (z : Hy Pair) := More w d j m z.1 z.2 ∧ Pass w d m z.1 ∧
    Close w.scale m G (photo w.site z.1)
  have pl (m) : Plateau (P m) :=
    .and (more_pl ..) (((pass_pl w d m).and (close_pl w G m)).pull Prod.fst)
  have fin (n) : ∃ z : Hy Pair, ∀ m ≤ n, P m z := by
    have a := h.track.good (n + 20 + 1) (by omega)
    obtain ⟨y, b⟩ := Stage.API.responds s.online l hj (by omega) tt a
    exact ⟨(snap w q (n + 20 + 1), y w.scale.a), fun m lo =>
      ⟨more s l hj le_rfl (by omega) b (by omega), pass s l (shorter t) (by omega) a (by omega),
        (h.close _ (by omega)).lower (by omega)⟩⟩
  obtain ⟨z, p⟩ := Plateau.diag pl fin
  exact ⟨_, _, casting s l hj (fun m => (p m).2.1) (fun m => (p m).1), fun m => (p m).2.2⟩

variable [Bank.API] [Bank.SafeAPI] [SnapshotAPI] [ShelfAPI] [Rim.SealAPI]

/-- Finite-order muffling by comparison with all-orders muffling.

Here `limit` will pass to all orders with the extra constraint
of `EchoNear` relative to each row. -/
lemma muffled [Rim.RestoreAPI] (s : Studio w) (l : Limited d) (t : ValidRadius T)
    (h : Track w T d q) (m : ℕ) (lo : 2 ≤ m) :
    Rim.Muffled w m (snap w q m).2 := by
  let P (i : ℕ) (u : Hy Book) :=
    Rim.EchoNear w (max 2 i) u.2 (snap w q (max 2 i)).2
  have pl (i : ℕ) : Plateau (P i) := (Rim.RestoreAPI.plateau ..).pull Prod.snd
  obtain ⟨u, b, p⟩ := limit s l t h pl fun n i le =>
    echo_near s h (le_max_left 2 i) (by omega)
  have a := Rim.EchoNear.transfer (p m) (b.muffled (max 2 m))
  rwa [max_eq_right lo] at a

lemma realizes [SightAPI] [Stage.API] [Through.Windows] [House.WeatherAPI] [Payload.Ports]
    (s : Studio w) (l : Limited d) (t : ValidRadius T) (h : ink.Score w T d q G) :
    Forecast w d G := by
  obtain ⟨_, b, p⟩ := shadow s l t h
  refine b.forecast h.stamp p fun j hj => ?_
  obtain ⟨_, _, c, r⟩ := shadow_cast s l t h hj
  exact c.dealt h.stamp r

/-! ### Rebase and assembly -/

variable [Rim.RestoreAPI] [Stage.Setup] [Bank.SpotAPI] [Solder.API] [LayerAPI] [Splice] [EvalAPI]

/-- Lift a track from a vertex into the inheriting theater,
remaining close to the old score value. -/
lemma rebase {a : Theater} {b : Bool} {U : ℝ}
    (s : Studio w) (o : Studio a) (e : w.Inherits a b)
    (t : ValidRadius T) (r : ValidRadius U) (lt : U < T)
    (h : ink.Score a T (Gain.tip b) q G) :
    ∃ y : ℕ → Log, Track w U (Gain.tip b) y ∧
      ∀ n : ℕ, 20 ≤ n → Close w.scale n G (ink.read w (y n)) := by
  have l := Games.limited_const (Gain.tip b)
  have z : Restrained a b T q :=
    ⟨h.track, fun n lo => muffled o l t h.track n (by omega)⟩
  obtain ⟨g, y, y', sync⟩ := carry s o e ⟨t.range, r.range, lt⟩ z
  refine ⟨_, y', fun n lo => ?_⟩
  have hn : 2 ≤ n := by omega
  have c : Compare w a b n (y n) (q n) :=
    ⟨g, (sync n hn).mono (shorter r), Good.mono (h.track.good n hn) (shorter t),
      caught s r lo l (y'.good n hn), caught o t lo l (h.track.good n hn)⟩
  exact ((h.close n lo).inherit e).trans (c.close n).symm

variable [Stage.API] [Through.Windows] [House.WeatherAPI] [Payload.Ports]
  [Bank.ZoomAPI] [SightAPI] [FocusAPI]

/-- The laser games yield the WKB families and selection. -/
theorem publish [Gate.Assembler] : Gate.API := by
  obtain ⟨make, h⟩ := Stage.API.writes
  refine ⟨Gate.Assembler.publish ink make Forecast ⟨fun w p => (h w p).2,
    fun _ p => scored (studio p), fun _ p _ _ _ _ t l => realizes (studio p) l t, ?_⟩⟩
  intro w a b p q e G g _
  exact rebase (studio p) (studio q) e .top .mid (by norm_num [Way.L]) g

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rest.Gallery.publish

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery
