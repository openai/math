module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FilmTap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice

/-!
# Relay symmetry

Matching relay shots, wings and staves. Cf. ADS rgeo, rattach.

This is where symmetry criteria for the WKB problem are obtained
from visible-tip agreements with geometric launch tests. Same proof
for matching on zones (changing crops or simulations) and global shifts
(comparing snapshots). The former can apply where nothing is known
about agreement away from our zone; the latter can lack full integrality.

* `Vignette`: wing covariance given the paired tests.
* `Reel`: stave covariance, including tile frequency.
* `Still`: vignettes from the two different criteria. Both go via
  `Cut.lock` (visibility, open launch agreement and local metric).
* `Stock`: comparison results for whole takes.
* Assembly: `Film`, `MatchedTheory`, `TapTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Film
open Ultra ZoomCalc DSL Stave Lens Rotate
open scoped Matrix

variable [Zoom]

/-!
## Matching a pair of relay wings

Suppose we're given matching of shown tips on a common zone, including
the locality criterion of the lens. The zone should have some width
and accommodate motion to the switches; see `Half.Escorts`. We show
the `WingMatch` criterion for WKB symmetry. Cf. ADS rgeo strip geometry;
also rattach on matching with synthetic constructions.

* `Lock`: at paired points. Covariance, including tile frequency.
* `Vignette`: all shown tips in both directions. Gives `LightMatch`
  and (when comparing everywhere) `SlopePair`. With integral jumps,
  `WingMatch`, i.e. matching along the aperture with its haloes,
  including increments.
-/

section
open scoped KArith RealArith

structure Cut (r : Gear) (f : Half K) : Prop where
  groom : f.Groom r
  solo : f.shot.Solo (cleared r) r

structure Lock (r : Gear) (i : Iso) (f g : Half K) (a b : Coord K) : Prop where
  first : Cut r f
  second : Cut r g
  loc : Shot.Local i.m i.a f.shot g.shot a b

/-- Integer jumps at launch. -/
structure Turns (ratio : K) (f g : Half K) (a b : Coord K) : Prop where
  theta : IntK (g.shot.theta b.1 - f.shot.theta a.1)
  knit (j) : IntK (g.knit b.1 j - f.knit a.1 j)
  mask : IntK ((ratio * g.fringe.base b.1 + g.fine b.1) -
    (ratio * f.fringe.base a.1 + f.fine a.1))

/-- Also matching apertures, and possibly guaranteeing integer jumps. -/
structure Tie (r : Gear) (i : Iso) (f g : Half K) (I : Prop) (a b : Coord K) : Prop
    extends Lock r i f g a b where
  light : g.light b = f.light a
  flag : g.flag b = f.flag a
  shine : g.shine b.1 = f.shine a.1
  canvas : g.canvas b = f.canvas a
  hinge : g.hinge b = f.hinge a
  knit : ∀ᶠ d in nhdsZ 0,
    g.knit (b.1+d) - g.knit b.1 = f.knit (a.1+d) - f.knit a.1
  fine : ∀ᶠ d in nhdsZ 0,
    g.fine (b.1+d) - g.fine b.1 = f.fine (a.1+d) - f.fine a.1
  turns : I → Turns r.ratio f g a b

structure Zone (r : Gear) (f : Half K) (U : Set K4) : Prop extends Cut r f where
  wide : ∀ x ∈ U, disc (r.pitch/2) x ⊆ U
  escorts : f.Escorts U

structure Step (Δ : Launch K) (a b : Coord K) : Prop where
  launch : b.1 = a.1 + Δ
  snd : a.2 = b.2

structure Vignette (r : Gear) (i : Iso) (f g : Half K) (U : Set K4) (Δ : Launch K)
    (I : Prop) : Prop where
  first : Zone r f U
  second : Zone r g (i.symm.pos ⁻¹' U)
  left {a b} : Step Δ a b → f.Shows a → f.win.pos a ∈ U → Tie r i f g I a b
  right {a b} : Step Δ a b → g.Shows b → i.symm.pos (g.win.pos b) ∈ U → Tie r i f g I a b

variable {r : Gear} {i : Iso} {f g : Half K} {a b : Coord K}
variable {U : Set K4} {Δ : Launch K} {I : Prop}

attribute [local irreducible] High Low Hol

theorem Step.fwd (a : Coord K) (Δ : Launch K) : ∃ b, Step Δ a b :=
  ⟨(_, a.2), rfl, rfl⟩

theorem Step.back (b : Coord K) (Δ : Launch K) : ∃ a, Step Δ a b :=
  ⟨(b.1-Δ, b.2), (sub_add_cancel _ _).symm, rfl⟩

theorem Step.add (h : Step Δ a b) (d) : Step Δ (a+d) (b+d) :=
  ⟨by rw [Prod.fst_add, Prod.fst_add, h.launch, add_right_comm],
    by rw [Prod.snd_add, Prod.snd_add, h.snd]⟩

/-! ### Widths -/

namespace Cut

theorem b0 (h : Cut r f) : 0 ≤ r.b := h.solo.b0

theorem small (h : Cut r f) : cleared r ≤ r.b := by unfold cleared; rarith [h.b0]

theorem room (h : Cut r f) : 10*r.b < r.pitch := by
  rarith [h.b0, h.solo.valid.lt_pitch]

theorem cheap (h : Cut r f) : r.b ≤ r.pitch := by rarith [h.room, h.b0]

theorem visible (h : Cut r f) (ha : f.Shows a) : f.Visible a := by
  rcases ha with hl | hf
  · exact .inl ⟨true, (h.groom.haze_light true hl).symm ▸ zero_lt_one⟩
  exact .inr hf

theorem ink (h : Cut r f) (ha : f.Visible a) : 9/10 ≤ f.ink a := by
  rw [h.groom.check (.inl ha)]
  norm_num

theorem spot (h : Cut r f) (ha : 9/10 ≤ f.ink a) : Shot.Spot (cleared r) r f.shot a :=
  h.solo.spot (Shot.filled_nine ha)

theorem lit (h : Cut r f) (ha : Flash f.wing a) : f.light a = 1 :=
  h.groom.aperture.light (lt_of_lt_of_le (by norm_num) ha.canvas)

theorem shows (h : Cut r f) (ha : Flash f.wing a) : f.Shows a :=
  .inl ((h.lit ha).symm ▸ zero_lt_one)

theorem legal [Lens.Theory] (h : Cut r f) : f.wing.Legal r f.guide.g :=
  (valid _ _).legal h.solo

theorem mu_zero [Lens.Theory] (h : Cut r f) : lens.mu f.shot 0 = 0 := by
  rw [Lens.Mechanism.mu, ((valid _ _).fold h.solo).port
    (by rw [abs_zero]; exact h.groom.fit.port_pos.le), mul_zero]

theorem base [Lens.Theory] (h : Cut r f) (l) :
    f.wing.u 0 l = f.fringe.base l := by
  change f.fringe.u (lens.mu f.shot 0) _ = _
  rw [h.mu_zero]
  simp [Geod.Fringe.u, Geod.Fringe.nu, Geod.Fringe.m]

theorem trail (h : Cut r f) (ha : Flash f.wing a) {s} (hs : Trail f.wing a s) :
    Flash f.wing (a.1, s) := by
  refine ⟨ha.shine, ?_⟩
  have sh : 0 < f.shine a.1 := lt_of_lt_of_le (by norm_num) ha.shine
  obtain ⟨t, u, ct, cu, ht, hu⟩ := h.groom.aperture.switch sh
  rcases hs with ⟨ha', hs⟩|⟨ha', hs⟩
  · have su : s ≤ u :=
      le_of_not_ge fun e => (hs.trans_eq hu.symm).not_ge (h.groom.aperture.mono sh e)
    refine le_trans ?_ (h.groom.aperture.between _ ha' su)
    rw [cu]
    exact le_min ha.canvas (by norm_num)
  · have ts : t ≤ s :=
      le_of_not_ge fun e => (ht.trans_lt hs).not_ge (h.groom.aperture.mono sh e)
    refine le_trans ?_ (h.groom.aperture.between _ ts ha')
    rw [ct]
    exact le_min (by norm_num) ha.canvas

end Cut

variable [ArcTheory]

namespace Zone

open Lens

theorem pos_iff (h : Zone r f U) (ha : f.Shows a) (hb : Lens.Near (3*r.pitch/4) a b) :
    f.win.pos a ∈ U ↔ f.win.pos b ∈ U := by
  have sm := h.small
  have rm := h.room
  have c := (h.spot (h.ink (h.visible ha))).pos_inc
  have hol : Hol (fun y => f.win.pos y - f.win.pos a) (disc (cleared r) a) :=
    c.hol.sub (.const _)
  have e := hol.high_sub_disc c.bound (hb.weaken (by rarith [sm, rm, h.b0])) mem_disc_self hb.hi
  rw [sub_self, sub_zero] at e
  have d : High (r.pitch/2) (f.win.pos b - f.win.pos a) := e.mono (by rarith [sm, rm, h.b0])
  exact ⟨fun ha => h.wide _ ha d, fun hb => h.wide _ hb (show High _ _ from
    neg_sub (f.win.pos b) _ ▸ d.neg)⟩

theorem hit_iff [Lens.Theory] (h : Zone r f U) (ha : Flash f.wing a) (z) :
    f.win.pos a ∈ U ↔ f.wing.hit z a ∈ U :=
  h.pos_iff (h.shows ha) (Near.add
    ((h.legal.diagram.skew z a).high (by rarith [h.room, h.b0])))

theorem shift (h : Zone r f U) (ha : Flash f.wing a)
    (hua : f.win.pos a ∈ U) {d} (hd : High r.pitch d) :
    f.Shows (a+d) ∧ f.win.pos (a+d) ∈ U := by
  constructor
  · apply Or.inl
    apply Shot.bright_pos
    have br : Bright (f.light a) :=
      Shot.bright_of_tenth (by rw [h.lit ha]; norm_num)
    apply Shot.bright_shift br
    exact ((h.solo.chart.light.hol (0, a)).high_sub_disc
      (fun _ _ => Shot.price01 (h.groom.light _))
      (Near.self.pair ((Near.add hd).weaken h.cheap)) mem_disc_self
      (Near.self.pair (Near.add hd)).hi).mono (by rarith [h.cheap])
  · exact (h.pos_iff (h.shows ha) ((Near.add hd).weaken (by rarith [h.room, h.b0]))).mp hua

end Zone

/-! ### Locked shots -/

namespace Lock

omit [ArcTheory] in
theorem alike [Lens.Theory] (h : Lock r i f g a b) :
    Alike i.m i.a f.wing g.wing a b :=
  (valid _ _).alike h.first.solo h.second.solo h.loc

omit [ArcTheory] in
theorem bridge (h : Lock r i f g a b) :
    Shot.Bridge (cleared r) r (cleared r) r i.m i.a f.shot g.shot a b :=
  (h.loc.tunnel h.first.solo h.second.solo).bridge

theorem tube (h : Lock r i f g a b) :
    Shot.Tube (cleared r) i.m i.a f.shot g.shot 0 0 a b := by
  simpa only [max_self] using h.bridge.tube

theorem pos (h : Lock r i f g a b) :
    g.win.pos b = i.pos (f.win.pos a) := h.bridge.pos

theorem vel (h : Lock r i f g a b) (d) :
    difZ g.win.pos b d = i.m *ᵥ difZ f.win.pos a d := by
  have hol : HolAt f.win.pos a := ⟨_, h.bridge.left.pos_inc.hol⟩
  apply HasDifZ.difZ
  have e := ((hol.hasDifZ d).linear i.m.mulVecLin).add (HasDifZ.const i.a)
  rw [add_zero] at e
  exact e.congr_line ((small_ray _ d).mono fun _ ht => (h.bridge.pos_at ht).symm)

theorem core (h : Lock r i f g a b) :
    g.shot.core b = i.m * f.shot.core a := by
  ext j k
  rw [Matrix.mul_apply]
  exact congrFun (h.vel (Wing.unit k)) j

theorem theta (h : Lock r i f g a b) {d} (hd : High r.pitch d) :
    g.wing.theta (b.1+d) - g.wing.theta b.1 = f.wing.theta (a.1+d) - f.wing.theta a.1 := by
  change g.shot.tile _ / _ - _ / _ = f.shot.tile _ / _ - _ / _
  rw [← sub_div, ← sub_div, h.loc.tau, h.tube.tile (hd.mono (h.first.small.trans h.first.cheap))]

end Lock

omit [ArcTheory] in
theorem Cut.high_mu [Lens.Theory] (h : Cut r f) (z) : High (cleared r) (lens.mu f.shot z) := by
  have hf : Price 0 (lens.fold f.shot.port z) := Price.one.of_abs_le (by
    rw [abs_one]
    exact (((valid _ _).fold h.solo).small z).trans (by
      have : f.shot.port ≤ 1/10^6 := h.groom.fit.port_small
      karith [this]))
  have ht : Price r.pitch f.shot.tau := h.groom.fit.tau.1
  exact (ht.mul hf).high (by rarith [h.room, h.b0, h.small])

theorem Lock.u [Lens.Theory] (h : Lock r i f g a b) {d} (hd : High r.pitch d) (z) :
    g.wing.u z (b.1+d) - g.wing.u 0 b.1 =
      f.wing.u z (a.1+d) - f.wing.u 0 a.1 := by
  change g.shot.u (lens.mu g.shot z) _ - g.shot.u (lens.mu g.shot 0) _ =
    f.shot.u (lens.mu f.shot z) _ - f.shot.u (lens.mu f.shot 0) _
  rw [h.second.mu_zero, h.first.mu_zero, show lens.mu g.shot z = lens.mu f.shot z by
    unfold Lens.Mechanism.mu; rw [h.loc.tau, h.loc.port]]
  simpa only [zero_add] using h.tube.u (h.first.high_mu z)
    (hd.mono (h.first.small.trans h.first.cheap))

namespace Tie

theorem lightPair (h : Tie r i f g I a b) :
    LightPair i f.wing.chart g.wing.chart a b :=
  ⟨h.light, h.pos, h.vel _⟩

theorem zone (h : Tie r i f g I a b) :
    i.symm.pos (g.win.pos b) ∈ U ↔ f.win.pos a ∈ U := by
  rw [h.pos, i.pos_symm_pos]

omit [ArcTheory] in
theorem flash (h : Tie r i f g I a b) : Flash f.wing a ↔ Flash g.wing b := by
  have sh : g.wing.shine b.1 = f.wing.shine a.1 := h.shine
  have ca : g.wing.canvas b = f.wing.canvas a := h.canvas
  exact ⟨fun hf => ⟨sh.symm ▸ hf.shine, ca.symm ▸ hf.canvas⟩,
    fun hg => ⟨sh ▸ hg.shine, ca ▸ hg.canvas⟩⟩

private theorem shift {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {c : Shot K → Launch K → A} (h : Tie r i f g I a b)
    (cu : ∀ ⦃x : Half K⦄, Cut r x →
      UniformZ r.b (fun y : (Empty → K) × Launch K => c x.shot y.2))
    (eq : ∀ᶠ d in nhdsZ 0, c g.shot (b.1+d) - c g.shot b.1 =
      c f.shot (a.1+d) - c f.shot a.1)
    {d} (hd : High r.pitch d) :
    c g.shot (b.1+d) - c g.shot b.1 = c f.shot (a.1+d) - c f.shot a.1 := by
  have hol {x : Half K} (hx : Cut r x) (l) :
      Hol (fun d => c x.shot (l+d) - c x.shot l) (disc r.b 0) :=
    (((cu hx).hol (0, l)).comp ((Hol.const 0).pair ((Hol.const l).add Hol.id))
      (fun _ hn => Lens.Near.self.pair (.add (Lens.Near.high hn)))).sub (.const _)
  exact (hol h.second b.1).eqOn_disc_of_eventuallyEq (hol h.first a.1) eq
    (Lens.Near.zero (hd.mono h.first.cheap))

theorem patch [Lens.Theory] (h : Tie r i f g I a b) (hi : I) :
    Patch r.ratio i f.wing g.wing a b where
  ruling := h.loc.snd.symm
  pos := h.pos
  hit z := h.alike.hit z
  shine := h.shine
  canvas := h.canvas
  hinge := h.hinge
  slope := h.alike.slope.symm
  q := h.loc.q.symm
  p := h.loc.p.symm
  w z := (h.alike.w z).symm
  pol z := (h.alike.pol z).symm
  theta := (h.turns hi).theta
  knit := (h.turns hi).knit
  mask z := by
    have e := h.alike.u z
    rw [h.first.base, h.second.base, sub_eq_sub_iff_sub_eq_sub] at e
    unfold Wing.mask
    rw [add_sub_add_comm, ← mul_sub, ← neg_sub (f.wing.u z _), e, neg_sub, mul_sub,
      sub_add_sub_comm]
    exact (h.turns hi).mask

theorem pair [Lens.Theory] (h : Tie r i f g I a b) (hi : I)
    (halo : ∀ ⦃d⦄, High r.pitch d → Tie r i f g I (a+d) (b+d)) :
    Paired r.pitch r.ratio i f.wing g.wing a b where
  halo hd := (halo hd).patch hi
  theta_shift hd := h.theta hd
  knit_shift hd := h.shift (c := Shot.knit) (fun _ hx => hx.solo.knit) h.knit hd
  fine_shift hd := h.shift (c := Shot.fine) (fun _ hx => hx.solo.fine) h.fine hd
  u_shift hd := h.u hd

end Tie

namespace Vignette

theorem light (h : Vignette r i f g U Δ I) :
    LightMatch i U f.wing.chart g.wing.chart where
  left {a} ha hl :=
    let ⟨_, hs⟩ := Step.fwd a Δ
    ⟨_, (h.left hs (.inl (Shot.bright_pos hl)) ha).lightPair⟩
  right {b} hb hl :=
    let ⟨_, hs⟩ := Step.back b Δ
    ⟨_, (h.right hs (.inl (Shot.bright_pos hl)) hb).lightPair⟩

variable [Lens.Theory]

/-- Full slope pairing can compare either slope flash; it doesn't rely on
the zone restricting to a ruling interval around a bridge. -/
theorem slope (h : Vignette r i f g Set.univ Δ I) (l) :
    SlopePair i f.wing g.wing l (l+Δ) := by
  intro y a b hl
  have ea : f.wing.warp.slope a = y := h.first.legal.warp.slope_aff _ _
  have eb : g.wing.warp.slope b = y := h.second.legal.warp.slope_aff _ _
  have ht : Tie r i f g I a b := by
    rcases hl with ha | hb
    · have t := h.left (show Step Δ a (b.1, a.2) from ⟨rfl, rfl⟩)
        (.inl (Shot.bright_pos ha)) (Set.mem_univ _)
      have e : a.2 = b.2 := (h.second.legal.warp.strictMono_slope b.1).injective
        ((t.alike.slope.symm.trans ea).trans eb.symm)
      rwa [e] at t
    · have t := h.right (show Step Δ (a.1, b.2) b from ⟨rfl, rfl⟩)
        (.inl (Shot.bright_pos hb)) (Set.mem_univ _)
      have e : b.2 = a.2 := (h.first.legal.warp.strictMono_slope a.1).injective
        ((t.alike.slope.trans eb).trans ea.symm)
      rwa [e] at t
  have leg := ht.alike.leg
  rw [Warp.bend, ea, Warp.bend, eb] at leg
  exact ⟨ht.light, ht.pos, leg.symm⟩

theorem at_flash (h : Vignette r i f g U Δ I) (hi : I) (hs : Step Δ a b)
    (ha : Flash f.wing a) (hua : f.win.pos a ∈ U) :
    Paired r.pitch r.ratio i f.wing g.wing a b := by
  refine (h.left hs (h.first.shows ha) hua).pair hi ?_
  intro d hd
  obtain ⟨hl, hu⟩ := h.first.shift ha hua hd
  exact h.left (hs.add d) hl hu

omit [Lens.Theory] in
private theorem trail (h : Vignette r i f g U Δ I) (hs : Step Δ a b)
    (ha : Flash f.wing a) (hua : f.win.pos a ∈ U) {s}
    (ht : Trail f.wing a s ∨ Trail g.wing b s) :
    Flash f.wing (a.1, s) ∧ f.win.pos (a.1, s) ∈ U := by
  rcases ht with ht|ht
  · exact ⟨h.first.trail ha ht, h.first.escorts ha.shine ha.canvas ht hua⟩
  · have t := h.left hs (h.first.shows ha) hua
    have hb := t.flash.mp ha
    have hub := h.second.escorts hb.shine hb.canvas ht (t.zone.mpr hua)
    have hb' := h.second.trail hb ht
    have t' := h.right (show Step Δ (a.1, s) (b.1, s) from ⟨hs.launch, rfl⟩)
      (h.second.shows hb') hub
    exact ⟨t'.flash.mpr hb', t'.zone.mp hub⟩

variable {full : Bool}

theorem bridge (h : Vignette r i f g U Δ I) (hi : I) (huniv : full = true → U = Set.univ)
    (hs : Step Δ a b) (ha : Flash f.wing a) (hua : f.win.pos a ∈ U) (z) :
    BridgePair r.pitch r.ratio U i full f.wing g.wing z a b where
  here := h.at_flash hi hs ha hua
  trail ht := by
    obtain ⟨hc, huc⟩ := h.trail hs ha hua ht
    exact ⟨(h.first.hit_iff hc z).mp huc, h.at_flash hi ⟨hs.launch, rfl⟩ hc huc⟩
  slope hf d _ := by
    rw [huniv hf] at h
    rw [hs.launch, add_right_comm]
    exact h.slope _

theorem wing (h : Vignette r i f g U Δ I) (hi : I) (zs)
    (huniv : full = true → U = Set.univ) :
    WingMatch r.pitch r.ratio zs U i full f.wing g.wing where
  left {a z} _ ha hu :=
    let ⟨_, hs⟩ := Step.fwd a Δ
    ⟨_, h.bridge hi huniv hs ha ((h.first.hit_iff ha z).mpr hu) z⟩
  right {b z} _ hb hu := by
    obtain ⟨a, hs⟩ := Step.back b Δ
    have hub := (h.second.hit_iff hb z).mpr hu
    have t := h.right hs (h.second.shows hb) hub
    exact ⟨_, h.bridge hi huniv hs (t.flash.mpr hb) (t.zone.mp hub) z⟩

end Vignette
end

/-! ## Reel: combine the wings and read the flags -/

section

structure Reel (r : Gear) (i : Iso) (f g : Bool → Half K) (U : Set K4)
    (flip : Bool) (Δ : Bool → Launch K) (I : Prop) (σ ψ : K4 → K) : Prop where
  first : Half.Cast (cleared r) r f
  second : Half.Cast (cleared r) r g
  vignette (e) : Vignette r i (f e) (g (xor e flip)) U (Δ e) I
  band {e a} : (f e).Shows a → (f e).win.pos a ∈ U →
    ψ (i.pos ((f e).win.pos a)) = σ ((f e).win.pos a)

namespace Reel
open Hammock

variable {r : Gear} {i : Iso} {f g : Bool → Half K} {U : Set K4}
variable {flip full : Bool} {Δ : Bool → Launch K} {I : Prop} {σ ψ : K4 → K}
variable (h : Reel r i f g U flip Δ I σ ψ)
variable {x : K4}

private theorem flag_lift (h : Half.Cast (cleared r) r f)
    (hp : 0 < (Half.stave r.tiled f).sail.flag x) :
    ∃ e a, (f e).win.pos a = x ∧ 0 < (f e).flag a := by
  obtain ⟨e, a, he, _, hle⟩ := h.lift hp
  exact ⟨e, a, he, pos_of_mul_pos_right (hp.trans_le hle) (by norm_num)⟩

include h

theorem band_read (hx : x ∈ U)
    (hb : Bright ((Half.stave r.tiled f).sail.flag x) ∨
      ∃ e, Bright (((Half.stave r.tiled f).wing e).chart.pad x)) :
    ψ (i.pos x) = σ x := by
  rcases hb with hb | ⟨e, hb⟩
  · obtain ⟨e, a, rfl, ha⟩ := flag_lift h.first (Shot.bright_pos hb)
    exact h.band (.inr ha) hx
  · have hp := Shot.bright_pos hb
    obtain ⟨a, rfl, _, he⟩ := ((h.first.window e).push (h.first.light e)).witness hp
    exact h.band (.inl (hp.trans_eq he)) hx

private def tint (f : Half K) := hammock.push f.win f.flag

variable [ArcTheory]

private theorem tone (e) (hx : x ∈ U) :
    tint (g (xor e flip)) (i.pos x) = tint (f e) x := by
  unfold tint
  have hf := (h.first.window e).push (h.first.flag e)
  have hg := (h.second.window (xor e flip)).push (h.second.flag _)
  rcases (hf.bound x).1.eq_or_lt with hf0|hfx
  · rcases (hg.bound (i.pos x)).1.eq_or_lt with hg0|hgx
    · exact hg0.symm.trans hf0
    obtain ⟨b, hb, _, heb⟩ := hg.witness hgx
    obtain ⟨a, s⟩ := Step.back b (Δ e)
    have hp := hgx.trans_eq heb
    have t := (h.vignette e).right s (.inr hp) (by rwa [hb, i.pos_symm_pos])
    have ha := congrArg i.symm.pos hb
    rw [t.pos, i.pos_symm_pos, i.pos_symm_pos] at ha
    subst x
    rw [hf.lit (hp.trans_eq t.flag), heb, t.flag]
  · obtain ⟨a, rfl, _, hea⟩ := hf.witness hfx
    obtain ⟨b, s⟩ := Step.fwd a (Δ e)
    have hp := hfx.trans_eq hea
    have t := (h.vignette e).left s (.inr hp) hx
    rw [← t.pos, hg.lit (hp.trans_eq t.flag.symm), hea, t.flag]

theorem flag (hx : x ∈ U) :
    (Half.stave r.tiled g).sail.flag (i.pos x) = (Half.stave r.tiled f).sail.flag x := by
  cases r.tiled
  · rfl
  · change 1 - (1 - tint (g false) _) * (1 - tint (g true) _) =
      1 - (1 - tint (f false) _) * (1 - tint (f true) _)
    rw [← h.tone false hx, ← h.tone true hx]
    cases flip
    · rfl
    · rw [mul_comm]; rfl

omit h in
private theorem gradient {f g : Half K} {a b} (t : Lock r i f g a b) :
    g.shot.gradient b = i.m *ᵥ f.shot.gradient a := by
  unfold Shot.gradient
  rw [t.core, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv i.orth, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  exact congrArg _ (funext fun j => congrArg Prod.fst (t.tube.leaf j))

theorem freq (hx : x ∈ U) (hb : Bright ((Half.stave r.tiled f).sail.flag x)) :
    (Half.stave r.tiled g).sail.freq (i.pos x) =
    (Wing.sign flip : K) • (i.m *ᵥ (Half.stave r.tiled f).sail.freq x) := by
  obtain ⟨e, a, rfl, ha⟩ := flag_lift h.first (Shot.bright_pos hb)
  obtain ⟨b, s⟩ := Step.fwd a (Δ e)
  have t := (h.vignette e).left s (.inr ha) hx
  have ht : (f e).tau = (g _).tau := t.loc.tau
  have hs : Wing.sign (xor e flip) = (Wing.sign flip : K) * Wing.sign e := by
    cases flip <;> cases e <;> simp [Wing.sign]
  rw [← t.pos, h.second.freq (ha.trans_eq t.flag.symm), h.first.freq ha, ht,
    gradient t.toLock, hs, mul_div_assoc, mul_smul, Matrix.mulVec_smul]

theorem facing [Lens.Theory] (hi : I) (huniv : full = true → U = Set.univ) :
    Silo.Passport.Facing r.pitch r.ratio U i flip full
      (Half.stave r.tiled f) (Half.stave r.tiled g) σ ψ where
  stave := {
    tiled := rfl
    port := by
      have hp := (h.vignette flip).second.groom.fit.port
      rw [Bool.xor_self] at hp
      exact hp.trans (h.vignette false).first.groom.fit.port.symm
    wing e := (h.vignette e).wing hi _ huniv
    flag := h.flag
    freq := h.freq }
  light e := (h.vignette e).light
  band := h.band_read

end Reel
end

/-! ## Matching from launch -/

section
variable {r : Gear} {f g : Half K} {τ : K} {a b : Coord K}
variable {i : Iso} {Δ : Launch K} {U : Set K4}

theorem Cut.token (h : Cut r f) (ha : f.Visible a) :
    Geod.Token (bid r) f.shot f.guide f.fringe a :=
  h.groom.geodToken (Shot.bright_of_tenth ((show (1:K)/10 ≤ 9/10 by norm_num).trans (h.ink ha)))

theorem Cut.lock [Geod.LensTheory]
    (hf : Cut r f) (hg : Cut r g) (τ : f.tau = g.tau) (hs : Step Δ a b)
    (ha : f.Visible a) (hb : g.Visible b)
    (launch : ∀ᶠ l in nhdsZ a.1, f.bare.EchoLaunch i g.bare l (l+Δ))
    (metric : ∀ s ∈ Set.uIcc 0 a.2, ∀ᶠ x in nhdsZ (f.guide.Z (a.1, s)),
      g.guide.g (i.pos x) = i.m * f.guide.g x * i.mᵀ) :
    Lock r i f g a b := by
  have h := of_eventually_nhdsZ launch
  rw [← hs.launch] at h
  let m : Geod.Motion := ⟨i.m, i.a⟩
  have H : m.Match (bid r) f.guide g.guide a (b.1 - a.1) := by
    refine ⟨?_, i.price_m.mono (neg_nonpos.mpr (div_nonneg hf.b0 (by positivity))), ?_, ?_⟩
    · change i.m.det ≠ 0
      have d := congrArg Matrix.det i.orth
      rw [Matrix.det_mul, Matrix.det_one] at d
      exact right_ne_zero_of_mul_eq_one d
    · obtain ⟨p, hp⟩ := mem_nhdsZ.mp launch
      rw [hs.launch, add_sub_cancel_left]
      exact ⟨p, fun l hl => ⟨(hp hl).point, (hp hl).lead, (hp hl).j⟩⟩
    · intro t ht
      have ht' : a.2 * t ∈ Set.uIcc 0 a.2 := by
        rcases le_total 0 a.2 with h0|h0
        · rw [Set.uIcc_of_le h0]
          exact ⟨mul_nonneg h0 ht.1, mul_le_of_le_one_right h0 ht.2⟩
        · rw [Set.uIcc_of_ge h0]
          exact ⟨(mul_one _).symm.trans_le (mul_le_mul_of_nonpos_left ht.2 h0),
            mul_nonpos_of_nonpos_of_nonneg h0 ht.1⟩
      obtain ⟨p, hp⟩ := mem_nhdsZ.mp (metric _ ht')
      refine ⟨p, fun x hx => ?_⟩
      change _ = i.mᵀ * g.guide.g (i.pos x) * i.m
      rw [hp hx, ← mul_assoc i.mᵀ, ← mul_assoc i.mᵀ, i.orth, one_mul, mul_assoc, i.orth, mul_one]
  have mir := (hf.token ha).mirrors (hg.token hb) hs.snd H h.fringe
  exact ⟨hf, hg, hf.ink ha, hg.ink hb, hs.snd, τ, hf.groom.fit.port.trans hg.groom.fit.port.symm,
    h.q.symm, h.p.symm, mir.tile, mir.u, mir.mirrors⟩

/-- Preparedness of one snapshot. -/
structure Still (r : Gear) (τ : K) (f : Half K) : Prop extends Cut r f where
  tau : f.tau = τ
  light (a : _) : HolAt f.light a
  haze (j) (a : _) : HolAt (f.haze j) a
  flag (a : _) : HolAt f.flag a

namespace Still
variable [ArcTheory]

private theorem positive {c : Coord K → K} (h : HolAt c a) (ha : 0 < c a) :
    ∀ᶠ l in nhdsZ a.1, 0 < c (l, a.2) := by
  obtain ⟨p, hp⟩ := exists_low ha.ne'
  have hh := h.comp (f := fun l => (l, a.2)) (x := a.1) (HolAt.id.pair (.const _))
  filter_upwards [hh.contAtZ.tendsto.eventually_mem (disc_mem_nhdsZ p)] with l hl
  have hi := High.abs_lt (show High p (c (l, a.2) - c a) from hl) hp
  rw [abs_of_pos ha] at hi
  simpa only [neg_add_cancel] using lt_sub_iff_add_lt.mp (abs_lt.mp hi).1

theorem near_visible (h : Still r τ f) (ha : f.Visible a) :
    ∀ᶠ l in nhdsZ a.1, f.Visible (l, a.2) := by
  rcases ha with ⟨j, ha⟩|ha
  · exact (positive (h.haze j a) ha).mono fun _ hv => .inl ⟨j, hv⟩
  · exact (positive (h.flag a) ha).mono fun _ => Or.inr

theorem near_shows (h : Still r τ f) (ha : f.Shows a) :
    ∀ᶠ l in nhdsZ a.1, f.Shows (l, a.2) := by
  rcases ha with ha|ha
  · exact (positive (h.light a) ha).mono fun _ => Or.inl
  · exact (positive (h.flag a) ha).mono fun _ => Or.inr

/-! ### Matching via tips -/

private theorem twin_launch {l : Launch K} (h : ∀ᶠ k in nhdsZ l, f.Twin g k) :
    f.EchoLaunch .ident g l l := by
  have hl := of_eventually_nhdsZ h
  have add := (HolAt.const l).add (HolAt.id (x := 0))
  have sh := add.contAtZ.tendsto
  rw [add_zero] at sh
  refine ⟨by rw [Iso.pos_ident, hl.point], by rw [Iso.m_ident, Matrix.one_mulVec, hl.lead],
    hl.j.symm, hl.q.symm, hl.p.symm, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := mem_nhdsZ.mp h
    refine ⟨p, fun k hk => ?_⟩
    have ht := hp hk
    rw [sub_self, add_zero, add_zero, Geod.Fringe.probe, Geod.Fringe.probe, hl.tile, hl.base,
      ht.tile, ht.base, ht.tilt, ht.focus, ht.bias]
  · filter_upwards [sh.eventually h] with d hd
    rw [hd.knit, hl.knit]
  · filter_upwards [sh.eventually h] with d hd
    rw [hd.fine, hl.fine]

omit [ArcTheory] in
private theorem turns (τ : f.tau = g.tau) (h : f.bare.Twin g.bare a.1) :
    Turns r.ratio f g a a where
  theta := by
    change IntK (g.fringe.tile a.1 / g.tau - f.fringe.tile a.1 / f.tau)
    have e : f.fringe.tile _ = g.fringe.tile _ := h.tile
    simp [e, τ]
  knit j := by
    have e : f.knit _ = g.knit _ := h.knit
    simp [e]
  mask := by
    have e : f.fringe.base _ = g.fringe.base _ := h.base
    have e' : f.fine _ = g.fine _ := h.fine
    simp [e, e']

private def Tips (f g : Half K) (U : Set K4) : Prop :=
  ∀ ⦃c⦄, f.Shows c → f.win.pos c ∈ U → f.Tip g c

variable [Geod.LensTheory]

private theorem tip (hf : Still r τ f) (hg : Still r τ g)
    (hz : Zone r f U) (ht : Tips f g U)
    (ha : f.Shows a) (hu : f.win.pos a ∈ U) :
    g.Shows a ∧ Tie r .ident f g True a a := by
  have t := ht ha hu
  have hb : g.Shows a := by
    rwa [Half.Shows, ← t.light, ← t.flag]
  have near : ∀ᶠ l in nhdsZ a.1, f.bare.Twin g.bare l := by
    filter_upwards [hf.near_shows ha, disc_mem_nhdsZ (3*r.pitch/4)] with l hl hd
    exact (ht hl ((hz.pos_iff ha (Near.pair hd Near.self)).mp hu)).twin
  have launch := twin_launch near
  have hs : Step 0 a a := ⟨(add_zero _).symm, rfl⟩
  have eq := hf.tau.trans hg.tau.symm
  refine ⟨hb, hf.lock hg.toCut eq hs (hf.visible ha) (hg.visible hb) ?_ ?_,
    t.light.symm, t.flag.symm, t.shine.symm, t.canvas.symm, t.hinge.symm,
    launch.knit, launch.fine, fun _ => turns eq t.twin⟩
  · filter_upwards [eventually_eventually_nhdsZ near] with l hl
    rw [add_zero]
    exact twin_launch hl
  · intro s hs
    filter_upwards [t.metric hs] with x hx
    rw [Iso.pos_ident, Iso.m_ident, Matrix.transpose_one, one_mul, mul_one]
    exact hx.symm

private theorem vignette_tip (hf : Still r τ f) (hg : Still r τ g)
    (hz : Zone r f U) (hw : Zone r g U) (hl : Tips f g U) (hr : Tips g f U) :
    Vignette r .ident f g U 0 True := by
  have e : Iso.ident.symm.pos = id := by funext x; simp
  have eq {a b} (hs : Step 0 a b) : a = b :=
    Prod.ext (hs.launch.trans (add_zero _)).symm hs.snd
  refine ⟨hz, by rw [e]; exact hw, ?_, ?_⟩
  · intro a b hs ha hu
    rw [← eq hs]
    exact (hf.tip hg hz hl ha hu).2
  · intro a b hs hb hu
    rw [e, id_eq] at hu
    obtain ⟨ha, t⟩ := hg.tip hf hw hr hb hu
    rw [eq hs]
    exact (hf.tip hg hz hl ha (by rwa [t.pos, Iso.pos_ident])).2

/-! ### Matching via reprise -/

variable {I : Prop} {σ ψ : K4 → K}
variable (hf : Still r τ f) (hg : Still r τ g)
variable (nom : NomMatch i Set.univ f.guide.g g.guide.g)
variable (hr : f.reprise i I r.ratio σ ψ g Δ)
include hf hg nom hr

theorem reprise (hs : Step Δ a b) (hab : f.Visible a ∨ g.Visible b) :
    Tie r i f g I a b := by
  obtain ⟨l, s⟩ := a
  have eq : b = (l+Δ, s) := Prod.ext hs.launch hs.snd.symm
  subst b
  obtain ⟨p, launch, turn, _⟩ := hr l s hab
  have ha := hab.elim id p.visible.mpr
  refine ⟨hf.lock hg.toCut (hf.tau.trans hg.tau.symm) hs ha (p.visible.mp ha) ?_ ?_,
    p.light, p.flag, p.shine, p.canvas, p.hinge, launch.knit, launch.fine,
    fun hi => ⟨(turn hi).theta, (turn hi).knit, (turn hi).mask⟩⟩
  · exact (hf.near_visible ha).mono fun k hk => (hr k s (.inl hk)).2.1
  · exact fun _ _ => .of_forall fun _ => nom (Set.mem_univ _)

theorem vignette_reprise : Vignette r i f g Set.univ Δ I := by
  have zone {f} (hf : Still r τ f) : Zone r f Set.univ :=
    ⟨hf.toCut, fun _ _ => Set.subset_univ _, fun _ _ _ _ _ _ _ => Set.mem_univ _⟩
  exact ⟨zone hf, zone hg, fun hs ha _ => hf.reprise hg nom hr hs (.inl (hf.visible ha)),
    fun hs hb _ => hf.reprise hg nom hr hs (.inr (hg.visible hb))⟩

end Still
end

/-! ## Application to takes -/

open Silo
variable [Request] [Design] [Forecast] [PiecerAll]

abbrev rate (a : Take) := a.gear (Toll.base a.b.slip.year)

structure Stock (a : Take) : Prop where
  solo : a.Solo (Toll.base a.b.slip.year)
  cast (v) : Half.Cast (cleared (rate a)) (rate a) (fun e => a.half e v)

namespace Stock
variable {a b : Take} (ha : Stock a) {v w : K} {i : Iso} {U : Set K4}
include ha

theorem metric (e v) : (a.half e v).guide.g = a.b.nom v := ha.solo.fit.metric e v

variable [ArcTheory]

theorem still (e v) : Still (rate a) a.tau (a.half e v) := by
  have h := ha.solo.fit.broad e
  have atv (c) : HolAt (fun d : Coord K => (v, d)) c := (HolAt.const v).pair .id
  exact ⟨⟨h.groom v, (ha.cast v).shot e⟩, ha.solo.tau e v,
    fun c => (h.light.holAt _).comp (atv c),
    fun j c => ((h.haze j).holAt _).comp (atv c),
    fun c => (h.flag.holAt _).comp (atv c)⟩

omit [ArcTheory] in
theorem clean [Lens.Theory] : a.Clean :=
  ⟨ha.solo, fun v e _ hc => (valid _ _).formulas ((ha.cast v).shot e) hc,
    fun {v} => Reel.flag_lift (ha.cast v)⟩

variable [Geod.LensTheory]

theorem tap (e e' : Bool) {Δ : Launch K} {c d}
    (hs : Step Δ c d) (hc : (a.half e v).Visible c) (hd : (a.half e' w).Visible d)
    (hl : ∀ᶠ l in nhdsZ c.1, (a.half e v).bare.EchoLaunch i (a.half e' w).bare l (l+Δ))
    (hm : ∀ s ∈ Set.uIcc 0 c.2, ∀ᶠ x in nhdsZ ((a.half e v).guide.Z (c.1, s)),
      a.b.nom w (i.pos x) = i.m * a.b.nom v x * i.mᵀ) :
    Shot.Local i.m i.a (a.half e v).shot (a.half e' w).shot c d := by
  have hf := ha.still e v
  have hg := ha.still e' w
  exact (hf.lock hg.toCut (hf.tau.trans hg.tau.symm) hs hc hd hl
    (by rw [ha.metric, ha.metric]; exact hm)).loc

variable [Lens.Theory]

theorem matched {flip I Δ}
    (nom : NomMatch i Set.univ (a.b.nom v) (a.b.nom w))
    (hr : a.reprise v w i flip I Δ) :
    a.Matched v w i flip I Δ := by
  have m (e) : NomMatch i Set.univ (a.half e v).guide.g (a.half (xor e flip) w).guide.g := by
    rw [ha.metric, ha.metric]
    exact nom
  have reel : Reel (rate a) i (fun e => a.half e v) (fun e => a.half e w)
      Set.univ flip Δ I (a.band v) (a.band w) :=
    ⟨ha.cast v, ha.cast w, fun e => (ha.still _ _).vignette_reprise (ha.still _ _) (m e) (hr e),
      fun {e c} hc _ => (hr e c.1 c.2 (.inl ((ha.still e v).visible hc))).2.2.2⟩
  refine ⟨?_, fun e => (reel.vignette e).light, fun e => (reel.vignette e).slope,
    fun _ => reel.flag (Set.mem_univ _), fun _ => reel.freq (Set.mem_univ _),
    fun _ => reel.band_read (Set.mem_univ _), fun hi => reel.facing hi (fun _ => rfl)⟩
  intro e l s f g c d hc
  have hs : Step (Δ e) c d := ⟨rfl, rfl⟩
  have t := (ha.still _ _).reprise (ha.still _ _) (m e) (hr e) hs hc
  exact ⟨t.pos, t.loc⟩

theorem facing (hb : Stock b) (hp : (a.stave 0).port = (b.stave 0).port) (h : a.Overlap b v w U) :
    Passport.Facing a.pitch a.ratio U .ident false false
      (a.stave v) (b.stave w) (a.band v) (b.band w) := by
  have port : (a.half false 0).port = (b.half false 0).port := hp
  have cell : a.cell = b.cell := by rw [Take.cell, Take.cell, h.same.role, h.same.color]
  have tau : a.tau = b.tau := by rw [Take.tau, Take.tau, h.same.ticket, cell]
  have eq : rate a = rate b := by
    unfold rate Take.gear
    rw [h.same.ticket, cell, port, h.same.role]
  have reel : Reel (rate a) .ident (fun e => a.half e v) (fun e => b.half e w)
      U false 0 True (a.band v) (b.band w) := by
    refine ⟨ha.cast _, by rw [eq]; exact hb.cast _, ?_, ?_⟩
    · intro e
      rw [Bool.xor_false]
      have hf := ha.still e v
      have hg := hb.still e w
      rw [← eq, ← tau] at hg
      exact hf.vignette_tip hg
        ⟨hf.toCut, h.wide, h.escortsLeft e⟩ ⟨hg.toCut, h.wide, h.escortsRight e⟩
        (fun _ hc hu => (h.left _ hu hc rfl).1)
        (fun _ hc hu => (h.right _ hu hc rfl).1)
    · intro e c hc hu
      rw [Iso.pos_ident]
      exact (h.left _ hu hc rfl).2.symm
  have stave : b.stave w = Half.stave (rate a).tiled (fun e => b.half e w) := by rw [eq]; rfl
  rw [stave]
  exact reel.facing trivial (by simp)

end Stock
end Film
end

/-! ## Assembly -/

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [Unary] [Cash] [Ember]

private theorem stock [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {a : Take} (hp : p.OK) (ha : a.Valid p) :
    Film.Stock a := by
  obtain ⟨i, w, h⟩ := ha.event
  let s : Stagebill := { i, w, b := a.b }
  have hs : s.OK p := h
  have t : a.At s (Toll.base a.b.slip.year) :=
    ⟨ha.plays, rfl, (Cash.audit hp hs).base ..⟩
  exact ⟨Unary.runs _ hp hs rfl t, (Ember.dressed hp hs t.pays).calm⟩

variable [ArcTheory] [Geod.LensTheory]

theorem tapTheory : TapTheory where
  tap hp ha _ _ _ _ _ _ Δ hc hd hl hm :=
    (stock hp ha).tap (Δ := Δ) _ _ ⟨rfl, rfl⟩ hc hd hl hm

variable [Lens.Theory]

theorem matchedTheory : MatchedTheory where
  matched hp ha := (stock hp ha).matched

theorem makeFilm : Film where
  clean hp ha := (stock hp ha).clean
  refresh := Unary.refresh
  facing hp ha hb h := (stock hp ha).facing (stock hp hb)
    (Unary.refresh _ hp rfl h.same ha hb).port h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.tapTheory
  SmoothBranching.ADS.Ext.Relay.matchedTheory SmoothBranching.ADS.Ext.Relay.makeFilm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
