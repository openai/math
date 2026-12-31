module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspBerth

/-!
# TT, payment, and ticket codec

These operations take a single ray channel, read by the moving TT
frame, and pack again into the same frame. As for the other
operations the best definition is seatwise with a linear extension;
the operation is also the same mode-wise, on the metric or stress
coefficients as appropriate.

We formulate consequences of the geometry as `Prism`. In particular,
read/pack commute with the rotations, and have controlled calendar
costs and joint lifts. They preserve the weather poses. To see that
TT outputs are met, we use compatibility on the windows; this works
on modes, avoiding any claim the seat TT property itself follows
from window compatibility.

Then, via an abstract ticket geometry, we prove the codec
between packet and booth values, with or without the TT frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace ClaspDesk

open ZoomCalc Place Aurora Rotate
open scoped ArrayFast ZoomCalc.Tablet Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {m : Menu} {b : Book}

open scoped Matrix
open Axis

variable (o : Office b) (e : Age)

abbrev OnRay (l : Label m) := channel l.1 ∈ Kin.rays
abbrev Glint (d : PixelSite) (l : Label b.page) := Spot o e d l ∧ OnRay l
abbrev px (d : PixelSite) (l : Label b.page) := o.vignette.view d.2.2 l.1
abbrev Lane := Fin 2 → KC

def capture (p : Pixel KC) (stress : Bool) (v : KM) : Lane :=
  if stress then assess p v else p.label v

structure Flash (d : PixelSite) (l : Label b.page) : Prop where
  symm (t) : ((px o d l).emit t).IsSymm
  label (t) : (px o d l).label ((px o d l).emit t) = t
  emit {t q} : Price q t → Price (q - 100*o.wide) ((px o d l).emit t)
  grab (s) {v q} : Price q v → Price (q - 100*o.wide) (capture (px o d l) s v)
  frost_emit (t) : (px o d (-l)).emit (star t) = frost ((px o d l).emit t)
  frost_grab (s v) : capture (px o d (-l)) s (frost v) = star (capture (px o d l) s v)
  turn_emit {a φ} : Dance b d.1 a φ → ∀ t,
    (px o (partner a φ d) l).emit t = φ.mat ((px o d l).emit t)
  turn_grab {a φ} : Dance b d.1 a φ → ∀ s v,
    capture (px o (partner a φ d) l) s (φ.mat v) = capture (px o d l) s v

structure Prism : Prop where
  ray {d l} : Glint o e d l → Flash o d l
  compatible {k} {d : PixelSite} : o.plan.Has k → d.2.2 ∈ o.plan.face k →
    Glint o e d (eh k, gh k) → ∀ ⦃w⦄, w ∈ o.plan.windows k →
    ∀ ⦃z⦄, z ∈ w.S → w.chart z = d.2.2 → ∀ t,
    SW.Slice (w.v z) (examine w z ((px o d (eh k, gh k)).emit t))
  arc {d l i} : zoom o e d → i ∈ delta → Glint o e (d i) l →
    (∀ ⦃f⦄, Arc f → Arc (fun t => (px o (d t) l).emit (f t))) ∧
    (∀ s ⦃f⦄, Arc f → Arc (fun t => capture (px o (d t) l) s (f t)))
  lift {A R : Type} [Reps A R] {d l} {U : Set A} : LiftsOn d U → LiftsOn l U →
    (∀ t ∈ U, Glint o e (d t) (l t)) →
    (∀ ⦃f⦄, LiftsOn f U → LiftsOn (fun t => (px o (d t) (l t)).emit (f t)) U) ∧
    (∀ s ⦃f⦄, LiftsOn f U → LiftsOn (fun t => capture (px o (d t) (l t)) s (f t)) U)

structure ClaspKey : Prop extends Chime o e, Mirror o e, Prism o e

def reveal (s : Bool) (u : Seats b.page) : Seats b.page :=
  fun d l => fig o s d.2.2 l.1 (u d l)

def develop (s : Bool) (f : Packet b.page) : Packet b.page := publish (reveal o s f.seats)

omit [Place.Socket] in
theorem fig_eq (s) (d : PixelSite) {l} (h : OnRay l) (v) :
    fig o s d.2.2 l.1 v = (px o d l).emit (capture (px o d l) s v) := by
  obtain ⟨_, hr⟩ := h
  unfold fig
  rw [← hr]
  rfl

variable {o e}

namespace ClaspKey
variable (h : ClaspKey o e) (s : Bool)
include h

theorem price_fig {d l v} (hs : v ≠ 0 → Spot o e d l) {q} (hp : Price q v) :
    Price (q - 200*o.wide) (fig o s d.2.2 l.1 v) := by
  by_cases hn : v = 0
  · rw [hn, fig_zero]; exact Price.zero
  unfold fig
  cases hc : channel l.1
  · exact hp.mono (by linarith only [h.wide])
  · have r := h.ray ⟨hs hn, _, hc.symm⟩
    exact (r.emit (r.grab s hp)).mono (le_of_eq (by ring))
  · exact Price.zero

theorem lift_fig [Wire] {A R : Type} [Reps A R] {U : Set A} {d l f}
    (hd : LiftsOn d U) (hl : LiftsOn l U) (hf : LiftsOn f U)
    (hs : ∀ t ∈ U, f t ≠ 0 → Spot o e (d t) (l t)) :
    LiftsOn (fun t => fig o s (d t).2.2 (l t).1 (f t)) U := by
  apply lifts_dark hf
  · intro q
    exact ⟨q + 200*o.wide, fun t ht hp => add_sub_cancel_right q (200*o.wide) ▸
      h.price_fig s (hs t ht) hp⟩
  let V := {t | t ∈ U ∧ f t ≠ 0}
  have sel k : LiftsOn (fun t => channel (l t).1 ∈ k) V :=
    (select_keep k).comp (hl.mono fun _ ht => ht.1) fun _ ht => (hs _ ht.1 ht.2).int
  apply (sel .rays).split
  · have inc : {t | t ∈ V ∧ OnRay (l t)} ⊆ U := fun _ ht => ht.1.1
    have x := h.lift (hd.mono inc) (hl.mono inc) fun t ht => ⟨hs t ht.1.1 ht.1.2, ht.2⟩
    exact (x.1 (x.2 s (hf.mono inc))).congr fun t ht => (fig_eq o s (d t) ht.2 _).symm
  · refine (((sel .core).if_then_else (hf.mono fun _ ht => ht.1) (.const 0)).mono
      fun _ ht => ht.1).congr fun t ht => ?_
    dsimp only
    unfold fig
    cases eq : channel (l t).1
    · rw [ite_eq_left (show (Channel.base : Channel b.page) ∈ Kin.core from rfl)]
    · exact (ht.2 ⟨_, eq.symm⟩).elim
    · exact ite_eq_right (by rintro ⟨⟩)

theorem berth [Wire] {u} (hu : Berth o e u) : Berth o e (reveal o s u) where
  lift := h.lift_fig s LiftsOn.id.fst LiftsOn.id.snd hu.lift fun _ => hu.spot
  spot hl hn := hu.spot hl fun z => hn (by rw [reveal, z, fig_zero])
  loop hl _ _ θ z hz := congrArg _ (hu.loop hl _ _ θ z hz)
  symm {l} hl d := by
    by_cases hz : u d l = 0
    · rw [reveal, hz, fig_zero]; exact Matrix.isSymm_zero
    unfold reveal fig
    cases eq : channel l.1
    · exact hu.symm hl d
    · exact (h.ray ⟨hu.spot hl hz, _, eq.symm⟩).symm _
    · exact Matrix.isSymm_zero
  move {l} hl {d a φ} hd := by
    unfold reveal
    rw [hu.move hl hd]
    by_cases hz : u d l = 0
    · simp only [hz, Iso.mat_zero, fig_zero]
    by_cases hr : OnRay l
    · have w := h.ray ⟨hu.spot hl hz, hr⟩
      rw [fig_eq _ _ _ hr, fig_eq _ _ _ hr, w.turn_grab hd, w.turn_emit hd]
    unfold fig
    cases eq : channel l.1
    · rfl
    · exact (hr ⟨_, eq.symm⟩).elim
    · exact (φ.mat_zero).symm
  air {l} hl {d} hz := by
    unfold reveal
    simp only [← (linear_fig ..).map_smul]
    by_cases hn : ∃ t ∈ delta, u (d t) l ≠ 0
    · obtain ⟨t, ht, he⟩ := hn
      unfold fig
      cases eq : channel l.1
      · exact hu.air hl hz
      · have w := h.arc hz ht ⟨hu.spot hl he, _, eq.symm⟩
        exact w.1 (w.2 s (hu.air hl hz))
      · exact Arc.const 0
    · push Not at hn
      exact (Arc.const 0).congr fun t ht => by simp only [hn t ht, smul_zero, fig_zero]

variable [Wire] [FourierTheory] {f : Packet b.page}

theorem view (hf : Cabin o e f) (d) {l} (hl : CartInt l) :
    (develop o s f).seats d l = fig o s d.2.2 l.1 (f.seats d l) :=
  (h.berth s hf.berth).read h.toBoarding d hl

theorem lift_view {σ R : Type} [Reps σ R] {f : σ → Packet b.page} (hf : ∀ i, Cabin o e (f i))
    (hl : LiftsPacket f) : LiftsPacket (develop o s ∘ f) :=
  LiftsSeats.publish (s := fun i => reveal o s (f i).seats)
    (h.lift_fig s LiftsOn.id.snd.fst LiftsOn.id.snd.snd hl.slots
      (fun _ hi => (hf _).spot hi.2)) h.toBoarding (fun i => h.berth s (hf i).berth)

variable [ArcTheory]

theorem seen (hf : Cabin o e f) : Cabin o e (develop o s f) :=
  (h.berth s hf.berth).cabin h.toBoarding

theorem retain (hf : Cabin o e f) : tt o (develop o s f) = develop o s f := by
  refine (h.seen false (h.seen s hf)).seat_ext (h.seen s hf) fun d l hl => ?_
  rw [h.view false (h.seen s hf) _ hl, h.view s hf _ hl]
  by_cases hz : f.seats d l = 0
  · rw [hz, fig_zero, fig_zero]
  by_cases hr : OnRay l
  · rw [fig_eq _ _ _ hr, fig_eq _ _ _ hr]
    exact congrArg _ ((h.ray ⟨hf.spot hl hz, hr⟩).label _)
  unfold fig
  cases eq : channel l.1
  · rfl
  · exact (hr ⟨_, eq.symm⟩).elim
  · rfl

variable [IntegrationTheory]

theorem mode (hf : Cabin o e f) (a) {w} (hw : CartInt w) (X) :
    Clock.mode (develop o s f a) w X = fig o s X (eh w) (Clock.mode (f a) w X) := by
  simp only [(h.seen s hf).mode, hf.mode, h.view s hf _ (cart_label hw)]
  exact (map_fourierCoeffZ ((linear_fig ..).mk' _) _ _).symm

theorem paid (hf : Cabin o e f)
    (hm : ∀ a k, o.plan.Has k → channel (eh k) = .base → Face o k (Clock.mode (f a) k)) :
    (develop o s f).Met (o.hearth e) := by
  apply (h.met (h.seen s hf)).mpr
  intro a k hk w hw z hz
  change SW.Slice _ (examine w z (Clock.mode _ k (w.chart z)))
  rw [h.mode s hf _ hk.1]
  by_cases he : Clock.mode (f a) k (w.chart z) = 0
  · rw [he, fig_zero, map_zero]
    exact SW.slice_zero _
  unfold fig
  cases eq : channel (eh k)
  · exact hm a k hk eq w hw z hz
  · have hx : w.chart z ∈ o.plan.face k := of_not_not fun hn =>
      he (h.face hf a hk _ hn).mem
    obtain ⟨θ, hθ⟩ : ∃ θ, f.seats (a, θ, w.chart z) (eh k, gh k) ≠ 0 := by
      by_contra! hn
      apply he
      simp only [hf.mode, hn]
      exact fourierCoeffZ_zero _
    exact h.compatible hk hx ⟨hf.spot (cart_label hk.1) hθ, _, eq.symm⟩ hw hz rfl _
  · change SW.Slice _ (examine w z 0)
    rw [map_zero]
    exact SW.slice_zero _

theorem met_tt (hf : Cabin o e f) (ht : tt o f = f) (hz : keep .core f = 0) :
    f.Met (o.hearth e) := by
  rw [← ht]
  refine h.paid false hf fun a k hk he w _ => ?_
  have z : Clock.mode (f a) k = 0 := by
    funext X
    have x : Clock.mode (keep .core f a) k X = Clock.mode (f a) k X :=
      (h.mode_filter (select_keep .core) hf a hk.1 X).trans (ite_eq_left he)
    rw [← x, hz, Pi.zero_apply, Clock.mode_zero]
    rfl
  rw [z]
  exact .zero

theorem law [ClockTheory] [GenericTheory] : Stop o e (develop o s) where
  closed := h.seen s
  lift := h.lift_view s
  here {f X q} hf hp a w := by
    refine (h.here (h.seen s hf) X (q - 200*o.wide) ?_ a w).mono
      (by unfold handle; linarith only [h.wide])
    intro _ _ _ hl
    rw [h.view s hf _ hl]
    exact h.price_fig s (hf.spot hl) (hf.here_seat hp _ _ _)
  met hf hm := h.paid s hf fun a k hk _ => (h.met hf).mp hm a k hk
  tab hf hl := by
    have hh := h.lift_view s hf hl
    refine (h.seen s (h.tab hf hl)).seat_ext (h.tab (fun i => h.seen s (hf i)) hh) fun d l hi => ?_
    rw [h.view s (h.tab hf hl) d hi, out_tab hh, out_tab hl]
    simp only [Function.comp_apply, h.view s (hf _) d hi]
    exact map_integralZ _ _ (((linear_fig ..).mk' _).restrictScalars K)

theorem resonate [GenericTheory] (hf : Cabin o e f) (ζ) :
    develop o s (tone o ζ f) = tone o ζ (develop o s f) := by
  refine (h.seen s (h.cabin_tone hf ζ)).seat_ext (h.cabin_tone (h.seen s hf) ζ) fun d l hl => ?_
  rw [h.view s (h.cabin_tone hf ζ) _ hl, h.out hf _ _ hl, h.out (h.seen s hf) _ _ hl]
  simp only [pitch, h.view s hf _ hl]
  split
  · exact map_fourierCoeffZ ((linear_fig ..).mk' _) _ _
  · exact fig_zero ..

omit [IntegrationTheory] in
theorem reflect [RawTheory] (hf : Cabin o e f) :
    develop o s (companion f) = companion (develop o s f) := by
  have c := h.companion_law h.toMirror
  refine (h.seen s (c.closed hf)).seat_ext (c.closed (h.seen s hf)) fun d l hl => ?_
  obtain ⟨l, rfl⟩ := neg_surjective l
  rw [h.view s (c.closed hf) _ hl, companion_seat, companion_seat, h.view s hf _ hl.neg, neg_neg]
  by_cases he : f.seats d l = 0
  · simp only [he, map_zero, fig_zero]
  by_cases hr : OnRay l
  · have w := h.ray ⟨hf.spot (neg_neg l ▸ hl.neg) he, hr⟩
    have hn : OnRay (-l) := by simpa only [OnRay, Prod.fst_neg, channel_neg] using hr
    rw [fig_eq _ _ _ hn, fig_eq _ _ _ hr, w.frost_grab, w.frost_emit]
  unfold fig
  rw [Prod.fst_neg, channel_neg]
  cases eq : channel l.1
  · rfl
  · exact (hr ⟨_, eq.symm⟩).elim
  · exact (map_zero frost).symm

variable [GenericTheory] [ClockTheory] [RawTheory]

attribute [local instance] labelDec

/-- All the packet calculus laws. -/
theorem latch (hv : e.Valid b) : Latch o e where
  valid := hv
  channel_neg := channel_neg
  late := h.late
  zero := h.zero
  add := h.add
  smul := h.smul
  tab := h.tab
  out_tab _ := out_tab
  closed := h.closed
  out_keep := h.out_keep
  out_pick hf l := h.out_filter (P := (· = l)) (select_pick l) hf
  out_tt := h.view false
  out_pay := h.view true
  out_tone hf _ _ d _ hl := h.out hf _ d hl
  out_center := Boarding.out_center
  ext hf hg := Cabin.seat_ext hf hg
  here_seat hf _ _ := hf.here_seat
  here hf X q hp a z := (h.here hf X q hp a z).mono (by unfold handle; linarith only [h.wide])
  center_center _ := center_center _
  out_companion _ d l := (companion_seat _ d l).trans (frost_eq _)
  pure_tone := h.pure_tone
  tone_of := h.tone_of
  clock_keep hf k := h.mode_filter (select_keep k) hf
  clock_tt := h.mode false
  clock_pay := h.mode true
  clock_tone hf _ _ := h.clock_tone hf _
  base_shift := h.base_shift
  tt_tt := h.retain false
  tt_pay := h.retain true
  met_center := h.met_center
  met_tt := h.met_tt
  tt_companion := h.reflect false
  pay_companion := h.reflect true
  tone_companion hf _ _ := h.tone_companion h.toMirror hf _
  tt_tone hf _ _ := h.resonate false hf _
  pay_tone hf _ _ := h.resonate true hf _
  center_tone hf _ _ := h.center_tone hf _
  lift_pick := h.lift_pick
  lift_tone _ := h.lift_tone
  tone_bound hf hk _ hz hn := (h.paid_tone hf hz hn).2 hk
  tones := h.tones
  cents_lift := h.cents_lift
  positive := h.positive h.toMirror
  mask := h.mask
  center_law := h.center_law
  companion_law := h.companion_law h.toMirror
  off_law := h.off_law
  tt_law := h.law false
  pay_law := h.law true
  keep_law k := h.stop_filter (select_keep k)
  pick_law l := h.stop_filter (P := (· = l)) (select_pick l)
  tone_law _ := h.tone_law _

end ClaspKey

end ClaspDesk
end

/-!
## Tools for building prisms

Operations on pictures. The arc, lift and price checks are
polynomial in entries if one treats both directions of the change of
frame as data, and separately the density coefficient (absolute
Jacobian determinant). Rotational covariance on metrics and densities
takes the same form since the rotations are orthogonal.
-/

section
open ZoomCalc Rotate Axis
open scoped Matrix ComplexConjugate

variable [Zoom]

namespace ClaspDesk

/-- Picture, carried into a frame (or back out of it) according to form.
`M` is the Jacobian in metric mode and inverse Jacobian in density mode. -/
def carry : Form → KM → KC → KM → KM
  | .metric, M, c, v => c • (Mᵀ * v * M)
  | .density, M, c, v => c • (M * v * Mᵀ)

/-! ### Costs and analyticity -/

namespace Picture

variable {A R : Type} [Reps A R] {U : Set A}

theorem tra {M : KM} {q} (h : Price q M) : Price q Mᵀ := fun i j => h j i

theorem carry_price {M v : KM} {c : KC} {q r} (h : Price q M)
    (hc : Price q c) (hv : Price r v) (k) : Price (r + 3*q) (carry k M c v) := by
  rw [show r + 3*q = q + (q + r + q) by ring]
  cases k
  · exact hc.smul (((tra h).mul hv).mul h)
  · exact hc.smul ((h.mul hv).mul (tra h))

theorem tra_lift {M : A → KM} (h : LiftsOn M U) : LiftsOn (fun t => (M t)ᵀ) U :=
  h.linear (Matrix.transposeLinearEquiv _ _ K KC).toLinearMap

theorem carry_lift {M v : A → KM} {c : A → KC} (h : LiftsOn M U)
    (hc : LiftsOn c U) (hv : LiftsOn v U) (k) :
    LiftsOn (fun t => carry k (M t) (c t) (v t)) U := by
  cases k
  · exact hc.csmul (((tra_lift h).mul hv).mul h)
  · exact hc.csmul ((h.mul hv).mul (tra_lift h))

theorem tra_arc {M : K → KM} (h : Arc M) : Arc (fun t => (M t)ᵀ) := fun i j => h j i

theorem carry_arc {M v : K → KM} {c : K → KC} (h : Arc M)
    (hc : Arc c) (hv : Arc v) (k) : Arc (fun t => carry k (M t) (c t) (v t)) := by
  cases k
  · exact hc.smul' (((tra_arc h).mul hv).mul h)
  · exact hc.smul' ((h.mul hv).mul (tra_arc h))

def weight (p : Pixel KC) : KC := (|p.jac.det.re| : K)

theorem pair_price {m n : KM} {q q'} (h : Price q m) (h' : Price q' n) :
    Price (q+q') (EE.pair m n) :=
  .sum fun i _ => .sum fun j _ => (h i j).mul (h' i j)

theorem cost {p : Pixel KC} {w : ℝ} (hw : 0 ≤ w)
    (hj : Price (-w) p.jac) (hi : Price (-w) p.ijac)
    (hs : Price (-w) p.scale) (ht : Price (-w) p.iscale)
    (hu : Price (-w) p.u) (hh : Price (-w) p.h)
    (ha : Price (-w) p.amp) (hb : Price (-w) p.iamp) :
    (∀ ⦃t q⦄, Price q t → Price (q - 100*w) (p.emit t)) ∧
    (∀ s ⦃v q⦄, Price q v → Price (q - 100*w) (capture p s v)) := by
  constructor
  · intro t q hq
    have h : Price (q + -w) (SW.writeTT p.h t) :=
      Price.sum fun i _ => (hq i).smul (hh i)
    exact (carry_price hi ht (ha.smul h) .metric).mono (by linarith only [hw])
  · intro s v q hq i
    cases s
    · have c : Price 0 (EE.half : KC) := by
        simpa [EE.half, ← one_add_one_eq_two] using (Price.real (2⁻¹)).ofK
      exact (hb.mul (c.mul (pair_price ((hu.mul (hh i)).mul hu)
        (carry_price hj hs hq .metric)))).mono (by linarith only [hw])
    · have hd : Price (-4*w) (weight p) := by
        simpa [weight] using hj.detZ.re.abs.ofK
      exact (pair_price (hh i) (carry_price (hi.mono (by linarith only [hw]))
        hd hq .density)).mono (by linarith only [hw])

theorem pair_lift {m n : A → KM} (h : LiftsOn m U) (h' : LiftsOn n U) :
    LiftsOn (fun t => EE.pair (m t) (n t)) U :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).mul (h'.entry i j)

theorem lift {p : A → Pixel KC}
    (hj : LiftsOn (fun t => (p t).jac) U) (hi : LiftsOn (fun t => (p t).ijac) U)
    (hs : LiftsOn (fun t => (p t).scale) U) (ht : LiftsOn (fun t => (p t).iscale) U)
    (hu : LiftsOn (fun t => (p t).u) U) (hh : LiftsOn (fun t => (p t).h) U)
    (ha : LiftsOn (fun t => (p t).amp) U) (hb : LiftsOn (fun t => (p t).iamp) U)
    (hd : LiftsOn (fun t => weight (p t)) U) :
    (∀ ⦃f⦄, LiftsOn f U → LiftsOn (fun t => (p t).emit (f t)) U) ∧
    (∀ s ⦃f⦄, LiftsOn f U → LiftsOn (fun t => capture (p t) s (f t)) U) := by
  constructor
  · intro f hf
    exact carry_lift hi ht (ha.csmul (show LiftsOn (fun t => SW.writeTT (p t).h (f t)) U
      from .sum fun i _ => (hf.apply i).csmul (hh.apply i))) .metric
  · intro s f hf
    refine .pi fun i => ?_
    cases s
    · exact hb.mul ((.const EE.half : LiftsOn _ U).mul (pair_lift
        ((hu.mul (hh.apply i)).mul hu) (carry_lift hj hs hf .metric)))
    · exact pair_lift (hh.apply i) (carry_lift hi hd hf .density)

theorem pair_arc {m n : K → KM} (h : Arc m) (h' : Arc n) :
    Arc (fun t => EE.pair (m t) (n t)) :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).mul (h'.entry i j)

theorem arc {p : K → Pixel KC}
    (hj : Arc (fun t => (p t).jac)) (hi : Arc (fun t => (p t).ijac))
    (hs : Arc (fun t => (p t).scale)) (ht : Arc (fun t => (p t).iscale))
    (hu : Arc (fun t => (p t).u)) (hh : Arc (fun t => (p t).h))
    (ha : Arc (fun t => (p t).amp)) (hb : Arc (fun t => (p t).iamp))
    (hd : Arc (fun t => weight (p t))) :
    (∀ ⦃f⦄, Arc f → Arc (fun t => (p t).emit (f t))) ∧
    (∀ s ⦃f⦄, Arc f → Arc (fun t => capture (p t) s (f t))) := by
  constructor
  · intro f hf
    exact carry_arc hi ht (ha.smul' (show Arc (fun t => SW.writeTT (p t).h (f t))
      from .sum fun i _ => (hf.apply i).smul' (hh.apply i))) .metric
  · intro s f hf i
    cases s
    · exact hb.mul ((.const EE.half : Arc _).mul (pair_arc
        ((hu.mul (hh.apply i)).mul hu) (carry_arc hj hs hf .metric)))
    · exact pair_arc (hh.apply i) (carry_arc hi hd hf .density)

/-! ### Rotation and reflection -/

theorem round_trip {c d : KC} {M N : KM} (h : d*c = 1) (hi : N*M = 1) (k : Form) (v) :
    carry k N d (carry k M c v) = v := by
  cases k
  · have hm := mul_eq_one_comm.mp hi
    simp only [carry, mul_smul_comm, smul_mul_assoc, smul_smul, h, one_smul,
      ← mul_assoc, ← Matrix.transpose_mul, hm, Matrix.transpose_one, one_mul]
    rw [mul_assoc, hm, mul_one]
  · simp only [carry, mul_smul_comm, smul_mul_assoc, smul_smul, h, one_smul,
      ← mul_assoc, hi, one_mul]
    rw [mul_assoc, ← Matrix.transpose_mul, hi, Matrix.transpose_one, mul_one]

theorem symmetry {v : KM} (h : v.IsSymm) (k : Form) (M c) : (carry k M c v).IsSymm := by
  cases k <;> simp only [carry, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    h.eq, Matrix.transpose_transpose, mul_assoc]

theorem rotate_metric (φ : Iso) (M c v) :
    carry .metric (φ.mc * M) c (φ.mat v) = carry .metric M c v := by
  simp only [carry, Iso.mat, Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc φ.mcᵀ, φ.orth_mc, one_mul, ← mul_assoc φ.mcᵀ, φ.orth_mc, one_mul]

theorem rotate_density (φ : Iso) (M c v) :
    carry .density (M*φ.mcᵀ) c (φ.mat v) = carry .density M c v := by
  simpa only [carry, Matrix.transpose_mul, Matrix.transpose_transpose]
    using rotate_metric φ Mᵀ c v

theorem push_metric (φ : Iso) (M c v) :
    carry .metric (M*φ.mcᵀ) c v = φ.mat (carry .metric M c v) := by
  simp only [carry, Iso.mat, Matrix.transpose_mul, Matrix.transpose_transpose, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem push_density (φ : Iso) (M c v) :
    carry .density (φ.mc*M) c v = φ.mat (carry .density M c v) := by
  simp only [carry, Iso.mat, Matrix.transpose_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem frost_mul (x y) : frost (x*y) = frost x * frost y := by
  simp only [frost_eq]
  exact Matrix.ext ((starRingEnd KC).map_matrix_mul x y)

theorem frost_t (x) : frost xᵀ = (frost x)ᵀ := by rw [frost_eq, frost_eq]; rfl

theorem frost_carry (k M c v) :
    frost (carry k M c v) = carry k (frost M) (conj c) (frost v) := by
  cases k <;> simp only [carry, frost_smul, frost_mul, frost_t]

theorem frost_pair (x y) : conj (EE.pair x y) = EE.pair (frost x) (frost y) := by
  simp only [EE.pair, frost_eq, map_sum, map_mul]
  rfl

/-! ### Sliced-emission and readback -/

theorem window {w : Window} (hw : w.Good) (hs : w.secular) {z} (hz : z ∈ w.S) (t) :
    let p := w.pixel z
    (p.emit t).IsSymm ∧ p.label (p.emit t) = t ∧ SW.Slice (w.v z) (examine w z (p.emit t)) := by
  intro p
  have H : p.Y (p.emit t) = p.amp • SW.writeTT p.h t :=
    round_trip (mul_inv_cancel₀ hw.scale)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hw.jac_good _ hz))) .metric _
  have sl := ((hw.frame hs _ hz).tt_writeTT t).1.smul p.amp
  refine ⟨symmetry sl.1 .metric _ _, ?_, ?_⟩
  · rw [Pixel.label, H, (SW.lin_readTT _ _).map_smul]
    change (w.amp z)⁻¹ • (w.amp z) • _ = _
    rw [inv_smul_smul₀ (hw.amp_ne hs _ hz)]
    exact (hw.frame hs _ hz).read_write t
  · change SW.Slice _ ((w.e z)⁻¹ • p.Y _)
    rw [H]; exact sl.smul _

theorem frost_real (M : KMat 4 4) : frost (KC.cmat M) = KC.cmat M := by
  rw [frost_eq]
  exact Matrix.ext fun i j => KC.conj_ofK _

end Picture
end ClaspDesk

/-! ### Pane frames -/

open Place
variable [Request] [Design] [Forecast] {b : Book} (a : Atlas b) (c : a.Cell)

namespace ClaspDesk

abbrev J (x : KV 4) := KC.cmat (a.paneJac c x)
abbrev Ji (x : KV 4) := KC.cmat ((a.paneJac c x)⁻¹)
abbrev detc (x : KV 4) : KC := (|(a.paneJac c x).det| : K)
abbrev detic (x : KV 4) : KC := (|(a.paneJac c x).det|⁻¹ : K)
abbrev scale : KC := ((a.paneUnit c ^ 2)⁻¹ : K)
abbrev iscale : KC := (a.paneUnit c ^ 2 : K)

end ClaspDesk

namespace Form
open ClaspDesk ClaspDesk.Picture

theorem to_metric (x v) :
    metric.toGlass a c x v = carry .metric (J a c x) (scale a c) v := rfl
theorem from_metric (x v) :
    metric.fromGlass a c x v = carry .metric (Ji a c x) (iscale a c) v := rfl
theorem to_density (x v) :
    density.toGlass a c x v = carry .density (Ji a c x) (detc a c x) v := rfl
theorem from_density (x v) :
    density.fromGlass a c x v = carry .density (J a c x) (detic a c x) v := rfl

attribute [local simp] to_metric from_metric to_density from_density

theorem symm (k : Form) (x) {v : KM} (h : v.IsSymm) :
    (k.toGlass a c x v).IsSymm ∧ (k.fromGlass a c x v).IsSymm := by
  cases k <;> simp [symmetry h]

theorem frost_to (k : Form) (x v) :
    k.toGlass a c x (frost v) = frost (k.toGlass a c x v) := by
  cases k <;> simp only [to_metric, to_density, frost_carry,
    J, Ji, detc, scale, frost_real, KC.conj_ofK]

theorem frost_from (k : Form) (x v) :
    k.fromGlass a c x (frost v) = frost (k.fromGlass a c x v) := by
  cases k <;> simp only [from_metric, from_density, frost_carry,
    J, Ji, detic, iscale, frost_real, KC.conj_ofK]

variable {a c} {x y : KV 4}

theorem inverse (h : a.Pane) (hx : x ∈ a.window c) (k : Form) (v) :
    k.toGlass a c x (k.fromGlass a c x v) = v ∧
    k.fromGlass a c x (k.toGlass a c x v) = v := by
  have hn := (h.here hx).det_ne
  have hi : Ji a c x * J a c x = 1 := by
    rw [Ji, J, ← KC.cmat_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), KC.cmat_one]
  cases k
  · have hc : scale a c * iscale a c = 1 := by
      rw [scale, iscale, ← KC.ofK_mul, inv_mul_cancel₀ (pow_ne_zero _ (h.unit c).ne'), KC.ofK_one]
    exact ⟨round_trip hc (mul_eq_one_comm.mp hi) .metric _,
      round_trip (mul_eq_one_comm.mp hc) hi .metric _⟩
  · have hc : detc a c x * detic a c x = 1 := by
      rw [detc, detic, ← KC.ofK_mul, mul_inv_cancel₀ (abs_ne_zero.mpr hn), KC.ofK_one]
    exact ⟨round_trip hc hi .density _,
      round_trip (mul_eq_one_comm.mp hc) (mul_eq_one_comm.mp hi) .density _⟩

theorem rotation (k : Form) (φ : Iso) (he : a.paneJac c y = φ.m * a.paneJac c x) (v) :
    k.toGlass a c y (φ.mat v) = k.toGlass a c x v ∧
    k.fromGlass a c y v = φ.mat (k.fromGlass a c x v) := by
  have h : J a c y = φ.mc * J a c x := by rw [J, he, KC.cmat_mul]; rfl
  have hi : Ji a c y = Ji a c x * φ.mcᵀ := by
    rw [Ji, he, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv φ.orth, KC.cmat_mul]
    rfl
  cases k
  · simp only [to_metric, from_metric, h, hi, rotate_metric, push_metric, and_self]
  · have hm : |φ.m.det| = 1 := by
      have t := congrArg Matrix.det φ.orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at t
      rcases mul_self_eq_one_iff.mp t with h|h <;> simp [h]
    have e : |(a.paneJac c y).det| = |(a.paneJac c x).det| := by
      rw [he, Matrix.det_mul, abs_mul, hm, one_mul]
    simp only [to_density, from_density, h, hi, detc, detic, e, rotate_density,
      push_density, and_self]

theorem expense (h : a.Pane) (hx : x ∈ a.window c)
    {r} (hd : 0 ≤ b.d) (hw : 100*b.w ≤ b.d) (hr : b.d ≤ r)
    (k : Form) {q v} (hp : Price q v) :
    Price (q - 100*r) (k.toGlass a c x v) ∧ Price (q - 100*r) (k.fromGlass a c x v) := by
  have w := h.here hx
  have j : Price (-(20*b.d)) (J a c x) := w.price.cmat.mono (by linarith only [hd])
  have g : q - 100*r ≤ q + 3*-(20*b.d) := by linarith only [hd, hr]
  cases k
  · exact ⟨(carry_price j (((h.unit_low c).pow 2).inv.ofK.mono
        (by push_cast; linarith only [hw, hd])) hp .metric).mono g,
      (carry_price w.inv_price.cmat (((h.unit_price c).pow 2).ofK.mono
        (by push_cast; linarith only [hw, hd])) hp .metric).mono g⟩
  · exact ⟨(carry_price w.inv_price.cmat (w.det_price.abs.ofK.mono (by linarith only [hw, hd]))
        hp .density).mono g,
      (carry_price j (w.det_low.abs.inv.ofK.mono (by linarith only [hw, hd]))
        hp .density).mono g⟩

theorem analytic (h : a.Pane) (hx : x ∈ a.window c)
    {p} (hp : Arc p) (hi : Set.MapsTo p delta (box (Atlas.paneWidth b) x))
    (k : Form) {v} (hv : Arc v) :
    Arc (fun t => k.toGlass a c (p t) (v t)) ∧ Arc (fun t => k.fromGlass a c (p t) (v t)) := by
  have w := h.here hx
  have j : Arc (fun t => J a c (p t)) := w.hol.cmat hp hi
  have u : Arc (fun t => Ji a c (p t)) := w.hol_inv.cmat hp hi
  cases k
  · exact ⟨carry_arc j (.const (scale a c)) hv .metric,
      carry_arc u (.const (iscale a c)) hv .metric⟩
  · exact ⟨carry_arc u (w.hol_det hp hi).ofK hv .density,
      carry_arc j (w.hol_det_inv hp hi).ofK hv .density⟩

variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] in
private theorem lift_det {M : A → KMat 4 4} (h : LiftsOn M U) :
    LiftsOn (fun t => (M t).det) U := by
  simp only [Matrix.det_apply', Fin.prod_univ_succ, Fin.prod_univ_zero]
  exact .sum fun _ _ => (.mul (.const _) ((h.entry _ _).mul ((h.entry _ _).mul
    ((h.entry _ _).mul ((h.entry _ _).mul (.const _))))))

omit [Request] [Design] [Forecast] in
private theorem lift_inv {M : A → KMat 4 4} (h : LiftsOn M U) (hn : ∀ t ∈ U, (M t).det ≠ 0) :
    LiftsOn (fun t => (M t)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine .matrix fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((lift_det h).inv hn).mul (lift_det (.matrix fun k _ => ?_))
  rcases eq_or_ne k j with rfl|ne
  · simp only [Matrix.updateRow_self]
    exact .const _
  · simp only [Matrix.updateRow_ne ne]
    exact h.entry _ _

theorem lift (h : a.Pane) {c : A → a.Cell} {p}
    (hc : LiftsOn c U) (hp : LiftsOn p U) (hi : ∀ t ∈ U, p t ∈ a.window (c t))
    (k : Form) {v} (hv : LiftsOn v U) :
    LiftsOn (fun t => k.toGlass a (c t) (p t) (v t)) U ∧
    LiftsOn (fun t => k.fromGlass a (c t) (p t) (v t)) U := by
  have lj := h.lifts.comp (hc.pair hp) hi
  have hn t ht := (h.here (hi t ht)).det_ne
  have j : LiftsOn (fun t => J a (c t) (p t)) U :=
    .matrix fun _ _ => (lj.entry _ _).ofK
  have u : LiftsOn (fun t => Ji a (c t) (p t)) U :=
    .matrix fun _ _ => ((lift_inv lj hn).entry _ _).ofK
  cases k
  · have z := (.post hc h.unit_lifts : LiftsOn _ _).pow 2
    exact ⟨carry_lift j (z.inv (fun _ _ => pow_ne_zero _ (h.unit _).ne')).ofK hv .metric,
      carry_lift u z.ofK hv .metric⟩
  · have d := (lift_det lj).abs
    exact ⟨carry_lift u d.ofK hv .density,
      carry_lift j (d.inv (fun _ ht => abs_ne_zero.mpr (hn _ ht))).ofK hv .density⟩

end Form

namespace ClaspDesk
open Picture

/-- Non-chart data of the TT frame (real). -/
structure PlatePair where
  u : KMat 4 4
  h : Fin 2 → KMat 4 4

abbrev PlatePair.U (t : PlatePair) : KM := KC.cmat t.u
abbrev PlatePair.H (t : PlatePair) (i : Fin 2) : KM := KC.cmat (t.h i)

/-- Identify the operations on a pixel at a pre-slide pane point. -/
structure Portrait (x : KV 4) (t : PlatePair) (p : Pixel KC) : Prop where
  jac : p.jac = J a c x
  ijac : p.ijac = Ji a c x
  u : p.u = t.U
  h : p.h = t.H
  scale : p.scale = ClaspDesk.scale a c
  iscale : p.iscale = ClaspDesk.iscale a c
  amp : p.amp = 1
  iamp : p.iamp = 1

namespace Portrait
variable {a c} {x y : KV 4} {t : PlatePair} {p p' : Pixel KC}
variable (r : Portrait a c x t p)
include r

theorem weight : Picture.weight p = detc a c x := by
  unfold Picture.weight
  rw [r.jac, J, ← KC.c_det, KC.ofK_re]

theorem emit (v) :
    p.emit v = Form.metric.fromGlass a c x (SW.writeTT t.H v) := by
  rw [Pixel.emit, Pixel.back, r.ijac, r.iscale, r.amp, r.h, one_smul]
  rfl

theorem capture_label (v) :
    capture p false v = SW.readTT t.U t.H (Form.metric.toGlass a c x v) := by
  change p.label v = _
  rw [Pixel.label, Pixel.Y, r.u, r.h, r.iamp, r.scale, r.jac, one_smul]
  rfl

theorem capture_pay (v) :
    capture p true v = fun i => EE.pair (t.H i) (Form.density.toGlass a c x v) := by
  funext i
  change EE.pair _ (carry .density p.ijac (Picture.weight p) v) = _
  rw [r.h, r.ijac, r.weight]
  rfl

theorem push (s : Portrait a c y t p') (φ : Iso)
    (he : a.paneJac c y = φ.m * a.paneJac c x) :
    (∀ v, p'.emit v = φ.mat (p.emit v)) ∧
    (∀ k v, capture p' k (φ.mat v) = capture p k v) := by
  constructor
  · intro v; rw [s.emit, r.emit, (Form.rotation _ φ he _).2]
  · rintro (_|_) v
    · rw [s.capture_label, r.capture_label, (Form.rotation _ φ he _).1]
    · rw [s.capture_pay, r.capture_pay, (Form.rotation _ φ he _).1]

theorem flip (s : Portrait a c x t p') :
    (∀ v, p'.emit (star v) = frost (p.emit v)) ∧
    (∀ k v, capture p' k (frost v) = star (capture p k v)) := by
  constructor
  · intro v
    rw [s.emit, r.emit, ← Form.frost_from]
    simp only [SW.writeTT, PlatePair.H, map_sum, frost_smul, frost_real]
    rfl
  · have h : conj (EE.half : KC) = EE.half := by simp [EE.half, ← one_add_one_eq_two]
    rintro (_|_) v
    · rw [s.capture_label, r.capture_label, Form.frost_to]
      funext i
      change _ = conj _
      simp only [SW.readTT, PlatePair.U, PlatePair.H, EE.raise, map_mul, h, frost_pair,
        frost_mul, frost_real]
    · rw [s.capture_pay, r.capture_pay, Form.frost_to]
      funext i
      change _ = conj _
      simp only [frost_pair, PlatePair.H, frost_real]

end Portrait
end ClaspDesk

end

/-!
# Tickets between seats and booths

This file is the heart of the packet/profile codec. Use a ticket
(reach point, i.e. a seat plus a choice of pocket representative)
which witnesses the correspondence. The geometry we will need:

* motion along fibers: axial translation, sky dances, periods, decks,
  and a converse connecting any two tickets with matching booth
  coordinates (even up to passive periods); these have exact
  oscillator charges
* motion along arcs (booth probes ↔ cabin weather poses), with the
  discrepancy of the oscillator and the seat dye controlled
* descent of lifts via probes linking both sides on either one's
  possible support. Think a little beyond the exact support cuts;
  we will not assume those cuts by themselves liftable.

We prove here the two-way transfer for an abstract envelope with a
compatible frame and oscillator. It will apply in two situations:

* base slot: Penrose frame on symmetric matrices (density or metric)
* ray debtor: the TT frame; we read two polarization components.

Rolling and reading preserve the desired regularity and have mild
costs; they're inverses with the prescribed TT and symmetry
constraints.
-/

open ZoomCalc Place Aurora Rotate
open scoped ArrayFast ZoomCalc.Tablet Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {m : Menu} {b : Book}

open scoped Matrix
open Axis
open scoped ComplexConjugate

variable (o : Office b) (p : Pod o.toJar)

abbrev ClaspDesk.StubSlip := PixelSite × K × KV 4

namespace Pod
open ClaspDesk
variable {h : Jar b} (p : Pod h)

abbrev Ticket (u : StubSlip) := p.Reach u.1 u.2.1 u.2.2
abbrev table (u : StubSlip) := p.atBooth u.1.1 u.2.1 u.2.2
abbrev tied (u v : StubSlip) := (b.checks p.width).tie (p.table u) (p.table v)

end Pod

namespace ClaspDesk

abbrev faceValue (b : Book) (fee : K → KV 4 → K) (u : StubSlip) :=
  KC.phase (fee u.2.1 (b.fly u.1.1 u.2.2))

def Adjusts (u v : StubSlip) (t : K) (fee : K → KV 4 → K) (χ : K) :=
  faceValue b fee v = KC.phase (χ * t) * faceValue b fee u

structure Link (u v : StubSlip) (φ : Iso) (t : K) : Prop where
  left : p.Ticket u
  right : p.Ticket v
  tie : p.tied u v
  bar : Adjusts (b := b) u v t p.phase (p.ζ * b.mz)
  ray {r x} : p.Title r x → Adjusts (b := b) u v t
    (o.a.note p.c r x) (o.a.coin p.c r x)
  path : φ.pos u.1.2.2 = v.1.2.2 ∧ ∃ a, Dance b u.1.1 a φ
  jac : o.a.paneJac p.c v.2.2 = φ.m * o.a.paneJac p.c u.2.2
  seats {f} : Cabin o p.age f → ∀ (l) (χ),
    (∀ d z, f.seats (north d z) l = KC.phase (χ*z) • f.seats d l) →
    f.seats v.1 l = KC.phase (χ*t) • φ.mat (f.seats u.1 l)

structure Crossing (d d' : PixelSite) (φ : Iso) (t : K) : Prop where
  iff_reaches : p.Reaches d ↔ p.Reaches d'
  link : p.Reaches d → ∃ u v : StubSlip, u.1 = d ∧ v.1 = d' ∧ Link o p u v φ t

abbrev exposed (fee : K → KV 4 → K) (l : Label b.page) (u : StubSlip) :=
  (screen o p.age).dye u.1 l * faceValue b fee u

structure Stride (u : K → StubSlip) : Prop where
  here ⦃t⦄ : t ∈ delta → p.Ticket (u t)
  path : zoom o p.age (fun t => (u t).1)
  arc : Arc (fun t => (u t).2.2)
  width ⦃t⦄ : t ∈ delta → (u t).2.2 ∈ box (Atlas.paneWidth b) (u 0).2.2
  walk : (b.checks p.width).walk (fun t => p.table (u t))
  bar : Arc (fun t => exposed o p p.phase 0 (u t))
  ray {r x} : p.Title r x → Arc (fun t => exposed o p
    (p.phaseTT r x) (p.stem r x).word (u t))

structure Counter : Prop extends Pin o p where
  unit {d l} : Spot o p.age d l →
    conj ((screen o p.age).dye d l) * (screen o p.age).dye d l = 1
  deck {u v} : p.Ticket u → p.Ticket v → u.1 = v.1 → Link o p u v .ident 0
  loop (a θ X z) : CartInt z → Crossing o p (a, θ, X) (a, θ + z, X) .ident 0
  move {d a φ} : Dance b d.1 a φ → Crossing o p d (partner a φ d) φ 0
  wind (d t) : Crossing o p d (north d t) .ident t
  span {u v} : p.Ticket u → p.Ticket v → p.tied u v → ∃ φ t, Link o p u v φ t
  forward {d t} : zoom o p.age d → t ∈ delta → p.Reaches (d t) →
    ∃ u : K → StubSlip, (∀ s, (u s).1 = d s) ∧ Stride o p u
  back {z t} : (b.checks p.width).walk z → t ∈ delta → p.Wax (z t) →
    ∃ u, Set.EqOn (fun s => p.table (u s)) z delta ∧ Stride o p u

section
variable {σ R : Type} [Reps σ R] (p : σ → Pod o.toJar)

/-- Lift probe: connects seats to booth coordinates. -/
structure Pass {D S : Type} [Reps D S] (U : Set D) (s : D → σ)
    (u : D → StubSlip) (z : D → Booth) : Prop where
  slot : LiftsOn s U
  slip : LiftsOn u U
  booth : LiftsOn z U
  here ⦃i⦄ : i ∈ U → (p (s i)).Reaches (u i).1 ∨ (p (s i)).Wax (z i) →
    (p (s i)).Ticket (u i) ∧ (p (s i)).table (u i) = z i

structure Gateway : Prop where
  seat (f : σ → PixelSite → KM) :
    (∀ s d, f s d ≠ 0 → (p s).Reaches d) →
    (∀ {D S : Type} [Reps D S] {U : Set D} {s u z}, Pass o p U s u z →
      LiftsOn (fun i => f (s i) (u i).1) U) →
    Lifts (Function.uncurry f)
  booth {A T : Type} [Zero A] [Reps A T] (f : σ → Booth → A) :
    (∀ s z, f s z ≠ 0 → (p s).Wax z) →
    (∀ {D S : Type} [Reps D S] {U : Set D} {s u z}, Pass o p U s u z →
      LiftsOn (fun i => f (s i) (z i)) U) →
    Lifts (Function.uncurry f)

end

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A]

/-- A frame at a ticket. It converts profile values to TT values. -/
structure Framed (E : Envelope b.page A) (P : A → Prop) (χ : K) (u : StubSlip) : Prop where
  spot : Spot o p.age u.1 E.key
  tone : coin o u.1.2.2 E.key.1 + p.ζ*b.mz = χ
  cancel (a) : E.mount.unpack u.2.2 (E.mount.pack u.2.2 a) = a
  proj (v) : E.mount.pack u.2.2 (E.mount.unpack u.2.2 v) = fig o false u.1.2.2 E.key.1 v
  symm {a} : P a → (E.mount.pack u.2.2 a).IsSymm
  good {v} : Matrix.IsSymm v → P (E.mount.unpack u.2.2 v)
  price {a q} : Price q a → Price (q - 100*o.wide) (E.mount.pack u.2.2 a)
  cost {v q} : Price q v → Price (q - 100*o.wide) (E.mount.unpack u.2.2 v)

structure Coder (E : Envelope b.page A) (P : A → Prop) (χ : K) : Prop extends Counter o p where
  clasp : ClaspKey o p.age
  zero : P 0
  int : CartInt E.key
  ret : channel E.key.1 ∈ Kin.ret
  frame {u} : p.Ticket u → Framed o p E P χ u
  link {u v φ t} : Link o p u v φ t →
    Adjusts (b := b) u v t E.fee χ ∧
    (∀ a, E.mount.pack v.2.2 a = φ.mat (E.mount.pack u.2.2 a)) ∧
    (∀ a, E.mount.unpack v.2.2 (φ.mat a) = E.mount.unpack u.2.2 a)
  stride {u} : Stride o p u →
    Arc (fun t => exposed o p E.fee E.key (u t)) ∧
    (∀ ⦃f⦄, Arc f → Arc (fun t => E.mount.pack (u t).2.2 (f t))) ∧
    (∀ ⦃f⦄, Arc f → Arc (fun t => E.mount.unpack (u t).2.2 (f t)))

variable {S : Type} [Reps A S]

structure Bank {σ R : Type} [Reps σ R] (p : σ → Pod o.toJar)
    (E : σ → Envelope b.page A) (P : A → Prop) (χ : σ → K) : Prop where
  coder (s) : Coder o (p s) (E s) P (χ s)
  gate : Gateway o p
  key : Lifts (fun s => (E s).key)
  lifts {D T : Type} [Reps D T] {U : Set D} {s : D → σ} {u} :
    LiftsOn s U → LiftsOn u U → (∀ i ∈ U, (p (s i)).Ticket (u i)) →
    LiftsOn (fun i => faceValue b (E (s i)).fee (u i)) U ∧
    (∀ ⦃f⦄, LiftsOn f U → LiftsOn (fun i => (E (s i)).mount.pack (u i).2.2 (f i)) U) ∧
    (∀ ⦃f⦄, LiftsOn f U → LiftsOn (fun i => (E (s i)).mount.unpack (u i).2.2 (f i)) U)

variable {o p}

omit [Request] [Design] [Forecast] [Size] [Place.Socket] in section

theorem phase_price (a : K) {q} {v : KM} (hv : Price q v) : Price q (KC.phase a • v) :=
  fun i j => zero_add q ▸ (Price.phase _).mul (hv i j)

open scoped ComplexConjugate in
theorem phase_cancel (a : K) : conj (KC.phase a) * KC.phase a = 1 := by
  rw [KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

end

open scoped ComplexConjugate

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Envelope.charge
    (E : Envelope b.page A) (u : StubSlip) (a : A) : KM :=
  faceValue b E.fee u • E.mount.pack u.2.2 a

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Envelope.exchange
    (E : Envelope b.page A) (u : StubSlip) (v : KM) : A :=
  E.mount.unpack u.2.2 (conj (faceValue b E.fee u) • v)

namespace Coder

variable {χ} {P : A → Prop} {E} (C : Coder o p E P χ) {u : StubSlip}
include C

theorem cancel (h : p.Ticket u) (a) : E.exchange u (E.charge u a) = a := by
  rw [Envelope.exchange, Envelope.charge, smul_smul, phase_cancel, one_smul,
    (C.frame h).cancel]

theorem proj (h : p.Ticket u) (v) :
    E.charge u (E.exchange u v) = fig o false u.1.2.2 E.key.1 v := by
  rw [Envelope.charge, Envelope.exchange, (C.frame h).proj, (linear_fig ..).map_smul,
    smul_smul, mul_comm, phase_cancel, one_smul]

theorem price (h : p.Ticket u) {a q} (hp : Price q a) :
    Price (q - 100*o.wide) (E.charge u a) :=
  phase_price _ ((C.frame h).price hp)

theorem cost (h : p.Ticket u) {v q} (hp : Price q v) :
    Price (q - 100*o.wide) (E.exchange u v) := by
  rw [Envelope.exchange, faceValue, KC.conj_phase]
  exact (C.frame h).cost (phase_price _ hp)

theorem transport {v φ t} (h : Link o p u v φ t) (a) :
    E.charge v a = KC.phase (χ*t) • φ.mat (E.charge u a) := by
  rw [Envelope.charge, Envelope.charge, (C.link h).1, (C.link h).2.1, Iso.mat_smul,
    smul_smul]

theorem transport_back {v φ t} (h : Link o p u v φ t) (a) :
    E.exchange v (KC.phase (χ*t) • φ.mat a) = E.exchange u a := by
  rw [Envelope.exchange, (C.link h).1, map_mul, smul_smul, mul_right_comm, phase_cancel,
    one_mul, ← Iso.mat_smul, (C.link h).2.2, Envelope.exchange]

section
variable {f : Booth → A} (hf : p.Ready f)
include hf

theorem slot (h : p.Ticket u) :
    E.slots o p f u.1 E.key = E.charge u (f (p.table u)) := by
  have r : p.Reaches u.1 := ⟨_, _, h⟩
  let v : StubSlip := (u.1, r.choose, r.choose_spec.choose)
  have hv : p.Ticket v := r.choose_spec.choose_spec
  rw [Envelope.slots, ite_eq_left rfl, dite_eq_left r]
  change E.charge v (f (p.table v)) = _
  have l := C.deck h hv rfl
  rw [← hf.tie l.tie, C.transport l]
  simp

omit C hf [Place.Socket] [Prices A] [Arcs A] [AddCommGroup A] in
theorem supp {d l} (hn : E.slots o p f d l ≠ 0) :
    l = E.key ∧ p.Reaches d := by
  rw [Envelope.slots] at hn
  split at hn
  · split at hn
    · exact ⟨‹_›, ‹_›⟩
    · contradiction
  · contradiction

theorem shift {d d' φ t} (h : Crossing o p d d' φ t) (l) :
    E.slots o p f d' l = KC.phase (χ*t) • φ.mat (E.slots o p f d l) := by
  by_cases e : l = E.key ∧ p.Reaches d
  · obtain ⟨rfl, h₁⟩ := e
    obtain ⟨u, v, rfl, rfl, k⟩ := h.link h₁
    rw [C.slot hf k.left, C.slot hf k.right, C.transport k, hf.tie k.tie]
  have h₁ := not_ne_iff.mp (mt (supp (f := f)) e)
  rw [h₁, Iso.mat_zero, smul_zero]
  rw [h.iff_reaches] at e
  exact not_ne_iff.mp (mt supp e)

theorem berth (hg : ∀ z, P (f z))
    (hl : LiftsOn (Function.uncurry (E.slots o p f)) {z | CartInt z.2}) :
    Berth o p.age (E.slots o p f) where
  lift := hl
  spot _ hn := by
    obtain ⟨rfl, ξ, k, hu⟩ := supp hn
    exact (C.frame (u := (_, ξ, k)) hu).spot
  symm {l} _ d := by
    by_cases hn : E.slots o p f d l = 0
    · rw [hn]; exact Matrix.isSymm_zero
    obtain ⟨rfl, ξ, k, hu⟩ := supp hn
    have h : p.Ticket (d, ξ, k) := hu
    exact (C.slot hf h).symm ▸ ((C.frame h).symm (hg _)).smul _
  loop _ a X θ z hz := by simpa using C.shift hf (C.loop a θ X z hz) _
  move {_} _ {_ _ _} hd := by simpa using C.shift hf (C.move hd) _
  air {l} _ {d} hz := by
    by_cases hn : ∃ t ∈ delta, E.slots o p f (d t) l ≠ 0
    · obtain ⟨t, ht, h⟩ := hn
      obtain ⟨rfl, r⟩ := supp h
      obtain ⟨v, hv, s⟩ := C.forward hz ht r
      refine (arcScalar (C.stride s).1 ((C.stride s).2.1 (hf.arc s.walk))).congr fun i hi => ?_
      rw [← hv i, C.slot hf (s.here hi), Envelope.charge, smul_smul]
    · push Not at hn
      exact (Arc.const 0).congr fun t ht => by rw [hn t ht, smul_zero]

variable [FourierTheory]
variable (hb : Berth o p.age (E.slots o p f))
include hb

omit C hf hb [Prices A] [Arcs A] [FourierTheory] in
theorem booth (f) {z} (hz : p.Wax z) :
    E.pull o p f z = E.exchange (p.test z) (f.seats (p.test z).1 E.key) := by
  rw [Envelope.pull, ite_eq_left hz, Envelope.exchange, faceValue, KC.conj_phase]

theorem liftback : E.pull o p (E.push o p f) = f := by
  funext z
  by_cases hz : p.Wax z
  · obtain ⟨h, h'⟩ := C.test hz
    rw [booth _ hz, Envelope.push, hb.read C.clasp.toBoarding _ C.int,
      C.slot hf (u := p.test z) h, C.cancel h, Pod.table, h']
  rw [Envelope.pull, ite_eq_right hz, hf.out hz]

theorem cover [Wire] [ArcTheory] : Packs o p E.key (E.push o p f) := by
  have hh : Cabin o p.age (E.push o p f) := hb.cabin C.clasp.toBoarding
  have he (d) {l} (hl : CartInt l) :
      (E.push o p f).seats d l = E.slots o p f d l :=
    hb.read C.clasp.toBoarding _ hl
  refine ⟨hh, ?_, ?_, fun hl hn => supp ((he _ hl) ▸ hn)⟩
  · change develop o false (E.push o p f) = _
    refine ((C.clasp.berth false hh.berth).cabin C.clasp.toBoarding).seat_ext hh ?_
    intro d l hl
    refine (C.clasp.view false hh d hl).trans ?_
    rw [he d hl]
    by_cases hn : E.slots o p f d l = 0
    · rw [hn, fig_zero]
    obtain ⟨rfl, ξ, k, h⟩ := supp hn
    have h : p.Ticket (d, ξ, k) := h
    change fig o false (d, ξ, k).1.2.2 _ (E.slots o p f (d, ξ, k).1 _) = _
    rw [← C.proj h, C.slot hf h, C.cancel h]
  · intro l hl _ d t
    rw [he _ hl, he _ hl, C.shift hf (C.wind d t)]
    by_cases hn : E.slots o p f d l = 0
    · rw [hn, Iso.mat_zero, smul_zero, smul_zero]
    obtain ⟨rfl, ξ, k, h⟩ := supp hn
    rw [← (C.frame (u := (d, ξ, k)) h).tone]
    simp

theorem cost_push [Wire] [ArcTheory] [ClockTheory] [IntegrationTheory]
    {q} (hp : Price q f) : Price (q - handle o) (E.push o p f) := by
  intro a z
  refine (C.clasp.here (C.cover hf hb).cabin z.2 (q - 100*o.wide) ?_ a z.1).mono
    (by unfold handle; linarith only [C.clasp.wide])
  intro v θ l hl
  rw [Envelope.push, hb.read C.clasp.toBoarding _ hl]
  by_cases hn : E.slots o p f (v, θ, z.2) l = 0
  · rw [hn]; exact Price.zero
  obtain ⟨rfl, ξ, k, h⟩ := supp hn
  have h : p.Ticket ((v, θ, z.2), ξ, k) := h
  exact (C.slot hf h).symm ▸ C.price h (hp _)

end

section
variable {f} (hf : Packs o p E.key f)
include hf

theorem tone (d t) :
    f.seats (north d t) E.key = KC.phase (χ*t) • f.seats d E.key := by
  rw [hf.tone C.int C.ret]
  by_cases hn : f.seats d E.key = 0
  · rw [hn, smul_zero, smul_zero]
  obtain ⟨_, ξ, k, h⟩ := hf.supp C.int hn
  rw [← (C.frame (u := (d, ξ, k)) h).tone]

theorem same {v} (hu : p.Ticket u) (hv : p.Ticket v) (ht : p.tied u v) :
    E.exchange u (f.seats u.1 E.key) = E.exchange v (f.seats v.1 E.key) := by
  obtain ⟨φ, t, l⟩ := C.span hu hv ht
  rw [l.seats hf.cabin _ _ (C.tone hf), C.transport_back l]

theorem restore (hu : p.Ticket u) :
    E.pull o p f (p.table u) = E.exchange u (f.seats u.1 E.key) := by
  have hz : p.Wax (p.table u) := hu.wax
  rw [booth _ hz]
  obtain ⟨h, h'⟩ := C.test hz
  exact C.same hf h hu (by rw [Pod.tied, Pod.table, h']; exact Elastic.Tests.self ..)

theorem pack [Wire] [FourierTheory] (hu : p.Ticket u) :
    f.seats u.1 E.key = E.charge u (E.pull o p f (p.table u)) := by
  rw [C.restore hf hu, C.proj hu, ← C.clasp.view false hf.cabin _ C.int]
  exact congrArg (fun g => Packet.seats g u.1 E.key) hf.tt.symm

theorem good (z) : P (E.pull o p f z) := by
  by_cases h : p.Wax z
  · rw [booth _ h]
    exact (C.frame (u := p.test z) (C.test h).1).good ((hf.cabin.seats_symm ..).smul _)
  · rw [Envelope.pull, ite_eq_right h]
    exact C.zero

omit C hf [Prices A] [Arcs A] in
theorem out {z} (hz : ¬ p.Wax z) : E.pull o p f z = 0 := by rw [Envelope.pull, ite_eq_right hz]

theorem cost_pull [Module K A] [Cart A] [FourierTheory] {q} (hp : Price q f) :
    Price (q - handle o) (E.pull o p f) := by
  intro z
  by_cases hz : p.Wax z
  · rw [booth _ hz]
    exact (C.cost (C.test hz).1 (hf.cabin.here_seat (fun _ _ => hp _ _) _ _ _)).mono
      (by unfold handle; linarith only [C.clasp.wide])
  rw [out hz]
  exact Price.zero

def invert : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' r x := by simp [KC.smul_def]

theorem ready [Module K A] [Cart A] (hl : Lifts (E.pull o p f)) :
    p.Ready (E.pull o p f) where
  lift := hl
  arc {z} hz := by
    by_cases hw : ∃ t ∈ delta, p.Wax (z t)
    · obtain ⟨t, ht, hw⟩ := hw
      obtain ⟨u, hu, s⟩ := C.back hz ht hw
      obtain ⟨a, _, g⟩ := C.stride s
      refine (g (arcScalar (a.linear invert) (hf.cabin.air C.int s.path))).congr fun i hi => ?_
      dsimp only
      rw [← hu hi, C.restore hf (s.here hi), smul_smul, Envelope.exchange, exposed]
      change E.mount.unpack _ ((conj (_ * _) * _) • _) = _
      rw [map_mul, mul_right_comm, C.unit (C.frame (s.here hi)).spot, one_mul]
    · push Not at hw
      exact (Arc.const 0).congr fun t ht => (out (hw t ht)).symm
  tie {z z'} h := by
    have e : z.1 = z'.1 := h.1
    have wax : p.Wax z ↔ p.Wax z' := by rw [Pod.Wax, Pod.Wax, Atlas.Wax, Atlas.Wax, e]
    by_cases hz : p.Wax z
    · have hz' := wax.mp hz
      rw [booth _ hz, booth _ hz']
      apply C.same hf (C.test hz).1 (C.test hz').1
      rwa [Pod.tied, Pod.table, Pod.table, (C.test hz).2, (C.test hz').2]
    · rw [out hz, out (mt wax.mpr hz)]
  supp hn := not_not.mp fun h => hn (out h)

theorem roundtrip [Wire] [FourierTheory] : E.push o p (E.pull o p f) = f := by
  suffices h : ∀ d l, CartInt l → E.slots o p (E.pull o p f) d l = f.seats d l by
    refine Eq.trans ?_ hf.cabin.publish_seats
    funext a z
    exact congrFun (synthZ_congr (h _)) _
  intro d l hl
  rw [Envelope.slots]
  split
  · subst l
    split
    · rename_i r
      exact (C.pack hf (u := (d, _, _)) r.choose_spec.choose_spec).symm
    · rename_i r
      exact (not_ne_iff.mp fun hn => r (hf.supp hl hn).2).symm
  · rename_i r
    exact (not_ne_iff.mp fun hn => r (hf.supp hl hn).1).symm

end

end Coder

variable [Module K A] [Cart A] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

namespace Bank

variable {σ R : Type} [Reps σ R] {p : σ → Pod o.toJar} {P : A → Prop} {E χ}
  (C : Bank o p E P χ)
include C

section
variable {f : σ → Booth → A} (hf : ∀ s, (p s).Ready (f s))
  (hl : Lifts (Function.uncurry f))
include hf hl

theorem slot : Lifts (Function.uncurry fun s d => (E s).slots o (p s) (f s) d (E s).key) := by
  apply C.gate.seat
  · exact fun _ _ hn => (Coder.supp hn).2
  intro D T _ U s u z h
  have g : LiftsOn (fun i => f (s i) (z i)) U := (h.slot.pair h.booth).post hl
  apply lifts_dark g
  · intro q
    refine ⟨q + 100*o.wide, fun i hi hp => ?_⟩
    by_cases hn : (E (s i)).slots o (p (s i)) (f (s i)) (u i).1 (E (s i)).key = 0
    · rw [hn]; exact Price.zero
    obtain ⟨t, ht⟩ := h.here hi (.inl (Coder.supp hn).2)
    rw [(C.coder _).slot (hf _) t, ht]
    exact add_sub_cancel_right q (100*o.wide) ▸ (C.coder _).price t hp
  have inc : {i | i ∈ U ∧ f (s i) (z i) ≠ 0} ⊆ U := fun _ hi => hi.1
  have tk (i) (hi : i ∈ U ∧ f (s i) (z i) ≠ 0) :=
    h.here hi.1 (.inr ((hf _).supp hi.2))
  obtain ⟨a, q, _⟩ := C.lifts (h.slot.mono inc) (h.slip.mono inc) fun i hi => (tk i hi).1
  refine (liftsOn_kc_smul a (q (g.mono inc))).congr fun i hi => ?_
  dsimp only
  rw [(C.coder _).slot (hf _) (tk i hi).1, (tk i hi).2, Envelope.charge]

theorem slots : LiftsSeats (fun s => (E s).slots o (p s) (f s)) := by
  have sel : LiftsOn (fun z : σ × PixelSite × Label b.page => z.2.2 = (E z.1).key)
      (Set.univ ×ˢ {z | CartInt z.2}) :=
    LiftsOn.id.snd.snd.eq_cartInt (LiftsOn.id.fst.post C.key) (fun _ h => h.2)
      fun _ _ => (C.coder _).int
  refine (sel.if_then_else ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post
    (C.slot hf hl)) (.const 0)).congr ?_
  rintro ⟨s, d, l⟩ -
  dsimp only [Function.uncurry]
  split
  · subst l; rfl
  · rename_i h
    exact (not_ne_iff.mp fun hn => h (Coder.supp hn).1).symm

theorem berth (hg : ∀ s z, P (f s z)) (s) :
    Berth o (p s).age ((E s).slots o (p s) (f s)) :=
  (C.coder s).berth (hf _) (hg _) ((C.slots hf hl).at s)

theorem push [FourierTheory] (hg : ∀ s z, P (f s z)) :
    LiftsPacket (fun s => (E s).push o (p s) (f s)) :=
  (liftsOn_printFilm_joint (s := fun s => (E s).slots o (p s) (f s))
    (C.slots hf hl) (fun s _ _ _ =>
    ((C.berth hf hl hg s).tray (C.coder s).clasp.toBoarding).price)).mono
      fun _ _ => ⟨trivial, trivial⟩

end

theorem pull [FourierTheory] {f} (hf : ∀ s, Packs o (p s) (E s).key (f s)) (hl : LiftsPacket f) :
    Lifts (Function.uncurry fun s => (E s).pull o (p s) (f s)) := by
  apply C.gate.booth
  · exact fun _ _ hn => not_not.mp fun h => hn (Coder.out h)
  intro D T _ U s u z h
  have g : LiftsOn (fun i => (f (s i)).seats (u i).1 (E (s i)).key) U :=
    hl.slots.comp (h.slot.pair (h.slip.fst.pair (h.slot.post C.key)))
      fun _ _ => ⟨trivial, (C.coder _).int⟩
  apply lifts_dark g
  · intro q
    refine ⟨q + 100*o.wide, fun i hi hp => ?_⟩
    by_cases hw : (p (s i)).Wax (z i)
    · obtain ⟨t, ht⟩ := h.here hi (.inr hw)
      rw [← ht, (C.coder _).restore (hf _) t]
      exact add_sub_cancel_right q (100*o.wide) ▸ (C.coder _).cost t hp
    rw [Coder.out hw]; exact Price.zero
  let V := {i | i ∈ U ∧ (f (s i)).seats (u i).1 (E (s i)).key ≠ 0}
  have inc : V ⊆ U := fun _ hi => hi.1
  have tk (i) (hi : i ∈ V) := h.here hi.1 (.inl ((hf _).supp (C.coder _).int hi.2).2)
  obtain ⟨a, _, q⟩ := C.lifts (h.slot.mono inc) (h.slip.mono inc) fun i hi => (tk i hi).1
  refine (q (liftsOn_kc_smul a.conj (g.mono inc))).congr fun i hi => ?_
  dsimp only
  rw [← (tk i hi).2, (C.coder _).restore (hf _) (tk i hi).1, Envelope.exchange]

end Bank

abbrev Deposit (o : Office b) (p : Pod o.toJar) (E : Envelope b.page A)
    (P : A → Prop) (χ : K) :=
  Bank o (fun _ : Unit => p) (fun _ => E) P (fun _ => χ)

namespace Deposit
variable {E χ} {P : A → Prop} (C : Deposit o p E P χ)
include C

theorem berth {f} (hf : p.Ready f) (hg : ∀ z, P (f z)) :
    Berth o p.age (E.slots o p f) :=
  Bank.berth C (fun _ => hf) (LiftsOn.id.snd.post hf.lift) (fun _ => hg) ()

theorem ready [FourierTheory] {f} (hf : Packs o p E.key f) :
    p.Ready (E.pull o p f) :=
  (C.coder ()).ready hf (.post (p := Function.uncurry fun _ : Unit => E.pull o p f)
    (.pair (.const ()) .id) (C.pull (fun _ => hf) (LiftsOn.id.snd.post hf.cabin.lifts)))

end Deposit

/-! ## Base and ray frames -/

structure Row (o : Office b) (p : Pod o.toJar) (r : Ray b.page) (x : Chit b.page K) : Prop where
  title : p.Title r x
  int : CartInt (p.stem r x).word
  ray : channel (p.stem r x).code = .ray r
  spot {d} : p.Reaches d → Spot o p.age d (p.stem r x).word
  coin {d} : p.Reaches d →
    Kiln.coin o d.2.2 (p.stem r x).code = o.a.coin p.c r x
  neg : (p.stem r (-x)).word = -(p.stem r x).word

structure Hall (o : Office b) : Prop where
  hd : 0 ≤ b.d
  hw : 100*b.w ≤ b.d
  wide : b.d ≤ o.wide
  pane : o.a.Pane
  clasp {n : Node b.page} : 0 < n.date.val → ClaspKey o (Age.wage n.date.val true)
  counter {p : Pod o.toJar} : p.Right → Counter o p
  row {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x → Row o p r x
  base {p : Pod o.toJar} : p.Right → ∀ {d}, p.Reaches d → Spot o p.age d 0
  gate {σ R : Type} [Reps σ R] {p n} : Coil o (σ := σ) n p → Gateway o p
  liftWord {σ R : Type} [Reps σ R] {p n} : Coil o (σ := σ) n p →
    ∀ {x}, Lifts x → ∀ r, Lifts (fun s => ((p s).stem r (x s)).word)
  lifts {σ R D T : Type} [Reps σ R] [Reps D T] {p n} : Coil o (σ := σ) n p →
    ∀ {U : Set D} {s u}, LiftsOn s U → LiftsOn u U → (∀ i ∈ U, (p (s i)).Ticket (u i)) →
    LiftsOn (fun i => faceValue b (p (s i)).phase (u i)) U ∧
      ∀ {x}, Lifts x → ∀ r, LiftsOn (fun i => faceValue b
        ((p (s i)).phaseTT r (x (s i))) (u i)) U

omit [Size] [Socket] in
theorem baseChannel : channel (0 : Code m K) = .base := ite_eq_left rfl

namespace Hall
variable (H : Hall o)
include H

theorem plain (hp : p.Right) (k : Form) :
    Coder o p (baseEnvelope o p k) Matrix.IsSymm (p.ζ*b.mz) where
  toCounter := H.counter hp
  clasp := H.clasp hp.pos
  zero := Matrix.isSymm_zero
  int := CartInt.zero
  ret := Or.inl baseChannel
  frame {u} h := {
    spot := H.base hp ⟨_, _, h⟩
    tone := by
      change coin o _ 0 + _ = _
      rw [coin, baseChannel]
      exact zero_add _
    cancel v := (k.inverse H.pane h.win v).1
    proj v := by
      change _ = fig o _ _ 0 v
      rw [fig, baseChannel]
      exact (k.inverse H.pane h.win v).2
    symm h := (k.symm _ _ _ h).2
    good h := (k.symm _ _ _ h).1
    price q := (k.expense H.pane h.win H.hd H.hw H.wide q).2
    cost q := (k.expense H.pane h.win H.hd H.hw H.wide q).1
  }
  link h := ⟨h.bar, fun _ => (k.rotation _ h.jac _).2, fun _ => (k.rotation _ h.jac _).1⟩
  stride s :=
    have w := (s.here zero_mem_delta).win
    ⟨s.bar, fun _ hf => (k.analytic H.pane w s.arc s.width hf).2,
      fun _ hf => (k.analytic H.pane w s.arc s.width hf).1⟩

section
variable (hp : p.Right) {r x} (row : Row o p r x)
include hp row

omit [Socket] H hp row in
theorem shot {u : StubSlip} (h : p.Ticket u) :
    (rayEnvelope o p r x).mount.pack u.2.2 = (px o u.1 (p.stem r x).word).emit ∧
    (rayEnvelope o p r x).mount.unpack u.2.2 =
      capture (px o u.1 (p.stem r x).word) false := by
  rw [px, ← h.pos]
  exact ⟨rfl, rfl⟩

omit [Socket] H hp in
theorem glint {u} (h : p.Ticket u) : Glint o p.age u.1 (p.stem r x).word :=
  ⟨row.spot ⟨_, _, h⟩, _, row.ray.symm⟩

theorem flash {u} (h : p.Ticket u) : Flash o u.1 (p.stem r x).word :=
  (H.clasp hp.pos).ray (glint row h)

omit [Socket] H hp in
theorem tone {d} (h : p.Reaches d) : coin o d.2.2 (p.stem r x).word.1 + p.ζ*b.mz =
    p.ζ*b.mz + o.a.coin p.c r x := by
  rw [add_comm, ← row.coin h]; rfl

theorem pair {u} (h : p.Ticket u) :
    Framed o p (rayEnvelope o p r x) (fun _ => True) (p.ζ*b.mz + o.a.coin p.c r x) u where
  spot := (glint row h).1
  tone := tone row ⟨_, _, h⟩
  cancel _ := by rw [(shot h).2, (shot h).1]; exact (H.flash hp row h).label _
  proj _ := by rw [(shot h).1, (shot h).2]; exact (fig_eq _ _ _ (glint row h).2 _).symm
  symm _ := by rw [(shot h).1]; exact (H.flash hp row h).symm _
  good _ := trivial
  price q := by rw [(shot h).1]; exact (H.flash hp row h).emit q
  cost q := by rw [(shot h).2]; exact (H.flash hp row h).grab false q

theorem color :
    Coder o p (rayEnvelope o p r x) (fun _ => True) (p.ζ*b.mz + o.a.coin p.c r x) where
  toCounter := H.counter hp
  clasp := H.clasp hp.pos
  zero := trivial
  int := row.int
  ret := Or.inr ⟨_, row.ray.symm⟩
  frame := H.pair hp row
  link {u v φ t} l := by
    constructor
    · have f w : faceValue b (rayEnvelope o p r x).fee w =
          faceValue b p.phase w * faceValue b (o.a.note p.c r x) w :=
        KC.phase_add _ _
      rw [Adjusts, f, f, l.bar, l.ray row.title, add_mul, KC.phase_add]
      ring
    · obtain ⟨e, a, d⟩ := l.path
      have t := H.flash hp row l.left
      have eq : px o v.1 (p.stem r x).word = px o (partner a φ u.1) (p.stem r x).word := by
        rw [px, ← e]; rfl
      simp only [(shot (r := r) (x := x) l.right).1, (shot (r := r) (x := x) l.right).2,
        (shot (r := r) (x := x) l.left).1, (shot (r := r) (x := x) l.left).2, eq]
      exact ⟨t.turn_emit d, t.turn_grab d false⟩
  stride s := by
    obtain ⟨f, g⟩ := (H.clasp hp.pos).arc s.path zero_mem_delta (glint row (s.here zero_mem_delta))
    refine ⟨s.ray row.title, fun _ h => (f h).congr ?_, fun _ h => (g false h).congr ?_⟩
    · exact fun _ ht => congrFun (shot (s.here ht)).1.symm _
    · exact fun _ ht => congrFun (shot (s.here ht)).2.symm _

end

section
variable {σ R : Type} [Reps σ R] {p : σ → Pod o.toJar} {n}
  (hp : Coil o n p)
include hp

theorem white (k : Form) :
    Bank o p (fun s => baseEnvelope o (p s) k) Matrix.IsSymm (fun s => (p s).ζ*b.mz) where
  coder s := H.plain (hp.right s) k
  gate := H.gate hp
  key := .const _
  lifts hs hu ht :=
    ⟨(H.lifts hp hs hu ht).1,
      fun _ hf => (k.lift H.pane (hs.post hp.cell) hu.snd.snd (fun _ h => (ht _ h).win) hf).2,
      fun _ hf => (k.lift H.pane (hs.post hp.cell) hu.snd.snd (fun _ h => (ht _ h).win) hf).1⟩

theorem blue {r x} (hr : ∀ s, (p s).Title r (x s)) (hx : Lifts x) :
    Bank o p (fun s => rayEnvelope o (p s) r (x s)) (fun _ => True)
      (fun s => (p s).ζ*b.mz + o.a.coin (p s).c r (x s)) where
  coder s := H.color (hp.right s) (H.row (hp.right s) (hr s))
  gate := H.gate hp
  key := H.liftWord hp hx r
  lifts {D T _ U s u} hs hu ht := by
    refine ⟨(H.lifts hp hs hu ht).2 hx r, ?_⟩
    rcases isEmpty_or_nonempty D with hem|⟨⟨i⟩⟩
    · exact ⟨fun _ _ => (.congr (.const 0) fun i => isEmptyElim i),
        fun _ _ => (.congr (.const 0) fun i => isEmptyElim i)⟩
    have v := H.clasp (hp.right (s i)).pos
    have g j (hj : j ∈ U) := glint (H.row (hp.right _) (hr _)) (ht _ hj)
    obtain ⟨f, k⟩ := v.lift hu.fst (hs.post (H.liftWord hp hx r)) fun j hj => by
      rw [hp.node (s i), ← hp.node (s j)]
      exact g _ hj
    exact ⟨fun _ h => (f h).congr fun _ hj => congrFun (shot (ht _ hj)).1.symm _,
      fun _ h => (k false h).congr fun _ hj => congrFun (shot (ht _ hj)).2.symm _⟩

theorem loops [FourierTheory] : Looped o p where
  read_lift hf hl k := (H.white hp k).pull hf hl
  roll_lift hf hg hl k := (H.white hp k).push hf hl hg
  readTT_lift hr hx := (H.blue hp hr hx).pull
  rollTT_lift hr hx := fun hf hl => (H.blue hp hr hx).push hf hl (fun _ _ => trivial)

end

omit [Socket] H in
theorem coil (hp : p.Right) : Coil o p.n (fun _ : Unit => p) :=
  ⟨.const _, .const _, fun _ => rfl, fun _ => hp⟩

omit H [Socket] in
theorem bar_turn (p : Pod o.toJar) (ξ k) : p.turn.phase ξ k = -p.phase ξ k := by
  simp [Pod.phase, Pod.turn, Atlas.bar, Touch.Chart.frequency]

omit H [Socket] in
theorem fee_turn (p : Pod o.toJar) (r x ξ k) :
    p.turn.phaseTT r (-x) ξ k = -p.phaseTT r x ξ k := by
  rw [Pod.phaseTT, Pod.phaseTT, bar_turn, neg_add, Atlas.note, neg_dotProduct]
  rfl

omit H in
theorem white_flip (p : Pod o.toJar) (k) (f) :
    read o p.turn k (companion f) = fun z => (read o p k f z).map star := by
  funext z
  rw [← frost_eq, read, read]
  by_cases hz : p.Wax z
  · rw [Coder.booth _ (show p.turn.Wax z from hz), Coder.booth _ hz]
    let u := p.test z
    change k.toGlass o.a p.c u.2.2
      (conj (faceValue b p.turn.phase u) • (companion f).seats u.1 0) =
      frost (k.toGlass o.a p.c u.2.2 (conj (faceValue b p.phase u) • f.seats u.1 0))
    rw [← Form.frost_to, frost_smul, companion_seat, neg_zero, faceValue, bar_turn, ← KC.conj_phase]
  · rw [Coder.out (show ¬ p.turn.Wax z from hz), Coder.out hz, map_zero]

theorem blue_flip (hp : p.Right) {r x} (t : p.Title r x) (f) :
    readTT o p.turn r (-x) (companion f) = star (readTT o p r x f) := by
  funext z
  change _ = star (readTT o p r x f z)
  rw [readTT, readTT]
  by_cases hz : p.Wax z
  · let u := p.test z
    have hu : p.Ticket u := ((H.counter hp).test hz).1
    have hu' : p.turn.Ticket u := ⟨hu.beat, hu.pos, hu.win, hu.wax⟩
    have a := H.row hp t
    rw [Coder.booth _ (show p.turn.Wax z from hz), Coder.booth _ hz]
    change (rayEnvelope o p.turn r (-x)).mount.unpack u.2.2
      (conj (faceValue b (p.turn.phaseTT r (-x)) u) •
        (companion f).seats u.1 (p.turn.stem r (-x)).word) =
      star ((rayEnvelope o p r x).mount.unpack u.2.2
        (conj (faceValue b (p.phaseTT r x) u) • f.seats u.1 (p.stem r x).word))
    have e : (p.turn.stem r (-x)).word = -(p.stem r x).word := a.neg
    rw [(shot hu).2, (shot hu').2, e, companion_seat, neg_neg, ← (H.flash hp a hu).frost_grab,
      frost_smul, faceValue, fee_turn, ← KC.conj_phase]
  · rw [Coder.out (show ¬ p.turn.Wax z from hz), Coder.out hz, star_zero]

omit H in
theorem single {l f} (hf : Packs o p l f) (h : OnRay l) : keep Kin.core f = 0 := by
  funext a z
  unfold keep publish printFilm
  refine (congrFun (synthZ_congr ?_) _).trans (synthZ_zero _)
  intro l' hl
  dsimp only
  split
  · rename_i hm
    by_contra hn
    obtain ⟨rfl, _⟩ := hf.supp hl hn
    obtain ⟨_, r⟩ := h
    rw [← r] at hm
    cases hm
  · rfl

variable [Wire] [FourierTheory] [ArcTheory] [IntegrationTheory] [ClockTheory]

theorem box (hp : p.Right) (k) : Case o p k :=
  let h := H.plain hp k
  have g : Deposit o p (baseEnvelope o p k) Matrix.IsSymm (p.ζ*b.mz) :=
    H.white (coil hp) k
  { pin := h.toPin
    cover hf hg := h.cover hf (g.berth hf hg)
    open_pack hf := g.ready hf
    open_symm := fun hf => h.good hf
    reach_pack := fun hf _ _ _ hr => h.pack hf (u := (_, _, _)) hr
    reach := by
      intro f hf d ξ v hr
      have hu : p.Ticket (d, ξ, v) := hr
      have eqn : f.seats d 0 = KC.phase (p.phase ξ (b.fly d.1 v)) • k.fromGlass o.a p.c v
          (read o p k f (p.atBooth d.1 ξ v)) := h.pack hf hu
      rw [eqn, (linear_toGlass ..).map_smul, (k.inverse H.pane hr.win _).1]
    read_roll hf hg := h.liftback hf (g.berth hf hg)
    roll_read hf := h.roundtrip hf
    roll_price hf hg := h.cost_push hf (g.berth hf hg)
    read_price hf := h.cost_pull hf
    read_companion _ := white_flip .. }

theorem file (hp : p.Right) {r x} (t : p.Title r x) : File o p r x :=
  have a := H.row hp t
  have h := H.color hp a
  have g : Deposit o p (rayEnvelope o p r x) (fun _ => True) (p.ζ*b.mz + o.a.coin p.c r x) :=
    H.blue (coil hp) (fun _ => t) (.const _)
  { pin := h.toPin
    title := t
    cart := a.int
    channel := a.ray
    admissible hd := (a.spot hd).adm
    cover hf := h.cover hf (g.berth hf fun _ => trivial)
    open_pack hf := g.ready hf
    met hf := h.clasp.met_tt hf.cabin hf.tt (single hf ⟨_, a.ray.symm⟩)
    reach_pack := fun hf _ _ _ hr => h.pack hf (u := (_, _, _)) hr
    reach := by
      intro f hf d ξ v hr
      have hu : p.Ticket (d, ξ, v) := hr
      have ht := h.pack hf hu
      rw [Envelope.charge, (shot hu).1] at ht
      change (px o d (p.stem r x).word).label (f.seats (d, ξ, v).1 (rayEnvelope o p r x).key) = _
      rw [ht, (Pixel.linear_label _).map_smul]
      exact congrArg (_ • ·) ((H.flash hp a hu).label _)
    read_roll hf := h.liftback hf (g.berth hf fun _ => trivial)
    roll_read hf := h.roundtrip hf
    roll_price hf := h.cost_push hf (g.berth hf fun _ => trivial)
    read_price hf := h.cost_pull hf
    read_companion _ := H.blue_flip hp t _ }

end Hall

end ClaspDesk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
