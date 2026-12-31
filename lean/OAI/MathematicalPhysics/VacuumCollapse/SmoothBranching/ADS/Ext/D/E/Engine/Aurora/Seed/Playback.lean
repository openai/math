module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Cues
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed.Voice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraSlide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Pixel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.ArrayGauges

/-!
# Playing the launch

Finish the rendering construction of `Spark`, `Voice`, including
the calibration in Penrose windows.
The output (`casts`) answers the cast contract from `Aurora.Cues`
given the production kit.

* `broadcast`: full field synthesized from the partially transformed `raw`.
  We use the synthesis theory of `Array.Seat`.
* `Take`: work at an individual launch input (with a particular program).
* `Take.hear`: reading back a partial frequency gives exactly `raw`;
  important both to describe acquired data and to test regularity.
* `Pure`: a certificate in one window of secular TT activity only,
  obeying homogeneous rail propagation (after allowing for taper),
  stable under modal superposition.
* At each anchor `Take.pure_seat` establishes such purity, with lane
  signal (`Production.strip`) given by the individual packet.
  We also derive purity for the full modes.
* `Take.debut` is the launch theorem at this input.
* Finally we relate different inputs to assemble the rollout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Place T.Glide
open scoped Classical ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

open scoped Quick

/-! ## Stationarity

Do the comparison at fixed sky and angle. The motion in
Penrose coordinates preserves the arguments of the profile
(in particular the transverse labels).
Paying the Penrose carrier phase leaves a residual from unrolling
to pen coordinates; but the pen and cover offsets are preserved,
so this residual too is stationary.
-/

def residual (j : Jar b) (c : j.a.Cell) (y : Slate b.page K) (d : SeatPoint)
    (q : KV 4) :=
  j.a.theme c y (j.beat d) (j.booth c d q) - j.a.tel c y q

def keepsake (j : Jar b) (F : Kick j.a) (k : Stem j.a) (d : SeatPoint)
    (q : KV 4) :=
  KC.phase (residual j k.c k.page d q) •
    F k (mark j.a k.c k.r (j.beat d) (j.booth k.c d q) (d.1 2))

lemma move_price {a : Atlas b} {c r q z} (hq : q ∈ Glass.patch)
    (hm : move a c r q z ∈ Glass.patch) : Price 0 z := by
  simpa [move, Line.ruling] using hm.2.sub hq.2

variable [FrameTheory] {s : Show j} {F : Kick j.a}

namespace Ready

variable (h : Ready s F)

include h

lemma card_eq (k : Stem j.a) (d q) :
    card j F k (j.beat d) (j.booth k.c d q) (d.1 2) =
      KC.phase (j.a.tel k.c k.page q) • keepsake j F k d q := by
  by_cases z : F k = 0
  · simp [card, keepsake, z]
  have fit := h.call.setUp.fit z
  rw [card, note fit.visible, keepsake, ← mul_smul, ← KC.phase_add, residual, add_sub_cancel]

lemma keepsake_speaks {k : Stem j.a} {d q} (pt : j.Point k.c d q)
    (ne : keepsake j F k d q ≠ 0) :
    s.Speaks d k := by
  apply h.booth_speaks pt
  rw [h.card_eq]
  exact smul_ne_zero (KC.phase_ne_zero _) ne

lemma keepsake_forward {k : Stem j.a} {d q q' z}
    (pt : j.Point k.c d q) (next : q' ∈ j.a.Stalls k.c)
    (e : q' = move j.a k.c k.r q z) (ne : keepsake j F k d q ≠ 0) :
    keepsake j F k (j.patron k.c d q') q' = keepsake j F k d q := by
  obtain ⟨_, _, _, r⟩ := h.record
  have vac := h.showtime.seating.seated pt
  have sp := h.keepsake_speaks pt ne
  have works := sp.active.slot.works
  have hz := move_price pt.stalls.1 (e ▸ next.1)
  have slip : High b.band (j.a.mark k.c k.job q' - j.a.mark k.c k.job q) := by
    subst q'
    exact (h.showtime.move k.r works pt.stalls.1 hz).2
  let d' : SeatPoint := j.patron k.c d q'
  obtain ⟨-, pen, time⟩ := vac.patron k.job next (sp.active.slot.pulse.high h.pulse_pos)
    (slip.mono (by eprice [r.tariff.f]))
  have mv : j.pen k.c k.job d' q' = move j.a k.c k.r (j.pen k.c k.job d q) z := by
    refine Eq.trans (sub_eq_iff_eq_add.mp pen) ?_
    rw [e]
    unfold move
    abel
  have mark (d q) : mark j.a k.c k.r (j.beat d) (j.booth k.c d q) (d.1 2) =
      tuple j.a k.c k.r (j.pen k.c k.job d q) (j.time k.c k.job d q) (d.1 2) := rfl
  have bill := (r.receipt works).ticket (page_owned k)
  change keepsake j F k d' q' = _
  have rr : residual j k.c k.page d' q' = residual j k.c k.page d q :=
    vac.theme_sub r.toBells bill pen time
  rw [keepsake, keepsake, rr, mark, mark, mv, tuple_move, time]
  rfl

theorem keepsake_move {k : Stem j.a} (a θ) {q q' z}
    (pt : q ∈ j.a.Stalls k.c) (pt' : q' ∈ j.a.Stalls k.c)
    (e : q' = move j.a k.c k.r q z) :
    keepsake j F k (a, θ, j.a.screen k.c q') q' = keepsake j F k (a, θ, j.a.screen k.c q) q := by
  by_cases n : keepsake j F k (a, θ, j.a.screen k.c q) q = 0
  · by_cases n' : keepsake j F k (a, θ, j.a.screen k.c q') q' = 0
    · exact n'.trans n.symm
    have e' : q = move j.a k.c k.r q' (-z) := by rw [e]; simp [move]
    exact (h.keepsake_forward (d := (a, θ, j.a.screen k.c q')) ⟨pt', rfl⟩ pt e' n').symm
  exact h.keepsake_forward (d := (a, θ, j.a.screen k.c q)) ⟨pt, rfl⟩ pt' e n

end Ready

/-! ## Purity certificate

In one calibrated window: tapered pure TT at secular labels, zero
at other labels (and at socket-fed ones). We keep the *untapered* lane
as a witness for exact propagation. Pure seats indexed by the angle give
pure full modes simply by Fourier projection; these tests are linear
and pointwise in finitely many window values.
-/

section

omit [Request] [Design] [Forecast] [FrameTheory]

structure Pure (w : Axis.Window) (y : MF) (u : Axis.Lane) : Prop where
  response ⦃q⦄ : q ∈ w.S → w.Y y q = w.taper q • w.render q (u q)
  silent ⦃q⦄ : q ∈ w.S → (w.secular = false ∨ w.rail q = none) → u q = 0
  along ⦃q⦄ : q ∈ w.S → ∀ ⦃r⦄, w.rail q = some r →
    ∀ ⦃t⦄, r.curve t ∈ w.S → u (r.curve t) = u q

namespace Pure
variable {w : Axis.Window} {y : MF} {u : Axis.Lane}

lemma label (h : Pure w y u) (hw : w.Good) {q} (hq : q ∈ w.S) (hs : w.secular = true) :
    w.label y q = w.taper q • u q := by
  rw [Axis.Window.label_eq, h.response hq, (w.lin_mark q).map_smul, hw.mark_render hq hs]

lemma muted (h : Pure w y u) {q} (hq : q ∈ w.S) (hs : w.secular = false) :
    w.Y y q = 0 := by
  rw [h.response hq, h.silent hq (.inl hs), (w.lin_render q).map_zero, smul_zero]

lemma rest (h : Pure w y u) (hw : w.Good) {q} (hq : q ∈ w.S) :
    w.rest y q = 0 := by
  rw [Axis.Window.rest_eq]
  cases hs : w.secular with
  | false => rw [h.muted hq hs, (w.lin_project q).map_zero]
  | true =>
    rw [h.response hq, (w.lin_project q).map_smul, hw.project_render hq hs, smul_zero]

theorem sliced (h : Pure w y u) (hw : w.Good) : w.Sliced y := by
  intro q hq
  cases hs : w.secular with
  | false =>
    rw [h.muted hq hs]
    exact SW.slice_zero _
  | true =>
    rw [h.response hq]
    exact (hw.render_tt hq hs _).slice.smul _

theorem clear (h : Pure w y u) (hw : w.Good) {q} (hq : q ∈ w.S) (on : w.Clear q 0) :
    w.Clear q y := by
  refine ⟨on.taper, h.rest hw hq, fun hs hr => ?_, fun hs r hr => ?_⟩
  · rw [h.label hw hq hs, h.silent hq (.inr hr), smul_zero]
  · have near := (on.along hs r hr).1
    refine ⟨near, (HasDifZ.const (u q)).congr ?_⟩
    have hg := hw.rail hs q hq r hr
    apply (near.inter hg.near).mono
    intro t ht
    have here := hg.maps ht.2
    change u q = w.label y (r.curve t)
    rw [h.label hw here hs, h.along hq hr here, ht.1, one_smul]

lemma fourier_Y (w : Axis.Window) (y : K → MF) (k q) :
    w.Y (fun x => fourierCoeffZ (fun θ => y θ x) k) q =
      fourierCoeffZ (fun θ => w.Y (y θ) q) k := by
  simp only [Axis.Window.Y_enter]
  exact map_fourierCoeffZ ((w.lin_enter q).mk' _) (fun θ => y θ (w.chart q)) k

theorem fourier {y : K → MF} {u : K → Axis.Lane} (h : ∀ θ, Pure w (y θ) (u θ)) (k) :
    Pure w (fun x => fourierCoeffZ (fun θ => y θ x) k)
      (fun q => fourierCoeffZ (fun θ => u θ q) k) := by
  constructor
  · intro q hq
    simp only [fourier_Y, (h _).response hq, fourierCoeffZ_smul]
    exact congrArg (_ • ·)
      (map_fourierCoeffZ ((w.lin_render q).mk' _) (fun θ => u θ q) k).symm
  · intro q hq hs
    simp only [(h _).silent hq hs, fourierCoeffZ_zero]
  · intro q hq r hr t ht
    simp only [(h _).along hq hr ht]

end Pure

end

/-! ## Broadcasting -/

variable [Size] [Socket]
open scoped ArrayFast

def broadcast (v : Vignette j) (f : K → K) (F : Kick j.a) : Air → MP (Fin (G.dim b.page)) :=
  fun a x => printFilm (raw v f F) (a, x)

omit [FrameTheory] in
theorem broadcast_linear (v : Vignette j) (f) : IsLinearMap KC (broadcast v f) := by
  constructor
  · intro F G
    funext a x
    simp only [broadcast, (raw_linear ..).map_add, printFilm_add, Pi.add_apply]
  · intro c F
    funext a x
    simp only [broadcast, (raw_linear ..).map_smul, printFilm_smul, Pi.smul_apply]

/-! ## A production kit

Package the cues with the underlying Atlas record.
-/

/-- At bright points, zero seed is already clear.
Used for the taper and its agreement germ. -/
@[expose] public def Bright (box : ReelBox j) :=
  ∀ {c job l}, Anchor j c job l.1 → ∀ {q}, q ∈ (box.window c l).S →
    Fuzzy b.stepup (b.ann.level ((box.window c l).chart q)) → (box.window c l).Clear q 0

structure Production (v : Vignette j) (box : ReelBox j) (D : Dock (Loft b)) : Prop
    extends Cues v box D where
  record : ∃ u : Sprite b j.g, ∃ o tests, j.a.Record u o tests
  bright : Bright box
  cool : G.Wx.Crowned b.yr b.ann (G.Wx.warm b.yr) ((Widths.cool b).scope b)

/-- Production applied to a paid profile, in a particular show. -/
structure Take (v : Vignette j) (box : ReelBox j) (D : Dock (Loft b))
    (s : Show j) (F : Kick j.a) : Prop extends Production v box D where
  show_valid : s.Valid
  contract : s.Contract F

variable {v : Vignette j} {f : K → K}
variable {box : ReelBox j} {D : Dock (Loft b)}
variable {c : j.a.Cell} {job : Job b.page} {l : Ticket b.page}

namespace Production

variable (p : Production v box D)
include p

lemma geometry : j.Geometry := p.fanfare.usher.geometry

theorem hall (hs : s.Sound) : s.Hall := by
  obtain ⟨_, _, _, h⟩ := p.record
  exact ⟨p.fanfare.usher.lobby hs, spark h p.geometry hs⟩

theorem lift : LiftsView v := by
  intro n
  refine LiftsOn.matrix (p.emitters.lift.emit ⟨?_, ?_, ?_⟩ (fun _ => .const _))
  · exact fun _ => .const _
  · exact LiftsOn.add
  · exact LiftsOn.mul

lemma take (hs : s.Valid) (cf : s.Contract F) : Take v box D s F :=
  ⟨p, hs, cf⟩

lemma good [Pane.Factory] (a : Anchor j c job l.1) : (box.window c l).Good :=
  (Pane.Factory.ticket (p.valid.plate c) (p.valid.proper a).ready).good

lemma anchor {d k} (hs : s.Sound) (sp : s.Speaks d k) :
    Anchor j k.c k.job k.word.1 :=
  ⟨((p.fanfare.grammar hs).read sp).ne, s, hs, d, k.page, sp.entry⟩

section
omit p [FrameTheory] [Size] [Socket]

lemma secular (sg : l.1.Single) : (box.window c l).secular = true :=
  decide_eq_true sg

omit [Request] [Design] [Forecast] in
lemma symm_emit {w : Axis.Window} (hw : w.Good) (sec : w.secular = true)
    {q} (hq : q ∈ w.S) (t) : ((w.pixel q).emit t).IsSymm := by
  change ((w.pixel q).back (w.render q t)).IsSymm
  unfold Axis.Pixel.back
  apply Matrix.IsSymm.smul
  simp only [Matrix.IsSymm, Matrix.transpose_mul, (hw.render_tt hq sec t).1.1.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

end

lemma symm_view [Pane.Factory] {X e} : (X, e) ∈ Vignette.faces j →
    ∀ t, ((v.view X e).emit t).IsSymm := by
  rintro ⟨s, hs, d, k, sp, rfl, rfl⟩ t
  have a := p.anchor hs sp
  have rd := (p.fanfare.grammar hs).read sp
  obtain ⟨q, pt, -⟩ := p.geometry.seating.center sp.active.lit sp.active.slot.window
  have hq : q ∈ (box.window k.c k.word).S := p.valid.seats hs sp.entry rd.ne pt
  change ((v.view d.2.2 k.word.1).emit t).IsSymm
  rw [← pt.screen, (p.valid.proper a).view rd.single hq]
  exact symm_emit (p.good a) (secular rd.single) hq t

lemma price_emit (X e) (face : (X, e) ∈ Vignette.faces j) (n) :
    Price (-priceTag b) ((v.view X e).emit (unitLane n)) := by
  obtain ⟨_, _, _, r⟩ := p.record
  let t := v.view X e
  have pr := p.emitters.price
  have jac : Price (-10^3*b.d) t.ijac := fun i i' => pr.ijac i i' (X, e) face
  have basis : Price (-10^3*b.d) (t.h n) := fun i i' => pr.h n i i' (X, e) face
  have write : SW.writeTT t.h (unitLane n) = t.h n := by
    simp [SW.writeTT, unitLane, Pi.single_apply]
  change Price _ (t.emit _)
  rw [Axis.Pixel.emit, write]
  have jt : Price (-10^3*b.d) (Matrix.transpose t.ijac) := fun i i' => jac i' i
  exact ((pr.iscale (X, e) face).smul
    ((jt.matMul ((pr.amp (X, e) face).smul basis)).matMul jac)).mono
    (by unfold priceTag; eprice [r.tariff.f])

/-! ## Reading at an anchor

At a fixed angle we will obtain, up to taper and the scene
phase, one possible lane signal: `strip` below.
Its formula doesn't need to check the launch eligibility discretely.

The cell's relevant signal is given by `solo_eq`. We first exclude
contamination by signals from any other cell, and any signal at all
if the label doesn't ride the rail.
-/

lemma solo_voice (h : Ready s F) (a : Anchor j c job l.1) {d q}
    (pt : j.Point c d q) :
    voice j f F d l = solo j f F d l c := by
  by_cases z : voice j f F d l = 0
  · simp [solo, z]
  obtain ⟨k, sp, rfl, -⟩ := h.support z
  obtain ⟨q', pt', -⟩ := p.geometry.seating.center sp.active.lit sp.active.slot.window
  have e := p.locator.single (p.locator.anchor a).1
    (p.locator.anchor (p.anchor h.sound sp)).1
    pt.stalls.1 pt'.stalls.1 (pt.screen.trans pt'.screen.symm)
  rw [solo, h.audition_eq sp, Option.map_some, e, ite_eq_left rfl]

section
omit p [Size] [Socket]

lemma derailed (h : Ready s F) (off : ¬ OnRail l) (d) : voice j f F d l = 0 := by
  by_contra z
  obtain ⟨k, sp, rfl, -⟩ := h.support z
  have rd := h.admission.grammar.read sp
  apply off
  refine ⟨rd.single, ?_⟩
  change Slate.copy k.page = Slate.copy (receipt k.code)
  rw [receipt, ite_eq_left rd.single, rd.point, rd.phrase]
  rfl

omit [FrameTheory]

lemma page (sg : l.1.Single) : receipt l.1 = (ticketStem j c l.1).page := by
  rw [receipt, ite_eq_left sg]
  rfl

lemma stalls {q} (hq : q ∈ (box.window c l).S) : q ∈ j.a.Stalls c := by
  change q ∈ Anchor.seats j c l.1 at hq
  unfold Anchor.seats at hq
  split at hq
  · exact hq.1.1
  · exact hq.1

def strip (F : Kick j.a) (c : j.a.Cell) (l : Ticket b.page) (u : Air) (θ : K) : Axis.Lane :=
  if OnRail l then ReelBox.card j F (ticketStem j c l.1) u θ else 0

end

lemma word (a : Anchor j c job l.1) (onRail : OnRail l) :
    (ticketStem j c l.1).word = l := by
  apply Prod.ext
  · obtain ⟨-, s, hs, _, _, e⟩ := a
    obtain ⟨rfl, hw, -⟩ := (p.fanfare.grammar hs).single e onRail.1
    exact hw
  · have e := onRail.2
    rw [page (c := c) onRail.1] at e
    exact e.symm

lemma expose (h : Ready s F) (a : Anchor j c job l.1) (u θ)
    {q} (hq : q ∈ (box.window c l).S) :
    raw v box.lid F (u, θ, j.a.screen c q) l =
      ((box.window c l).pixel q).emit
        ((box.window c l).taper q • (box.window c l).e q • strip F c l u θ q) := by
  unfold strip
  split
  · next rail =>
    have pt : j.Point c (u, θ, j.a.screen c q) q := ⟨stalls hq, rfl⟩
    unfold raw
    dsimp only
    rw [(p.valid.proper a).view rail.1 hq, p.solo_voice h a pt]
    let k := ticketStem j c l.1
    have view := h.solo_eq p.valid.taper dial_congr l k rfl rfl pt.stalls.1 pt.screen
    have pw : k.word = l := p.word a rail
    rw [ite_eq_left pw, ← h.dial_eq (c := k.c) dial_congr pt, h.card_eq, ← h.level pt.stalls.1] at view
    have phase : (box.window c l).e q = KC.phase (j.a.tel c k.page q) := by
      change KC.phase (j.a.tel c (receipt l.1) q) = _
      rw [page (c := c) rail.1]
    rw [phase]
    exact congrArg _ view
  · next off =>
    rw [Pi.zero_apply, smul_zero, smul_zero, (Axis.Pixel.linear_emit _).map_zero]
    exact raw_zero (derailed h off _)

omit p [Size] [Socket] in
lemma card_move (h : Ready s F) (u θ) {q} (hq : q ∈ (box.window c l).S) {t}
    (ht : move j.a c l.1.point q t ∈ (box.window c l).S) :
    ReelBox.card j F (ticketStem j c l.1) u θ (move j.a c l.1.point q t) =
      ReelBox.card j F (ticketStem j c l.1) u θ q :=
  h.keepsake_move (k := ticketStem j c l.1) u θ (stalls hq) (stalls ht) rfl

end Production

namespace Take

open Production

variable (h : Take v box D s F)
include h

theorem ready : Ready s F :=
  ⟨h.show_valid.sound, h.geometry, h.admission h.show_valid.sound, h.record, h.contract.call⟩

/-! ## Symmetry and sky covariance -/

lemma face {d k} (sp : s.Speaks d k) :
    (d.2.2, k.code) ∈ Vignette.faces j :=
  ⟨s, h.show_valid.sound, d, k, sp, rfl, rfl⟩

lemma symm_raw [Pane.Factory] (d l) : (raw v box.lid F d l).IsSymm := by
  by_cases z : raw v box.lid F d l = 0
  · simp [z]
  obtain ⟨k, sp, rfl, -⟩ := h.ready.raw_support z
  exact h.symm_view (h.face sp) _

lemma pair_raw {G : Kick j.a} (h' : Take v box D s G) (pair : Kick.Pair F G) (d l i k) :
    conj (raw v box.lid F d l i k) = raw v box.lid G d (-l) i k := by
  apply h.ready.raw_twin h'.ready pair
  intro d k sp t t' e i i'
  have e' : t' = fun n => conj (t n) := (funext e).symm
  subst t'
  have eq := h.emitters.rotate ⟨.ident, true⟩ ⟨0, 0, Rotate.Iso.az_zero.symm⟩ (h.face sp) t
  simpa [Rotate.Map.mat_apply, Rotate.Map.scalar_apply] using congrArg (fun z => z i i') eq.symm

omit h [Request] [Design] [Forecast] [FrameTheory] [Size] [Socket] in
lemma flight_turn (a X) : flight a X = (Sky.turn a).pos X := by
  rw [Sky.turn, Rotate.Iso.pos_az]
  simp [flight, AxK.shiftT, AxK.rot]
  funext i
  fin_cases i <;> rfl

lemma moving_raw [Wire] {a a' φ} (hd : Dance b a a' φ) (θ X l) :
    raw v box.lid F (a', θ, φ.pos X) l =
      (Rotate.Map.mk φ false).mat (raw v box.lid F (a, θ, X) l) := by
  cases hd with
  | beat hb e =>
    subst φ
    rw [Rotate.Iso.pos_ident]
    exact ((Rotate.Map.mat_ident _).trans
      (h.ready.raw_beat h.valid.visible.toCoinage box.lid hb.round hb.spin θ X l)).symm
  | rest hv e =>
    subst φ
    symm
    apply h.ready.raw_rest _ _ _ (flight_turn _ X) (sub_eq_zero.mp hv) _ (map_zero _)
    · intro k sp eq t
      subst l
      symm
      simpa only [Rotate.Map.scalar_apply, Bool.cond_false] using!
        h.emitters.rotate ⟨Sky.turn (a - a'), false⟩ ⟨_, _, rfl⟩ (h.face sp) t
    · rw [flight_turn, flight_turn, ← Rotate.Iso.pos_trans, ← Sky.turn_add, sub_add_cancel]

theorem symm [Pane.Factory] (a x) : (broadcast v box.lid F a x).IsSymm := by
  unfold broadcast
  apply Matrix.IsSymm.ext
  intro i i'
  rw [printFilm_entry, printFilm_entry]
  exact congrFun (printFilm_congr (fun d l _ => (h.symm_raw d l).apply i i')) _

theorem moving [Wire] : b.Moving (broadcast v box.lid F) := by
  rintro a a' φ hd k _ rfl x -
  let ψ : Rotate.Map := ⟨φ, false⟩
  let M : KM →ₗ[KC] KM :=
    { toFun := ψ.mat
      map_add' := map_add _
      map_smul' := by
        intros
        rw [ψ.mat_smul, ψ.scalar_apply]
        rfl }
  simp only [broadcast, printFilm]
  rw [funext (h.moving_raw hd _ _)]
  exact (map_synthZ M _ _).symm

/-! ## Scanning the launch -/

lemma pose {w : Widths} (mw : w.Moderate b s.x) (time : b.blank ≤ w.time)
    (wx : w.x ≤ s.x) (offer : s.Offers w F)
    {d} (hd : (∃ t ∈ delta, b.Lit (d t).2.2) → s.ZoomPose (w.scope b) d) (l) :
    Arc fun t => s.dye (d t) l • raw v box.lid F (d t) l := by
  by_cases z : ∀ t ∈ delta, raw v box.lid F (d t) l = 0
  · exact (Arc.const 0).congr fun t ht => by simp [z t ht]
  obtain ⟨t₀, ht₀, ne⟩ := not_forall₂.mp z
  obtain ⟨k, sp, rfl, -⟩ := h.ready.raw_support ne
  obtain ⟨_, pt, -⟩ := h.geometry.seating.center sp.active.lit sp.active.slot.window
  obtain ⟨q, tr, -⟩ := h.geometry.weather.pose mw (hd ⟨_, ht₀, sp.active.lit⟩) ht₀ pt
    (sp.active.slot.pulse.high h.ready.pulse_pos)
  have tg := h.geometry.weather.tracking mw tr
  have ride {t} (ht : t ∈ delta) : s.Speaks (d t) k :=
    { sp with
      active := tg.active h.show_valid.sound ht₀ ht sp.active
      hit := tg.hit h.show_valid.sound sp.active.slot.works ht₀ ht sp.hit }
  have sp₀ := ride zero_mem_delta
  let depth t := j.booth k.c (d t) (q t) 2
  have level {t} (ht : t ∈ delta) : b.ann.level (d t).2.2 = depth t := by
    have seat := h.geometry.seating.seated (tr.point ht)
    obtain ⟨_, _, e⟩ := seat.deck
    unfold depth
    rw [seat.level, e]
    simp [slide]
  have lid : Arc fun t => box.lid (depth t) := by
    refine h.valid.taper.hol (depth 0) (tg.arc.apply 2) fun t ht => ?_
    obtain ⟨_, _, _, rec⟩ := h.record
    have wx' : 0 ≤ w.x := le_trans (by eprice [rec.tariff.f]) mw.x.1
    exact (tg.week ht).2.2.1.mono (le_add_of_nonneg_right wx')
  let lane t := fee s (d t) k • F k (stroke j (d t) k)
  have sig : Arc lane := (h.fanfare.purse h.show_valid.sound).spark w F offer mw wx k tr sp₀
  have oil : Oils Arc := ⟨fun _ => .const _, Arc.add, Arc.mul⟩
  have pixels := ((h.scan h.show_valid).pose w k mw time tr sp₀).emit oil (fun i => sig.apply i)
  intro i i'
  refine (lid.ofK.mul (pixels i i')).congr fun t ht => ?_
  dsimp only
  rw [h.ready.dye (ride ht), level ht]
  rfl

lemma pose_day (d) (hd : s.ZoomPose s.day d) (l) :
    Arc (fun t => s.dye (d t) l • raw v box.lid F (d t) l) := by
  have ⟨mw, _, time⟩ := h.show_valid.sound.day_moderate
  exact h.pose mw time le_rfl h.contract.call (fun _ => hd) l

variable [Wire]

lemma probe (op : s.cellar = none) (q) (d : SeatPoint) (hd : s.Open d.2.2) (i k) :
    (s.probe q d).Tunes (fun _ u l => raw v box.lid F u l i k) := by
  refine Ready.probe q h.ready (h.contract.sample op) d hd v box.lid ?_ ?_ ?_ i k
  · exact fun k sp => (h.fanfare.purse h.show_valid.sound).ruler d k q sp hd
  · intro k sp
    obtain ⟨view, hv, ev⟩ := (h.scan h.show_valid).probe d k q sp hd
    have oil : Oils (Slow (cost j q)) := ⟨fun _ => .const _, Slow.add, Slow.mul⟩
    exact ⟨view, fun _ => hv.emit oil (fun _ => .const _), ev⟩
  · exact fun _ sp => (h.fanfare.presence h.show_valid.sound).slip q sp hd

/-! ## Synthesis -/

theorem tray : Tray.Regular j.wide (raw v box.lid F) :=
  h.ready.regular h.valid.taper h.lift (fun d hd l _ => h.pose_day d hd l)

variable [FourierTheory]

theorem hear (d) {l} (il : CartInt l) :
    seat (Function.uncurry (broadcast v box.lid F)) d l = raw v box.lid F d l :=
  h.tray.seat_print d il

section
variable [ArcTheory]

theorem film :
    Film.Regular j.wide (Function.uncurry (broadcast v box.lid F)) := h.tray.prints

theorem canvas :
    s.canvas.HasMatrix (Function.uncurry (broadcast v box.lid F)) := by
  apply Canvas.HasMatrix.prints (fun _ => h.ready.admission.payable.canvas.scans) h.tray
  · exact fun _ _ _ ne => (h.ready.lit ne).2
  · rintro _ (⟨d, ⟨_, rfl, hd⟩, rfl⟩ | ⟨e, q, d, op, rfl⟩)
    · intro i i' l il
      exact (h.pose_day d hd l).entry i i'
    · exact h.probe e q d op
  · intro x hx a θ θ' l _
    have z (θ) : raw v box.lid F (a, θ, x) l = 0 :=
      not_ne_iff.mp fun ne => hx (h.ready.lit ne).1
    rw [z, z]

theorem mean [IntegrationTheory] (a) :
    Clock.mean (broadcast v box.lid F a) = 0 := by
  rw [← Clock.mode_DC]
  funext x
  refine (mode_seat h.film.width.lifts a 0 x).trans ?_
  simp only [eh_zero, gh_zero]
  simp only [show (0, 0) = (0 : Ticket b.page) from rfl, h.hear _ CartInt.zero,
    h.ready.rest, fourierCoeffZ_zero, Pi.zero_apply]

omit h [FrameTheory] [Wire] [ArcTheory] in
lemma twin_sound {m : Menu} {w} {u u' : Film m}
    (r : Film.Regular w u) (r' : Film.Regular w u')
    (eq : ∀ d l, CartInt l → conj (seat u d l) = seat u' d (-l)) (q) :
    conj (u q) = u' q := by
  have e (d) : (fun z => conj (slice u d z)) = slice u' d := by
    refine fourierCoeffZ_inj (r.slice_width d).lifts.conj
      (fun z l il => congrArg _ (r.slice_loop d z l il))
      (r'.slice_width d).lifts (r'.slice_loop d) ?_
    intro l il
    simpa only [seat_slice, conj_fourierCoeffZ, neg_neg] using eq d (-l) il.neg
  simpa only [slice, atSlot_slots] using congrFun (e (slots q).1) (slots q).2

theorem pair {G : Kick j.a} (h' : Take v box D s G) (rel : Kick.Pair F G) (a x i k) :
    conj (broadcast v box.lid F a x i k) = broadcast v box.lid G a x i k := by
  refine twin_sound (h.film.entry i k) (h'.film.entry i k) ?_ (a, x)
  intro d l il
  rw [← seat_entry, ← seat_entry, h.hear _ il, h'.hear _ il.neg]
  exact h.pair_raw h' rel d l i k

end

/-! ## Purity at anchors -/

open Function

omit h [FrameTheory] [FourierTheory] [Wire] in
lemma int_stub {m : Menu} {k : Spool m} (ik : CartInt k) : CartInt (stub k) :=
  cartInt_prod.mpr ⟨(cartInt_decode.mp ik).1, (cartInt_decode.mp ik).2.1⟩

section
variable [Pane.Factory]

lemma pure_seat (a : Anchor j c job l.1) (il : CartInt l) (u θ) :
    Pure (box.window c l)
      (stillFrame (uncurry (broadcast v box.lid F)) l u θ) (strip F c l u θ) := by
  have hw := h.good a
  have guide q : (box.window c l).rail q =
      if OnRail l then some (box.schedule.rail c l.1.point q) else none := rfl
  constructor
  · intro q hq
    apply smul_right_injective _ (hw.e q hq)
    dsimp only
    rw [smul_comm _ ((box.window c l).taper q),
      ← ((box.window c l).lin_render q).map_smul,
      ← ((box.window c l).lin_render q).map_smul]
    apply (hw.pixel_emit hq ..).mp
    rw [stillFrame, h.hear _ il]
    exact h.expose h.ready a u θ hq
  · intro q _ he
    have off : ¬ OnRail l := fun rail => by
      rw [secular rail.1, guide, ite_eq_left rail] at he
      simp at he
    simp [strip, off]
  · intro q hq r hr t ht
    unfold strip
    split
    · next rail =>
      rw [guide, ite_eq_left rail, Option.some.injEq] at hr
      subst r
      exact card_move h.ready u θ hq ht
    · rfl

theorem plays (a : Anchor j c job l.1) (il : CartInt l) (u θ) :
    box.Plays c l F u θ (stillFrame (uncurry (broadcast v box.lid F)) l u θ) := by
  have purity := h.pure_seat a il u θ
  constructor
  · intro q hq
    rw [purity.response hq, strip]
    split
    · rfl
    · rw [Pi.zero_apply, ((box.window c l).lin_render q).map_zero, smul_zero]
  · intro q hq hz
    exact purity.clear (h.good a) hq (h.bright a hq hz)
  · exact fun _ hq _ _ ht => card_move h.ready u θ hq ht

variable [ArcTheory] [IntegrationTheory]

theorem playback (u k) (ik : CartInt k) (w) (hw : w ∈ D.plan.windows k) :
    w.Sliced (Clock.mode (broadcast v box.lid F u) k) ∧
    ∀ q ∈ w.S, Fuzzy b.stepup (b.ann.level (w.chart q)) →
      w.Clear q (Clock.mode (broadcast v box.lid F u) k) := by
  obtain ⟨c, job, a, rfl⟩ := (h.calibrated.windows k w).mp hw
  have eq : Clock.mode (broadcast v box.lid F u) k =
      (fun x => fourierCoeffZ (fun θ =>
        stillFrame (uncurry (broadcast v box.lid F)) (stub k) u θ x) (chi k)) :=
    funext (mode_seat h.film.width.lifts u k)
  rw [eq]
  have purity := Pure.fourier (h.pure_seat a (int_stub ik) u) (chi k)
  refine ⟨purity.sliced (h.good a), fun q hq hz => ?_⟩
  exact purity.clear (h.good a) hq (h.bright a hq hz)

end

/-! ## Qualification and price

For the modes without E label, vanishing follows already from
reading the raw array. For the rest, illumination applies. Thus
we get the needed modal support, and use the docket weight to
return to a price in the physical variables.
-/

variable [ArcTheory] [IntegrationTheory]

lemma eh_nonzero (u k) (ik : CartInt k)
    (x a a') (ne : Clock.mode (fun z => broadcast v box.lid F u z a a') k x ≠ 0) :
    eh k ≠ 0 := by
  rw [← Clock.mode_entry] at ne
  have nz : Clock.mode (broadcast v box.lid F u) k x ≠ 0 := fun e => ne (by simp [e])
  obtain ⟨θ, ne⟩ := exists_seat_of_mode h.film.width.lifts nz
  rw [h.hear _ (l := (eh k, gh k)) (int_stub ik)] at ne
  obtain ⟨m, sp, eq, -⟩ := h.ready.raw_support ne
  have nc := (h.ready.admission.grammar.read sp).ne
  exact (show m.code = eh k from congrArg Prod.fst eq) ▸ nc

lemma spectrum (u a a') :
    Clock.Supported D.plan.range
      (Clock.mode (fun z => broadcast v box.lid F u z a a')) := by
  intro k ik nh
  by_contra ne
  obtain ⟨x, nx⟩ := Function.ne_iff.mp ne
  have e := h.eh_nonzero u k ik x a a' nx
  exact nh (((h.illuminated h.show_valid).fine u k ik e _ (h.canvas a a')).1 ne).2

theorem fine [RawTheory] (u) : D.plan.FineM (broadcast v box.lid F u) := by
  intro a a'
  have r := h.film.entry a a'
  have band := r.width.freeze u
  have act := h.canvas a a'
  have hit := fun k (hk : D.plan.Has k) => ((h.illuminated h.show_valid).fine u k hk.1
    (h.proscenium.eh_only k hk) _ act).2
  refine ⟨⟨band.lifts, r.loop u, h.spectrum u a a'⟩,
    fun k hk => (hit k hk).1, ⟨_, band⟩, fun k hk => (hit k hk).2, ?_⟩
  have mean : Clock.mean (fun z => broadcast v box.lid F u z a a') = 0 := by
    funext x
    rw [← Clock.mode_DC, ← Clock.mode_entry, Clock.mode_DC, h.mean]
    rfl
  have ex : D.plan.extra (Clock.osc fun z => broadcast v box.lid F u z a a') :=
    (h.illuminated h.show_valid).extra u act
  rwa [Clock.osc, mean, inert_zero, sub_zero] at ex

theorem price [ClockTheory] {q} (hq : Price q F) :
    Price (q - 2 * priceTag b) (broadcast v box.lid F) := by
  rw [show q - 2 * priceTag b = q + -priceTag b - priceTag b by ring]
  rintro u ⟨z, x⟩
  refine h.film.price_of_seat h.proscenium.weight ?_ ?_ z
  · intro k ik miss
    ext i i' : 1
    rw [Clock.mode_entry]
    exact congrFun (h.spectrum u i i' k ik miss) x
  · intro θ l il
    rw [h.hear _ il]
    exact h.ready.price_raw h.valid.taper h.price_emit hq _ _

/-! ## Debut -/

omit h [FrameTheory] [Size] [Socket] [ArcTheory] [IntegrationTheory] [FourierTheory] in
lemma idle_word (hs : s.Sound) (idle : s.program.stage = .idle) {u k} (sp : s.Speaks u k) :
    k.word.2 = 0 := by
  have e : k.job.kind = .star :=
    hs.program.star_of_idle idle (Program.allows_root sp.hit.allows)
  have : k.job.copy = 0 := by
    generalize k.job = job at *
    cases job <;> cases e
    rfl
  change Slate.copy k.page = 0
  rw [Wire.law.copy_owned (page_owned k), this]
  rfl

variable [Pane.Factory]

omit [IntegrationTheory] in
theorem performance :
    box.Performance s F (Function.uncurry (broadcast v box.lid F)) := by
  exact
    { canvas := h.canvas
      voice := by
        intro d l il ne
        rw [h.hear _ il] at ne
        exact h.ready.raw_support ne
      play := fun _ _ _ il a => h.plays a il }

theorem debut [ClockTheory] [RawTheory] :
    box.Debut v D s F (broadcast v box.lid F) := by
  have perf := h.performance
  exact
    { toPerformance := perf
      emit := by
        intro u k sp
        rw [h.hear u (h.ready.int_word sp), h.ready.raw_eq sp, exercise,
          card, (v.view ..).linear_emit.map_smul]
      shift := by
        intro u l ζ il
        rw [h.hear _ il, h.hear _ il, h.ready.raw_shift h.valid.visible.toCoinage, mul_comm ζ]
      moving := h.moving
      symm := h.symm
      mean := h.mean
      price := h.price
      fine := h.fine
      sliced := fun u k hk w hw => (h.playback u k hk.1 w hw).1
      clear := fun u k hk w hw => (h.playback u k hk.1 w hw).2
      idle := by
        intro i u l il ne
        obtain ⟨k, sp, rfl, -⟩ := perf.voice il ne
        exact idle_word h.show_valid.sound i sp
      cool := by
        intro _ offer sc warm d hd l il
        simp only [h.hear _ il]
        have ⟨mw, _, time⟩ := h.show_valid.sound.cool_moderate
        exact h.pose mw time h.show_valid.sound.x.1 offer
          (fun lit => hd.crowned h.geometry.aperture h.cool warm lit ▸ hd) l }

end Take

namespace Production

variable (p : Production v box D)
include p
variable [Wire]

/-! ## Fuse scan

As for `Ready.probe`, we center at a speaking point. Here we are
given slowness about the *original* center (where there need be
no speaker). We use the shift group law to pull back the speaking
witness. All along the scan we have the raw covariance formula of
`on_shift`, fee paid at the speaking center once and for all.
-/

lemma fuse_sound (hs : s.Valid) (f : Fuse b.page) (hf : f.Ready s)
    (F : K → Kick j.a) (r : ∀ t ∈ f.rail.set, Ready s (F t))
    (slow : ∀ k u i, f.rail.ok fun t => F t (f.stem t k) u i)
    (d l a b') :
    f.rail.ok fun t => s.dye d (f.shift t l) * raw v box.lid (F t) d (f.shift t l) a b' := by
  by_cases z : ∀ t ∈ f.rail.set, raw v box.lid (F t) d (f.shift t l) = 0
  · exact (Trolley.const 0).congr fun t ht => by simp [z t ht]
  obtain ⟨u, hu, ne⟩ := not_forall₂.mp z
  obtain ⟨k, sp, word, -⟩ := (r u hu).raw_support ne
  let k₀ := f.stem (-u) k
  let lane t := fee s d k • F t (f.stem t k₀) (stroke j d k)
  have lit := (p.scan hs).lit f hf
  obtain ⟨pixels, vslow, view⟩ := lit.view d k₀
  have oil : Oils f.rail.ok := ⟨fun _ => Trolley.const _, Trolley.add, Rail.ok.mul⟩
  have sig : Vecwise f.rail.ok lane := fun i =>
    Rail.ok.mul (Trolley.const _) (slow k₀ _ i)
  refine Trolley.congr (Rail.ok.mul (Trolley.const (box.lid (b.ann.level d.2.2) : KC))
    (vslow.emit oil sig a b')) fun t ht => ?_
  have stem : f.stem t k₀ = f.stem (t-u) k := by rw [sub_eq_add_neg, f.stem_add]
  have eq := (r t ht).on_shift f.wiring sp (f.bump (t-u)) stem
    (stem.symm ▸ (p.fanfare.presence hs.sound).shift f hf sp (t-u)) rfl
    (α := 1) (u := fee s d k) (fun sp' => by
      rw [one_mul, stem]
      exact lit.fee sp (stem ▸ sp'))
    (view t ht) box.lid
  rw [word, ← f.shift_add, sub_add_cancel, one_mul] at eq
  exact congrArg (fun M => M a b') eq.symm

variable [FourierTheory]

theorem fireworks (hs : s.Valid) : Fireworks j s v (broadcast v box.lid) := by
  refine ⟨p.party hs, (p.scan hs).lit, ?_⟩
  rintro f hf F cf slow a a' _ ⟨d, rfl⟩ l il
  refine Trolley.congr (p.fuse_sound hs f hf F (fun t ht => (p.take hs (cf t ht)).ready)
    slow d l a a') fun t ht => ?_
  have echo := (p.take hs (cf t ht)).hear d (f.int_shift (hf.int ht) il)
  dsimp only
  rw [← echo, seat_entry]
  rfl

/-! ## Assembling the rollout -/

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem assembles (hs : s.Valid) :
    Rollout.Assembles (broadcast v box.lid) s := by
  constructor
  · intro F G cf cg pair
    exact (p.take hs cf).pair (p.take hs cg) pair
  · intro _ _ _ F cf lift
    have hr t := p.take hs (cf t)
    have h : Family s box.lid F := ⟨p.valid.taper, fun t => (hr t).ready, lift⟩
    apply LiftsOn.mono _
      (show Set.univ ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨trivial, trivial⟩)
    exact liftsOn_printFilm_joint (U := Set.univ) (s := fun t => raw v box.lid (F t))
      ((h.lifts_raw p.lift).mono fun _ m => m.2) (fun t _ _ _ => (hr t).tray.price)
  · intro T F cf lift
    have hr t := p.take hs (cf t)
    have h : Family s box.lid F := ⟨p.valid.taper, fun t => (hr t).ready, lift⟩
    funext a x
    unfold broadcast
    refine Eq.trans ?_ (congrFun (printFilm_integral (s := fun t => raw v box.lid (F t))
      (μ := tabZ T) ((h.lifts_raw p.lift).mono fun _ m => m.2) (fun t _ => (hr t).tray)) (a, x))
    exact congrFun (printFilm_congr (fun _ _ _ => integral_raw ..)) (a, x)

variable [Pane.Factory]

theorem casts [ClockTheory] [RawTheory] :
    Casts v box D (broadcast v box.lid) where
  hall _ := p.hall
  linear := broadcast_linear ..
  assembles _ := p.assembles
  debut _ hs _ cf := (p.take hs cf).debut
  fireworks _ := p.fireworks

end Production

/-! ## Year input -/

open Elastic Elastic.Symbol G.Head

variable [Touch.Battery] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Pane.Factory] [Wire] [FourierTheory] [ArcTheory] [IntegrationTheory]
variable [GenericTheory] [ClockTheory] [RawTheory]

public theorem casts [G.Fares] {i z r j} (g : Guide i z r j)
    {v : Vignette j} {box D} (cues : Cues v box D) (bright : Bright box) :
    ∃ seed, Casts v box D seed := by
  have c : G.Wx.Climate i.y i.ann := ⟨_, by eprice [i.y.pos], g.credible.regular⟩
  refine ⟨_, Production.casts ⟨cues, ?_, bright, by rw [Widths.scope_cool]; exact c.cool⟩⟩
  obtain ⟨s, -, cred⟩ := g.sprite
  rw [g.roll]
  exact ⟨s, _, _, cred.toRecord⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed
