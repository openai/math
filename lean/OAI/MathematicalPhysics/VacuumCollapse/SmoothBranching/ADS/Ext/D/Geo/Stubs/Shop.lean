module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle.BStaveFiddle

/-!
# A coil of short chords: construction

ADS dann sector stitching. We make one spindle of geometry at a time:
one pitch, one set of well-separated sector centers along the meridian.
The launch labels are affine screen coordinates in a small patch at
each center, with final label centered at the sector. In fact we have
arbitrarily long patches in both stationary directions.

Here are the formulae. We work over both fields; later we'll check
the precise calibration, widths and cost in the zoom description,
and that the raw procedure renders this zoom geometry.

* `Shop`: use given materials to make spindle fields. In particular
  `Cam.fill` assembles the sectors, with width control and rendering
  through collars at each seam.
* `Order` and `Link`: properties required of the materials. We'll
  show how to order them in a later file.
* First estimates for these formulae and their arc widths.

Taper and reversal are final settings. Two other constructions enter:
`Fiddle` to make a warp (normalized); and the hammock chart
completion (later, for recovering inverse branches).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

open scoped Matrix

abbrev Mat2 (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Mat3 (R : Type) := Matrix (Fin 3) (Fin 3) R

structure Shop (R : Type) extends Thread R where
  b : Ann R
  d : Dial R
  ℓ : R
  -- Pattern fees. Only used in the zoom.
  cost : ℝ
  buffer : ℝ
  room : ℝ
  pitch : ℝ
  fee : ℝ
  cam : Cam R
  chord : R → Chord R
  -- Label mesh coefficients and phase correction.
  loom : R → Mat3 R
  hem : R → Launch R
  -- Switch offset (before activation gating).
  set : R → R
  -- Full turn.
  circle : R

namespace Shop

section
variable {R : Type} [Field R] [Pulse R] (s : Shop R)

def dia : R := s.ℓ ^ 2
def L : R := 1000 * s.ℓ
def S : R := s.L / s.d.χ
def H : R := s.d.χ * s.ℓ

/-! ## Display and positions -/

def knit (l : Launch R) : Launch R := s.cam.fill (l 2) fun y => s.loom y *ᵥ l

def fine (l : Launch R) : R := s.cam.fill (l 2) fun y => s.hem y ⬝ᵥ l

def center (l : Launch R) := s.cam.fill (l 2) fun y => y

def crest (l : Launch R) := s.cam.fill (l 2) fun y => (s.chord y).crest y l

def azim (l : Launch R) := s.cam.fill (l 2) fun y => (s.chord y).q

def tilt (l : Launch R) := s.cam.fill (l 2) fun y => (s.chord y).tilt

def Q : Mat2 R := s.scale ^ 2 • calibrateQ s.ℓ

def P : Mat2 R := s.scale ^ 2 • calibrateP s.d.χ s.ℓ

def u (l : Launch R) := s.scale ^ 2 * l 0

def rollTo (a : Coord R) : Coord R := (a.1, roll s.S a.2)

def z (y : R) (a : Coord R) : Vec R := (s.chord y).pos (s.rollTo a)

def play (a : Coord R) : Vec R := s.cam.fill (a.1 2) fun y => s.z y a

def pos (e : Bool) (a : Coord R) : Vec R :=
  s.cam.fill (a.1 2) fun y => land s.b e (s.z y a)

def w (a : Coord R) : Mat2 R :=
  (s.scale ^ 2)⁻¹ • s.cam.fill (a.1 2) fun y => (s.chord y).w (s.rollTo a)

def pol (a : Coord R) : Mat2 R :=
  s.scale⁻¹ • s.cam.fill (a.1 2) fun y => (s.chord y).pol (s.rollTo a)

/-! ## Aperture fields -/

def highMark (y : R) (l : Launch R) : R :=
  (s.chord y).crest y l / s.dia

def shine (l : Launch R) :=
  s.cam.fill (l 2) fun y => lull (beam s.roof) (s.highMark y l)

/-- Gate on the ruling, independent of depth margin. -/
def door (a : Coord R) :=
  gate (a.2 / (8 * s.ℓ))

def aperture (c : Cuts R) (r : Rim R) (a : Coord R) : R :=
  s.door a * s.cam.fill (a.1 2) fun y =>
    lull c (s.highMark y a.1) * up r (s.z y a 2)

def canvas (t : Taper R) := s.aperture (shell s.roof) (upper t)

def light (t : Taper R) := s.aperture (seat s.roof) (lower t)

/-- Switch offset. Through extreme sectors this may move by
a sizable fraction of the chord length. -/
def sw (l : Launch R) : R :=
  s.cam.fill (l 2) fun y => s.set y * up push (s.highMark y l)

def hinge (a : Coord R) : R :=
  up (-s.H, s.H) (a.2 - s.sw a.1)

/-- Label longitude in turns, without reducing to one turn. -/
def angle (y : R) (l : Launch R) : R :=
  l 1 / (s.chord y).bz * s.b.pocketUnit / 3 / s.circle

def hub (i : Branch) : R :=
  if i = 0 then 0 else 1 / 2

/-- Inverse chart selectors. -/
def tag (i : Branch) (a : Coord R) : R :=
  s.door a * s.cam.fill (a.1 2) fun y =>
    gate (s.highMark y a.1 / 8) * gate ((s.angle y a.1 - hub i) * 4)

/-! ## Fiddle inputs and restoration

For the normalized warp, use last label in units cam.B (the sector
gate scale). Use ruling time in units S = 1000ℓ/χ, and slope in units
1/χ. This lets both normalized rates be near 1 and have good joint
width (zero cost). On restoration the width cost in labels is still
just twice the length charge plus a small buffer.
-/

/-- Common rate extension: agrees on each short chord,
fades to 1. Arguments still unscaled. -/
def fade (r : Chord R → Coord R → R) (a : Coord R) : R :=
  gate (a.2 / s.S) * s.cam.fill (a.1 2) (fun y => r (s.chord y) (s.rollTo a) - 1) + 1

def peg (x : R) : R :=
  s.cam.fill x fun y => (s.chord y).τ (pivot x, 0) / s.S

def live (a : Coord R) : Coord R :=
  (pivot (a.1 2 * s.cam.B), a.2 * s.S)

def fiddle : Fiddle R where
  anchor l := s.peg (l 2 * s.cam.B)
  dr a := s.fade Chord.dτ (s.live a)
  dy a := s.fade Chord.ht (s.live a)
  plus _ := 1
  minus _ := 1

/-- Normalized pivot label. -/
def key (l : Launch R) : Launch R :=
  pivot (l 2 / s.cam.B)

/-- Normalized affine and slope coordinates. -/
def af (a : Coord R) : Coord R :=
  (s.key a.1, a.2 / s.S)

def sl (a : Coord R) : Coord R :=
  (s.key a.1, a.2 * s.d.χ)

def delay (n : Warp R) (a : Coord R) : R :=
  n.aff (s.sl a) * s.S - s.sw a.1

def warpWith (n : Warp R) : Warp R where
  slope a := n.slope (s.af a) / s.d.χ
  aff a := n.aff (s.sl a) * s.S
  g a := n.g (s.sl a) / s.d.χ
  plus a := dn (s.H, 2 * s.H) (s.delay n a)
  minus a := up (-(2 * s.H), -s.H) (s.delay n a)

def legWith (g : Coord R → R) (a : Coord R) : R :=
  g (s.sl a) / s.d.χ ^ 2

/-! ## Wing and spindle -/

def build (t : Taper R) (c : Chart R) (w : Warp R) (l : Coord R → R) : Wing R where
  chart := c
  warp := w
  leg := l
  theta := 0
  shine := s.shine
  canvas := s.canvas t
  hinge := s.hinge
  skew := 0
  unskew := 0
  drift := 0
  undrift := 0
  knit := s.knit
  fine := s.fine
  u _ := s.u
  q _ := s.Q
  p _ := s.P
  w _ := s.w
  pol _ := s.pol

def spindle (f : Wing R) : Spindle R where
  wing := f
  play := s.play
  center := s.center
  crest := s.crest
  azim := s.azim
  tilt := s.tilt
  first := s.ribbon.first
  step := s.ribbon.step

end

variable [Zoom] (s : Shop K)

def pat : Pattern :=
  ⟨s.b, s.d, s.ℓ, s.cost, s.buffer, s.room, s.pitch, s.fee⟩

def warp := s.warpWith s.fiddle.warp

def leg := s.legWith s.fiddle.leg

/-! ## Specifications of the materials -/

abbrev Center := s.ribbon.Center
abbrev Pure := s.pat.pure
abbrev Wavy := s.pat.wavy
abbrev launchFee := 2 * s.fee - s.buffer
abbrev timeFee := s.fee - s.buffer
abbrev broad := 1e4 * s.buffer
abbrev slack := 1e8 * s.buffer
abbrev Clear (t : Taper K) (w : ℝ) := t.Clear s.pat (w - s.slack)

def Period (t z : K) :=
  IntK (t * s.b.pocketUnit * s.b.red / (2 * K.pi)) ∧
  IntK (z * (s.b.pocketUnit / 3) * s.mz / (2 * K.pi))

structure PricesMesh (y : K) (j : ℝ) : Prop where
  loom : Price (-j - 2 * s.fee) (s.loom y)
  inv : Price j (s.loom y)⁻¹
  det : Low (-(3 * j)) (s.loom y).det
  hem : Price (-(2 * s.fee)) (s.hem y)

structure Mesh (y : K) : Prop where
  prices {j} : ExactPrice (-j) s.mesh → s.PricesMesh y j
  knit {t z} : s.Period t z →
    ∀ i, IntK ((s.loom y *ᵥ (s.chord y).shift t z) i)
  mask {t z} : s.Period t z →
    IntK (s.ratio * s.u ((s.chord y).shift t z) +
      s.hem y ⬝ᵥ (s.chord y).shift t z)

structure Order : Prop where
  pattern : s.pat.Valid
  thread : s.toThread.Good s.pat
  cam : s.cam.Right s.Center s.launchFee
  safe {y} : s.Center y → (s.chord y).Safe s.pat y s.k
  period {y} : s.Center y → s.Mesh y
  switch {y} : s.Center y → ∀ v,
    s.set y * up push v = Signals.switch s.pat s.toThread y v
  set {y} : s.Center y → Price s.fee (s.set y)
  circle : s.circle = 2 * K.pi
  -- For convenience, two consequences of the pattern assumptions.
  band {y} {u} : u ∈ s.pat.region y → u ∈ s.b.pocketBand
  det {u} : u ∈ s.b.pocketBand → (s.b.gPocket u).det ≠ 0

structure Link (r : Hy (Shop ℝ)) (ρ : K → Hy ℝ) : Prop where
  thread : s.toThread.Renders r.toThread
  ann : s.b.Link r.b
  ℓ : Reads s.ℓ r.ℓ
  χ : Reads s.d.χ r.d.χ
  circle : Reads s.circle r.circle
  cam : s.cam.Render s.Center r.cam ρ
  ray {y} : s.Center y → (s.chord y).Renders s.pat y (r.chord (ρ y))
  loom {y} : s.Center y → Reads (s.loom y) (r.loom (ρ y))
  hem {y} : s.Center y → Reads (s.hem y) (r.hem (ρ y))
  set {y} : s.Center y → Reads (s.set y) (r.set (ρ y))

structure Sound (r : Hy (Shop ℝ)) (ρ : K → Hy ℝ) : Prop where
  ord : s.Order
  link : s.Link r ρ

/-! ## Scale conventions -/

namespace Order
variable {s : Shop K} (h : s.Order)
include h

lemma fees : 0 < s.cost ∧ 1e12 * s.cost ≤ s.buffer ∧ 1e13 * s.buffer ≤ s.fee :=
  ⟨h.pattern.cost_pos, h.pattern.buffer_ge,
    show 1e13 * s.pat.buffer ≤ s.pat.fee by
      price [h.pattern.room_ge, h.pattern.pitch_ge, h.pattern.fee_ge]⟩

lemma cheap : 3 * s.cost ≤ s.broad := by price [h.fees]
lemma early : s.broad < s.timeFee := by price [h.fees]
lemma early₂ : s.broad < s.launchFee := by price [h.fees]
lemma start : s.timeFee ≤ s.launchFee := by price [h.fees]
lemma tl : s.timeFee < s.fee := by price [h.fees]
lemma t2 : s.launchFee < 2 * s.fee := by price [h.fees]

lemma regular : s.b.Regular s.cost := h.pattern.regular

lemma pos_ℓ : 0 < s.ℓ := h.pattern.ℓ_pos
lemma pos_dia : 0 < s.dia := h.pattern.diam_pos
lemma pos_χ : 0 < s.d.χ := h.pattern.χ_pos
lemma pos_L : 0 < s.L := mul_pos (by norm_num) h.pos_ℓ
lemma pos_S : 0 < s.S := div_pos h.pos_L h.pos_χ
lemma pos_H : 0 < s.H := mul_pos h.pos_χ h.pos_ℓ
lemma pos_circle : 0 < s.circle := by
  rw [h.circle]
  exact mul_pos (by norm_num) K.pi_pos
lemma pos_scale : 0 < s.scale := h.thread.scale.pos

lemma price_scale : Pos (10 * s.cost) s.scale := h.thread.scale
lemma price_ℓ : ExactPrice s.fee s.ℓ := h.pattern.length
lemma price_dia : ExactPrice (2 * s.fee) s.dia := h.pattern.diam
lemma price_χ : ExactPrice s.buffer s.d.χ := h.pattern.χ
lemma price_L : ExactPrice s.fee s.L := by unfold L; zprice [h.price_ℓ]
lemma price_S : ExactPrice s.timeFee s.S := by unfold S; zprice [h.price_L, h.price_χ]
lemma price_H : ExactPrice (s.buffer + s.fee) s.H := h.price_χ.mul h.price_ℓ
lemma price_circle : ExactPrice 0 s.circle := by rw [h.circle]; zprice []

lemma gap_hinge : Gap (s.buffer + s.fee) (-s.H, s.H) := by
  change Low _ (s.H - -s.H)
  rw [sub_neg_eq_add, ← two_mul]
  zprice [h.price_H]

lemma gap_plus : Gap (s.buffer + s.fee) (s.H, 2 * s.H) := by
  change Low _ (2 * s.H - s.H)
  rw [two_mul, add_sub_cancel_right]
  exact h.price_H.low

lemma gap_minus : Gap (s.buffer + s.fee) (-(2 * s.H), -s.H) := by
  change Low _ (-s.H - -(2 * s.H))
  rw [neg_sub_neg]
  exact h.gap_plus

end Order

variable {s : Shop K} {y : K} {a : Coord K} {l : Launch K} {p : ℝ}

lemma clear_exists {t : Taper K} (ht : t.Good s.pat) : ∃ w, s.Clear t w := by
  obtain ⟨p, hp⟩ := exists_exact (sub_pos.mpr ht.gap).ne'
  refine ⟨max (2 * s.fee) p + s.slack, ?_⟩
  rw [Clear, add_sub_cancel_right]
  exact ⟨le_max_left .., hp.low.mono (le_max_right ..)⟩

lemma Clear.fee {t : Taper K} {w} (hc : s.Clear t w) : 2 * s.fee ≤ w - s.slack := hc.1

namespace Order
variable (h : s.Order)
include h

/-! ## Chords under gates -/

lemma window (d : s.cam.Near y (a.1 2)) :
    s.rollTo a ∈ s.pat.window y :=
  ⟨(h.cam.near_price d).high h.early₂, (roll_price h.price_S a.2).high h.early⟩

lemma z_band (hy : s.Center y) (d : s.cam.Near y (a.1 2)) :
    s.z y a ∈ s.b.pocketBand :=
  h.band ((h.safe hy).region (h.window d))

lemma fill_eq {A : Type} [AddCommGroup A] [Module K A]
    (hy : s.Center y) (hl : s.Pure y l) (f : K → A) :
    s.cam.fill (l 2) f = f y :=
  h.cam.high hy (Price.high hl h.t2) _

lemma rollTo_eq (ha : s.Wavy y a) : s.rollTo a = a :=
  Prod.ext rfl (roll_eq (ha.2.high h.tl) h.price_S.low)

lemma z_eq (ha : s.Wavy y a) : s.z y a = (s.chord y).pos a := by
  rw [z, h.rollTo_eq ha]

lemma center_eq (hy : s.Center y) (hl : s.Pure y l) : s.center l = y :=
  h.fill_eq hy hl (fun y => y)

lemma azim_eq (hy : s.Center y) (hl : s.Pure y l) : s.azim l = (s.chord y).q := by
  rw [azim, h.fill_eq hy hl]

lemma tilt_eq (hy : s.Center y) (hl : s.Pure y l) : s.tilt l = (s.chord y).tilt := by
  rw [tilt, h.fill_eq hy hl]

lemma crest_eq (hy : s.Center y) (hl : s.Pure y l) :
    s.crest l = (s.chord y).crest y l := by
  rw [crest, h.fill_eq hy hl]

lemma knit_eq (hy : s.Center y) (hl : s.Pure y l) :
    s.knit l = s.loom y *ᵥ l := by
  rw [knit, h.fill_eq hy hl]

lemma fine_eq (hy : s.Center y) (hl : s.Pure y l) :
    s.fine l = s.hem y ⬝ᵥ l := by
  rw [fine, h.fill_eq hy hl]

lemma play_eq (hy : s.Center y) (ha : s.Wavy y a) :
    s.play a = (s.chord y).pos a := by
  rw [play, h.fill_eq hy ha.1, h.z_eq ha]

lemma pos_eq (e : Bool) (hy : s.Center y) (ha : s.Wavy y a) :
    s.pos e a = land s.b e ((s.chord y).pos a) := by
  rw [pos, h.fill_eq hy ha.1, h.z_eq ha]

lemma play_band (hy : s.Center y) (ha : s.Wavy y a) :
    (s.chord y).pos a ∈ s.b.pocketBand :=
  h.band ((h.safe hy).region (h.pattern.window ha))

lemma w_eq (hy : s.Center y) (ha : s.Wavy y a) :
    s.w a = (s.scale ^ 2)⁻¹ • (s.chord y).w a := by
  rw [w, h.fill_eq hy ha.1, h.rollTo_eq ha]

lemma pol_eq (hy : s.Center y) (ha : s.Wavy y a) :
    s.pol a = s.scale⁻¹ • (s.chord y).pol a := by
  rw [pol, h.fill_eq hy ha.1, h.rollTo_eq ha]

lemma shine_eq (hy : s.Center y) (hl : s.Pure y l) :
    s.shine l = Signals.beam s.roof (s.highMark y l) := by
  rw [shine, h.fill_eq hy hl]
  rfl

lemma sw_eq (hy : s.Center y) (hl : s.Pure y l) :
    s.sw l = Signals.switch s.pat s.toThread y (s.highMark y l) := by
  rw [sw, h.fill_eq hy hl, h.switch hy]

lemma tag_eq (hy : s.Center y) (hl : s.Pure y a.1) (i) :
    s.tag i a = s.door a *
      (gate (s.highMark y a.1 / 8) * gate ((s.angle y a.1 - hub i) * 4)) := by
  rw [tag, h.fill_eq hy hl]

/-! ## Window estimates -/

lemma visit_mark (hy : s.Center y) {v : K → Launch K} (hv : Visit (2 * s.fee) v) :
    Visit 0 (fun t => s.highMark y (v t)) :=
  ((hv.crest (h.safe hy)).div h.price_dia.low).mono (by rw [sub_self])

lemma visit_angle (hy : s.Center y) {v : K → Launch K} (hv : Visit (2 * s.fee) v) :
    Visit 0 (fun t => s.angle y (v t)) :=
  (((((hv.at_ 1).div (bz_price (h.safe hy)).low).mul_c (unit_pos h.regular).val).div
    (by zprice [] : Low 0 (3 : K))).div h.price_circle.low).mono (by price [h.fees])

lemma sw_price (l : Launch K) : Price s.fee (s.sw l) := by
  refine h.cam.bound (fun y hy _ => ?_)
  exact ((h.set hy).mul (.smoothTransition _)).mono (by rw [add_zero])

section
variable [ElemTheory]

lemma sw_arc {v : K → Launch K} (hv : Visit (2 * s.fee) v) :
    Arc (fun t => s.sw (v t)) :=
  h.cam.arc ((hv.at_ 2).mono h.t2.le)
    (fun _ hy _ => (Arc.const _).mul ((h.visit_mark hy hv).up push_gap))

lemma sw_hol (l : Launch K) : Hol s.sw (disc (2 * s.fee) l) :=
  fun _ f d => h.sw_arc (.of_disc f d)

lemma door_arc {v : K → Coord K} (hv : Visit (2 * s.fee) v) :
    Arc (fun t => s.door (v t)) := by
  have u := (hv.snd.div (by zprice [h.price_ℓ] : Low s.fee (8 * s.ℓ))).mono
    (show 0 ≤ _ by price [h.fees])
  exact gate.hol _ u.arc (fun _ => u.high)

variable [ArcTheory]

lemma visit_sw {v : K → Launch K} (hv : Visit (2 * s.fee + s.buffer) v) :
    Visit (s.buffer + s.fee) (fun t => s.sw (v t)) :=
  (hv.comp (by price [h.fees]) (h.sw_hol _) (fun _ _ => h.sw_price _)).mono
    (by price [])

lemma visit_roll {v : K → Coord K} (hv : Visit p v) (hp : s.timeFee ≤ p) :
    Visit p (fun t => s.rollTo (v t)) :=
  hv.fst.pair (hv.snd.roll h.price_S hp)

lemma visit_z (hy : s.Center y) {v : K → Coord K} (hv : Visit p v)
    (hp : s.timeFee ≤ p) (d : s.cam.Near y ((v 0).1 2)) :
    Visit p (fun t => s.z y (v t)) :=
  (h.visit_roll hv hp).pos (h.safe hy) (h.window d) (h.early.le.trans hp)

lemma roll_arc {v : K → Coord K} (hv : Visit s.launchFee v)
    (d : s.cam.Near y ((v 0).1 2))
    {A R : Type} [Arcs A] [Reps A R] {f : Coord K → A}
    (r : Adapted s.broad (s.pat.window y) f) :
    Arc (fun t => f (s.rollTo (v t))) :=
  let u := (h.visit_roll hv h.start).mono h.early₂.le
  r.hol _ (h.window d) u.arc (fun _ => u.high)

end

end Order

/-! ## Rendering and uniform width -/

section
variable {A B D E : Type} [Arcs A] [Arcs B] [Prices A] [Reps A D] [Reps B E]

/-- Formulas of a given width: render and are analytic on those discs. -/
structure Form [Sub A] (p : ℝ) (f : A → B) (g : Hy (D → E)) : Prop where
  models : Models f g
  arc {v : K → A} : Visit p v → Arc (fun t => f (v t))

variable {f : A → B} {g : Hy (D → E)} {q : ℝ}

lemma Form.mono [Sub A] (h : Form p f g) (hq : p ≤ q) :
    Form q f g :=
  ⟨h.models, fun v => h.arc (v.mono hq)⟩

lemma Form.uni [AddCommGroup A] [Module K A] [Cart A] (h : Form p f g) : UniformZ p f :=
  ⟨⟨_, h.models⟩, fun _ _ v d => h.arc (.of_disc v d)⟩

lemma Form.snap [AddCommGroup A] [Module K A] [Cart A] (h : Form p f g)
    {ρ : Type} : UniformZ p (fun a : (ρ → K) × A => f a.2) where
  lifts := ⟨fun a => g a.2, fun _ _ _ hx => h.models trivial hx.snd⟩
  hol _ _ v d := h.arc (.of_disc v.snd (fun _ ht => (mem_disc.mp (d ht)).snd))

end

namespace Sound
open scoped ZoomCalc.ZRead

attribute [local zread] scientific_reads choose_reads

variable {r : Hy (Shop ℝ)} {ρ : K → Hy ℝ} (h : s.Sound r ρ)
  {lr : Hy (Launch ℝ)} {ar : Hy (Coord ℝ)}
include h

lemma dia_read : Reads s.dia r.dia := h.link.ℓ.pow 2

lemma l_read : Reads s.L r.L := (Reads.ofNat 1000).mul h.link.ℓ

lemma s_read : Reads s.S r.S := h.l_read.div h.link.χ h.ord.pos_χ.ne'

lemma h_read : Reads s.H r.H := h.link.χ.mul h.link.ℓ

lemma roll_read (ha : Reads a ar) : Reads (s.rollTo a) (r.rollTo ar) :=
  ha.fst.pair (roll_reads h.s_read ha.snd h.ord.pos_S.ne')

lemma z_read (hy : s.Center y) (ha : Reads a ar) (d : s.cam.Near y (a.1 2)) :
    Reads (s.z y a) (r.z (ρ y) ar) :=
  (h.link.ray hy).pos (h.ord.window d) (h.roll_read ha)

lemma crest_read (hy : s.Center y) (hl : Reads l lr) :
    Reads ((s.chord y).crest y l) ((r.chord (ρ y)).crest (ρ y) lr) :=
  ((hl.apply 2).sub (h.link.cam.read hy)).div (h.link.ray hy).bx (bx_pos (h.ord.safe hy)).ne'

lemma mark_read (hy : s.Center y) (hl : Reads l lr) :
    Reads (s.highMark y l) (r.highMark (ρ y) lr) :=
  (h.crest_read hy hl).div h.dia_read h.ord.pos_dia.ne'

lemma angle_read (hy : s.Center y) (hl : Reads l lr) :
    Reads (s.angle y l) (r.angle (ρ y) lr) := by
  unfold angle
  zread [hl, (h.link.ray hy).bz, unit_reads h.ord.regular h.link.ann, h.link.circle]
  · exact (bz_pos (h.ord.safe hy)).ne'
  · norm_num
  · exact h.ord.pos_circle.ne'

lemma door_read (ha : Reads a ar) : Reads (s.door a) (r.door ar) :=
  gate.reads (ha.snd.div ((Reads.ofNat 8).mul h.link.ℓ)
    (mul_ne_zero (by norm_num) h.ord.pos_ℓ.ne'))

lemma sw_read (hl : Reads l lr) : Reads (s.sw l) (r.sw lr) :=
  h.ord.cam.reads h.link.cam (hl.apply 2) (fun _ hy _ =>
    (h.link.set hy).mul (up_reads push_gap push_reads (h.mark_read hy hl)))

lemma q_read : Reads s.Q r.Q := by
  unfold Q calibrateQ
  zread [h.link.thread.scale, h.link.ℓ]
  exact h.ord.pos_L.ne'

lemma p_read : Reads s.P r.P := by
  unfold P calibrateP
  zread [h.link.thread.scale, h.link.ℓ, h.link.χ]
  exact pow_ne_zero _ h.ord.pos_L.ne'

lemma u_form (p : ℝ) : Form p s.u r.u where
  models _ _ _ hl := (h.link.thread.scale.pow 2).mul (hl.apply 0)
  arc v := (Arc.const _).mul (v.arc.apply 0)

variable [ElemTheory]

lemma center_form : Form s.launchFee s.center r.center where
  models _ _ _ hl := h.ord.cam.reads h.link.cam (hl.apply 2) (fun _ hy _ => h.link.cam.read hy)
  arc v := h.ord.cam.arc (v.at_ 2) (fun _ _ _ => .const _)

lemma azim_form : Form s.launchFee s.azim r.azim where
  models _ _ _ hl := h.ord.cam.reads h.link.cam (hl.apply 2) (fun _ hy _ => (h.link.ray hy).q)
  arc v := h.ord.cam.arc (v.at_ 2) (fun _ _ _ => .const _)

lemma tilt_form : Form s.launchFee s.tilt r.tilt where
  models := by
    intro l _ lr hl
    unfold tilt
    refine h.ord.cam.reads h.link.cam (hl.apply 2) (fun y hy _ => ?_)
    have g := h.link.ray hy
    unfold Chord.tilt
    zread [g.bz, g.by', g.bx]
  arc v := h.ord.cam.arc (v.at_ 2) (fun _ _ _ => .const _)

lemma crest_form : Form s.launchFee s.crest r.crest where
  models _ _ _ hl := h.ord.cam.reads h.link.cam (hl.apply 2) (fun _ hy _ => h.crest_read hy hl)
  arc v := h.ord.cam.arc (v.at_ 2) (fun _ hy _ => (v.crest (h.ord.safe hy)).arc)

lemma shine_form : Form (2 * s.fee) s.shine r.shine where
  models _ _ _ hl := h.ord.cam.reads h.link.cam (hl.apply 2) (fun _ hy _ =>
    lull_reads (beam_gap _) (beam_reads h.link.thread.roof) (h.mark_read hy hl))
  arc v := h.ord.cam.arc ((v.at_ 2).mono h.ord.t2.le)
    (fun _ hy _ => (h.ord.visit_mark hy v).lull (beam_gap _))

lemma knit_form : Form s.launchFee s.knit r.knit where
  models := by
    intro l _ lr hl
    unfold knit
    refine h.ord.cam.reads h.link.cam (hl.apply 2) (fun y hy _ => ?_)
    zread [h.link.loom hy, hl]
  arc v := h.ord.cam.arc (v.at_ 2) (fun y _ _ => v.arc.linear (s.loom y).mulVecLin)

lemma fine_form : Form s.launchFee s.fine r.fine where
  models := by
    intro l _ lr hl
    unfold fine
    refine h.ord.cam.reads h.link.cam (hl.apply 2) (fun y hy _ => ?_)
    zread [h.link.hem hy, hl]
  arc v := h.ord.cam.arc (v.at_ 2) (fun _ _ _ =>
    .sum fun i _ => (Arc.const _).mul (v.arc.apply i))

variable [ArcTheory]

lemma play_form : Form s.launchFee s.play r.play where
  models _ _ _ ha := h.ord.cam.reads h.link.cam (ha.fst.apply 2)
    (fun _ hy d => h.z_read hy ha d)
  arc v := h.ord.cam.arc (v.fst.at_ 2)
    (fun _ hy d => (h.ord.visit_z hy v h.ord.start d).arc)

lemma pos_form (e : Bool) : Form s.launchFee (s.pos e) (r.pos e) where
  models _ _ _ ha := h.ord.cam.reads h.link.cam (ha.fst.apply 2)
    (fun _ hy d => land_reads h.ord.regular h.link.ann (h.ord.z_band hy d) (.bool _)
      (h.z_read hy ha d))
  arc v := h.ord.cam.arc (v.fst.at_ 2)
    (fun _ hy d => arc_land h.ord.regular (h.ord.visit_z hy v h.ord.start d)
      (h.ord.cheap.trans h.ord.early₂.le) (h.ord.z_band hy d) e)

lemma w_form : Form s.launchFee s.w r.w where
  models _ _ _ ha :=
    ((h.link.thread.scale.pow 2).inv (pow_ne_zero _ h.ord.pos_scale.ne')).smul
      (h.ord.cam.reads h.link.cam (ha.fst.apply 2)
        (fun _ hy d => (h.link.ray hy).w (h.ord.window d) (h.roll_read ha)))
  arc v := .smul (.const _) (h.ord.cam.arc (v.fst.at_ 2)
    (fun _ hy d => h.ord.roll_arc v d (h.ord.safe hy).w_rate))

lemma pol_form : Form s.launchFee s.pol r.pol where
  models _ _ _ ha :=
    (h.link.thread.scale.inv h.ord.pos_scale.ne').smul
      (h.ord.cam.reads h.link.cam (ha.fst.apply 2)
        (fun _ hy d => (h.link.ray hy).pol (h.ord.window d) (h.roll_read ha)))
  arc v := .smul (.const _) (h.ord.cam.arc (v.fst.at_ 2)
    (fun _ hy d => h.ord.roll_arc v d (h.ord.safe hy).pol_rate))

lemma hinge_form : Form (2 * s.fee + s.buffer) s.hinge r.hinge where
  models _ _ _ ha :=
    up_reads h.ord.gap_hinge (h.h_read.neg.pair h.h_read) (ha.snd.sub (h.sw_read ha.fst))
  arc v :=
    ((v.snd.mono (by price [h.ord.fees])).sub (h.ord.visit_sw v.fst)).up h.ord.gap_hinge

lemma aperture_form {c : Cuts K} {e : Rim K} {cr : Hy (Cuts ℝ)} {er : Hy (Rim ℝ)}
    (hp : 2 * s.fee ≤ p) (g : Gaps c) (k : Gap p e) (rc : Reads c cr) (re : Reads e er) :
    Form p (s.aperture c e) (r.aperture cr er) where
  models _ _ _ ha :=
    (h.door_read ha).mul (h.ord.cam.reads h.link.cam (ha.fst.apply 2)
      (fun _ hy d => (lull_reads g rc (h.mark_read hy ha.fst)).mul
        (up_reads k re ((h.z_read hy ha d).apply 2))))
  arc v :=
    let d := h.ord.t2.le.trans hp
    (h.ord.door_arc (v.mono hp)).mul (h.ord.cam.arc ((v.mono d).fst.at_ 2)
      (fun _ hy b => ((h.ord.visit_mark hy (v.mono hp).fst).lull g).mul
        (((h.ord.visit_z hy v (h.ord.start.trans d) b).at_ 2).up k)))

variable {t : Taper K} {tr : Hy (Taper ℝ)}

lemma light_form (g : t.Clear s.pat p) (rt : t.Renders tr) :
    Form p (s.light t) (r.light tr) :=
  h.aperture_form g.1 (seat_gap _) (lower_gap g.2)
    (seat_reads h.link.thread.roof) (lower_reads rt)

lemma canvas_form (g : t.Clear s.pat p) (rt : t.Renders tr) :
    Form p (s.canvas t) (r.canvas tr) :=
  h.aperture_form g.1 (shell_gap _) (upper_gap g.2)
    (shell_reads h.link.thread.roof) (upper_reads rt)

lemma tag_form (i : Branch) :
    Form (2 * s.fee) (s.tag i) (r.tag i) where
  models := by
    intro a _ ar ha
    have b : Reads (hub i : K) (hub i) := by
      unfold hub
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact .zero
      · simp only [hi, ↓reduceIte]
        exact .div .one (.ofNat 2) (by norm_num)
    exact (h.door_read ha).mul (h.ord.cam.reads h.link.cam (ha.fst.apply 2)
      (fun _ hy _ =>
        (gate.reads ((h.mark_read hy ha.fst).div (.ofNat 8) (by norm_num))).mul
        (gate.reads (((h.angle_read hy ha.fst).sub b).mul (.ofNat 4)))))
  arc := by
    intro v hv
    unfold tag
    refine (h.ord.door_arc hv).mul (h.ord.cam.arc ((hv.fst.at_ 2).mono h.ord.t2.le)
      (fun y hy _ => ?_))
    have j := (h.ord.visit_mark hy hv.fst).div (by zprice [] : Low 0 (8 : K))
    have k := ((h.ord.visit_angle hy hv.fst).sub (.const (hub i))).mul_c
      (by zprice [] : Price 0 (4 : K))
    exact (j.gate (by norm_num)).arc.mul (k.gate (by norm_num)).arc

end Sound

/-! ## Winding rates

In normalized variables the joint width is zero-cost. -/

namespace Order
variable (h : s.Order)
include h

lemma pivot_window {x : K} (d : s.cam.Near y x) :
    (pivot x, 0) ∈ s.pat.window y :=
  ⟨(h.cam.near_price d).high h.early₂, .zero⟩

lemma peg_price [ArcTheory] (x : K) : Price 0 (s.peg x) :=
  h.cam.bound (fun _ hy d =>
    ((pivot_τ (h.safe hy) (h.cam.near_price d) h.early₂).div h.price_S.low).mono
      (by change 0 ≤ s.launchFee - s.broad - s.timeFee; price [h.fees]))

omit h in
lemma fade_tail (ha : gate (a.2 / s.S) = 0) (r : Chord K → Coord K → K) :
    s.fade r a = 1 := by
  rw [fade, ha, zero_mul, zero_add]

lemma tails (ha : ¬ Price (-0) a.2) : s.fiddle.dr a = 1 ∧ s.fiddle.dy a = 1 := by
  have g : gate ((s.live a).2 / s.S) = 0 := by
    change gate (a.2 * s.S / s.S) = 0
    rw [mul_div_cancel_right₀ _ h.pos_S.ne']
    rw [neg_zero] at ha
    exact by_contradiction fun e => ha (gate.small e)
  exact ⟨fade_tail g _, fade_tail g _⟩

omit h in
private lemma blend {x t : K} (g : t ∈ Set.Icc 0 1) (b : x ∈ Set.Icc 0.95 1.05) :
    t * (x - 1) + 1 ∈ Set.Icc 0.95 1.05 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b.1 g.1, g.2]
  · linarith only [mul_le_mul_of_nonneg_left b.2 g.1, g.2]

lemma fade_range (a : Coord K) (r : Chord K → Coord K → K)
    (ok : ∀ y, s.Center y → ∀ z ∈ s.pat.window y, r (s.chord y) z ∈ Set.Icc 0.95 1.05) :
    s.fade r a ∈ Set.Icc 0.95 1.05 := by
  unfold fade Cam.fill
  split
  · rw [mul_zero, zero_add]; constructor <;> norm_num
  · rename_i y e
    obtain ⟨hy, d⟩ := h.cam.yes e
    rw [smul_eq_mul, ← mul_assoc]
    refine blend ?_ (ok y hy _ (h.window d))
    exact ⟨mul_nonneg (gate.box _).1 (gate.box _).1,
      (mul_le_of_le_one_left (gate.box _).1 (gate.box _).2).trans (gate.box _).2⟩

omit h in
private lemma speeds_of_box {d g : K} (hd : d ∈ Set.Icc 0.95 1.05) (hg : g ∈ Set.Icc 0.95 1.05) :
    Fiddle.Speeds 0 0 d g := by
  have pd : ExactPrice 0 d := by zprice +sign [hd.1, hd.2]
  have pg : ExactPrice 0 g := by zprice +sign [hg.1, hg.2]
  have pr : ExactPrice 0 (g / d) := by zprice [pd, pg]
  exact ⟨lt_of_lt_of_le (by norm_num) hd.1, lt_of_lt_of_le (by norm_num) hg.1,
    (neg_zero (G := ℝ)).symm ▸ pd.price, (neg_zero (G := ℝ)).symm ▸ pg.price,
    pd.low, pg.low, pr.price, pr.low⟩

lemma speeds (a : Coord K) : Fiddle.Speeds 0 0 (s.fiddle.dr a) (s.fiddle.dy a) :=
  speeds_of_box (h.fade_range _ _ (fun _ hy _ d => (h.safe hy).dτ_bound d))
    (h.fade_range _ _ (fun _ hy _ d =>
      Set.Icc_subset_Icc (by norm_num) (by norm_num) ((h.safe hy).ht_bound d)))

lemma fiddle_legal [ArcTheory] : s.fiddle.Legal 0 0 where
  anchor l := by rw [neg_zero]; exact h.peg_price _
  speeds := h.speeds
  tails := h.tails
  plus _ := ⟨zero_le_one, le_rfl⟩
  minus _ := ⟨zero_le_one, le_rfl⟩
  antitone_plus _ := antitone_const
  monotone_minus _ := monotone_const

section
variable [ArcTheory] [ElemTheory]

omit [ArcTheory] in
lemma peg_arc {x : K → K} (v : Visit s.launchFee x) :
    Arc (fun t => s.peg (x t)) := by
  refine h.cam.arc v (fun y hy d => ?_)
  have u := (v.pivot.pair (.const (0 : K))).mono h.early₂.le
  simp only [div_eq_mul_inv]
  exact ((h.safe hy).τ_rate.hol _ (h.pivot_window d)
    u.arc (fun _ => u.high)).mul (.const _)

lemma fade_arc (r : Chord K → Coord K → K)
    (ok : ∀ y, s.Center y → Adapted s.broad (s.pat.window y) (r (s.chord y)))
    {a : K → Coord K} (v : Visit 0 a) : Arc (fun t => s.fade r (s.live (a t))) := by
  have l : Visit s.launchFee (fun t => (s.live (a t)).1) :=
    (((v.fst.at_ 2).mul_c h.cam.price.price).mono (by rw [zero_add])).pivot
  have w : Visit s.timeFee (fun t => (s.live (a t)).2) :=
    (v.snd.mul_c h.price_S.price).mono (by rw [zero_add])
  have u := (h.visit_roll ((l.mono h.start).pair w) le_rfl).mono h.early.le
  exact (((w.div h.price_S.low).gate (by price [])).arc.mul
    (h.cam.arc (l.at_ 2) (fun _ hy d =>
      ((ok _ hy).hol _ (h.window d) u.arc (fun _ => u.high)).sub (.const 1)))).add
        (.const 1)

end

end Order

namespace Sound

variable {r : Hy (Shop ℝ)} {ρ : K → Hy ℝ} (h : s.Sound r ρ)
  {lr : Hy (Launch ℝ)} {ar : Hy (Coord ℝ)}
include h

lemma peg_read {x : K} {xr : Hy ℝ} (v : Reads x xr) : Reads (s.peg x) (r.peg xr) :=
  h.ord.cam.reads h.link.cam v (fun _ hy d =>
    ((h.link.ray hy).τ (h.ord.pivot_window d) ((pivot_reads v).pair .zero)).div
      h.s_read h.ord.pos_S.ne')

lemma live_read (v : Reads a ar) : Reads (s.live a) (r.live ar) :=
  (pivot_reads ((v.fst.apply 2).mul h.link.cam.B)).pair (v.snd.mul h.s_read)

lemma fade_read {f : Chord K → Coord K → K} {g : Hy (Chord ℝ → Coord ℝ → ℝ)}
    (ok : ∀ y, s.Center y → ModelsOn (f (s.chord y)) (g (r.chord (ρ y))) (s.pat.window y))
    (v : Reads a ar) : Reads (s.fade f a) (r.fade g ar) :=
  ((gate.reads (v.snd.div h.s_read h.ord.pos_S.ne')).mul
    (h.ord.cam.reads h.link.cam (v.fst.apply 2)
      (fun _ hy d => ((ok _ hy) (h.ord.window d) (h.roll_read v)).sub .one))).add .one

variable [ArcTheory] [ElemTheory]

omit [ArcTheory] in
lemma anchor_form : Form 0 s.fiddle.anchor r.fiddle.anchor where
  models _ _ _ v := h.peg_read ((v.apply 2).mul h.link.cam.B)
  arc v := h.ord.peg_arc (((v.at_ 2).mul_c h.ord.cam.price.price).mono (by rw [zero_add]))

lemma dr_form : Form 0 s.fiddle.dr r.fiddle.dr where
  models _ _ _ v := h.fade_read (fun _ hy => (h.link.ray hy).dτ) (h.live_read v)
  arc v := h.ord.fade_arc _ (fun _ hy => (h.ord.safe hy).dτ_rate) v

lemma dy_form : Form 0 s.fiddle.dy r.fiddle.dy where
  models _ _ _ v := h.fade_read (fun _ hy => (h.link.ray hy).ht) (h.live_read v)
  arc v := h.ord.fade_arc _ (fun _ hy => (h.ord.safe hy).ht_rate) v

lemma fiddle_render : s.fiddle.Renders r.fiddle :=
  ⟨h.anchor_form.models, h.dr_form.models, h.dy_form.models, .const .one, .const .one⟩

/-- Zero-cost winding. -/
lemma quality : Fiddle.Quality 0 0 (fun _ : Unit → K => s.fiddle) where
  nonneg := le_rfl
  legal _ := h.ord.fiddle_legal
  anchor := h.anchor_form.snap
  dr := h.dr_form.snap
  dy := h.dy_form.snap
  plus := ⟨.const (1 : K), fun _ => .const (1 : K)⟩
  minus := ⟨.const (1 : K), fun _ => .const (1 : K)⟩

end Sound

/-! ## Final rendering, given recovery of inverse branches -/

def warpRaw (r : Shop ℝ) (m : Fiddle.Renderer) := r.warpWith (m.warp r.fiddle)

def legRaw (r : Shop ℝ) (m : Fiddle.Renderer) := r.legWith (m.leg r.fiddle)

def wingRaw (r : Shop ℝ) (m : Fiddle.Renderer) (t : Taper ℝ) (c : Chart ℝ) : Wing ℝ :=
  r.build t c (r.warpRaw m) (r.legRaw m)

def wing (s : Shop K) (t : Taper K) (c : Chart K) : Wing K :=
  s.build t c s.warp s.leg

namespace Sound

variable {r : Hy (Shop ℝ)} {ρ : K → Hy ℝ} (h : s.Sound r ρ)
  {lr : Hy (Launch ℝ)} {ar : Hy (Coord ℝ)}
include h

lemma key_read (hl : Reads l lr) : Reads (s.key l) (r.key lr) :=
  pivot_reads ((hl.apply 2).div h.link.cam.B h.ord.cam.pos.ne')

lemma af_read (ha : Reads a ar) : Reads (s.af a) (r.af ar) :=
  (h.key_read ha.fst).pair (ha.snd.div h.s_read h.ord.pos_S.ne')

lemma sl_read (ha : Reads a ar) : Reads (s.sl a) (r.sl ar) :=
  (h.key_read ha.fst).pair (ha.snd.mul h.link.χ)

lemma delay_read {n : Hy (Warp ℝ)} (hn : s.fiddle.warp.Renders n) (ha : Reads a ar) :
    Reads (s.delay s.fiddle.warp a) (r.delay n ar) :=
  ((hn.aff.reads_univ (h.sl_read ha)).mul h.s_read).sub (h.sw_read ha.fst)

/-- Normalized rendering correctness needed of a Fiddle renderer here. -/
def Plays (s : Shop K) (r : Hy (Shop ℝ)) (m : Fiddle.Renderer) : Prop :=
  s.fiddle.warp.Renders (m.warp r.fiddle) ∧ Models s.fiddle.leg (m.leg r.fiddle)

variable {m : Fiddle.Renderer} (hm : Plays s r m)
include hm

lemma warp_render : s.warp.Renders (r.warpRaw m) := by
  have n := hm.1
  exact {
    slope := fun _ _ _ ha =>
      (n.slope.reads_univ (h.af_read ha)).div h.link.χ h.ord.pos_χ.ne'
    aff := fun _ _ _ ha => (n.aff.reads_univ (h.sl_read ha)).mul h.s_read
    g := fun _ _ _ ha => (n.g.reads_univ (h.sl_read ha)).div h.link.χ h.ord.pos_χ.ne'
    plus := fun _ _ _ ha => dn_reads h.ord.gap_plus
      (h.h_read.pair ((Reads.ofNat 2).mul h.h_read)) (h.delay_read n ha)
    minus := fun _ _ _ ha => up_reads h.ord.gap_minus
      (((Reads.ofNat 2).mul h.h_read).neg.pair h.h_read.neg) (h.delay_read n ha) }

lemma leg_model : Models s.leg (r.legRaw m) := by
  have g := hm.2
  exact fun _ _ _ ha =>
    (g.reads_univ (h.sl_read ha)).div (h.link.χ.pow 2) (pow_ne_zero _ h.ord.pos_χ.ne')

variable [ArcTheory] [ElemTheory] {t : Taper K} {tr : Hy (Taper ℝ)}
  {c : Chart K} {cr : Hy (Chart ℝ)}

lemma wing_render (clear : s.Clear t p) (rt : t.Renders tr) (rc : c.Renders cr) :
    (s.wing t c).Renders (r.wingRaw m tr cr) where
  chart := rc
  warp := h.warp_render hm
  leg := h.leg_model hm
  theta := .const .zero
  shine := h.shine_form.models
  canvas := (h.canvas_form clear rt).models
  hinge := h.hinge_form.models
  skew := .const .zero
  unskew := .const .zero
  drift := .const .zero
  undrift := .const .zero
  knit := h.knit_form.models
  fine := h.fine_form.models
  u _ _ _ v := (h.u_form 0).models.reads_univ v.snd
  q := .const h.q_read
  p := .const h.p_read
  w _ _ _ v := h.w_form.models.reads_univ v.snd
  pol _ _ _ v := h.pol_form.models.reads_univ v.snd

lemma render (clear : s.Clear t p) (rt : t.Renders tr) (rc : c.Renders cr) :
    (s.spindle (s.wing t c)).Renders (r.spindle (r.wingRaw m tr cr)) where
  wing := h.wing_render hm clear rt rc
  play := h.play_form.models
  center := h.center_form.models
  crest := h.crest_form.models
  azim := h.azim_form.models
  tilt := h.tilt_form.models
  first := h.link.thread.ribbon.first
  step := h.link.thread.ribbon.step

end Sound

/-! ## Checking calibration

On each short chord the rates match the local calibration. Denote the
primitive of half the inverse screen by w and use Δ for 11 - 00.
Then in unscaled affine time:

* proxy slope τ/S
* value Y=(tr w)/S
* dual phase X=χΔw/S²

Thus dX=(τ/S)dY by definition of τ. In normalized time,
dY/dt is simply ht.
-/

namespace Order
variable (h : s.Order)
include h

lemma key_B (l : Launch K) : s.key l 2 * s.cam.B = l 2 :=
  div_mul_cancel₀ _ h.cam.pos.ne'

lemma anchor_key (hy : s.Center y) (hl : s.Pure y l) :
    s.fiddle.anchor (s.key l) = (s.chord y).τ (l, 0) / s.S := by
  change s.peg (s.key l 2 * s.cam.B) = _
  obtain ⟨t, z, e⟩ := pivot_slide (h.safe hy) l
  rw [h.key_B, peg, h.fill_eq hy hl, ← e,
    (h.safe hy).τ_slide (h.pattern.window ⟨hl, .zero⟩)]

lemma fade_exact (hy : s.Center y) (ha : s.Wavy y a) (r : Chord K → Coord K → K) :
    s.fade r a = r (s.chord y) a := by
  have g : gate (a.2 / s.S) = 1 := gate.high (by
    zprice [(show Price s.fee a.2 from ha.2), h.price_S, h.tl])
  rw [fade, g, one_mul, h.fill_eq hy ha.1, h.rollTo_eq ha, sub_add_cancel]

lemma rates_key (hy : s.Center y) {t : K} (ha : s.Wavy y (l, t * s.S)) :
    s.fiddle.dr (s.key l, t) = (s.chord y).dτ (l, t * s.S) ∧
    s.fiddle.dy (s.key l, t) = (s.chord y).ht (l, t * s.S) := by
  simp only [fiddle, live, h.key_B]
  obtain ⟨t', z, e⟩ := pivot_slide (h.safe hy) l
  have d := wavy_slide ha (s.chord y) t' z
  have b := h.pattern.window ha
  rw [← e, h.fade_exact hy d, h.fade_exact hy d]
  exact ⟨(h.safe hy).dτ_slide b _ _, (h.safe hy).ht_slide b _ _⟩

lemma earlier (ha : s.Wavy y a) {t : K} (ht : t ∈ Set.uIcc 0 (s.af a).2) :
    s.Wavy y (a.1, t * s.S) := by
  refine ⟨ha.1, ?_⟩
  have d : |t| ≤ |a.2 / s.S| := by
    change t ∈ Set.uIcc 0 (a.2 / s.S) at ht
    rcases Set.mem_uIcc.mp ht with h|h
    · exact (abs_of_nonneg h.1).le.trans (h.2.trans (le_abs_self _))
    · exact (abs_of_nonpos h.2).le.trans ((neg_le_neg h.1).trans (neg_le_abs _))
  change Price s.fee (t * s.S)
  zprice +sign [d, (show Price s.fee a.2 from ha.2), h.price_S]

variable (s) in
def markY : Mat2 K →ₗ[K] K where
  toFun m := (m 0 0 + m 1 1) / s.S
  map_add' _ _ := by simp only [Matrix.add_apply]; ring
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable (s) in
def markX : Mat2 K →ₗ[K] K where
  toFun m := s.d.χ * (m 1 1 - m 0 0) / s.S ^ 2
  map_add' _ _ := by simp only [Matrix.add_apply]; ring
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma mark_rate (hy : s.Center y) (ha : a ∈ s.pat.window y) :
    let c := s.chord y
    markY s (s.S • difZ c.w a (0, 1)) = c.ht a ∧
    markX s (s.S • difZ c.w a (0, 1)) = c.τ a / s.S * c.ht a := by
  dsimp only
  have ht := (h.safe hy).ht ha
  have ht0 : 0 < (s.chord y).ht a :=
    lt_of_lt_of_le (by norm_num) ((h.safe hy).ht_bound ha).1
  rw [ht] at ht0
  rw [(h.safe hy).dif_w ha, (h.safe hy).τ ha, ht]
  generalize ((s.chord y).screen s.pat a)⁻¹ = G at *
  have ht' : G 0 0 + G 1 1 ≠ 0 := (div_pos_iff_of_pos_right (by norm_num)).mp ht0 |>.ne'
  have hs := h.pos_S.ne'
  simp only [markY, markX, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul]
  rw [show s.pat.d.χ = s.d.χ by rfl]
  constructor <;> field_simp

variable [ArcTheory]

omit h in
lemma dif_live {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Coord K → A} {t : K} (hf : HolAt f (l, t * s.S)) :
    HasDifZ (fun z => f (l, z * s.S)) t 1 (s.S • difZ f (l, t * s.S) (0, 1)) := by
  have m := (HolAt.id (x := t)).mul (.const s.S)
  have k := (HolAt.const l).pair m
  have e : difZ (fun z => (l, z * s.S)) t 1 = s.S • ((0, 1) : Coord K) := by
    rw [(HolAt.const l).difZ_pair m, difZ_const, HolAt.id.difZ_mul (.const _), difZ_id, difZ_const]
    simp
  have d := (HolAt.comp (f := fun z => (l, z * s.S)) hf k).hasDifZ 1
  rw [HolAt.difZ_comp (f := fun z => (l, z * s.S)) hf k, e, hf.difZ_dir_smul] at d
  exact d

lemma match_fiddle (hy : s.Center y) (ha : s.Wavy y a) :
    s.fiddle.Match (s.af a)
      (fun z => (s.chord y).τ (a.1, z * s.S) / s.S)
      (fun z => markY s ((s.chord y).w (a.1, z * s.S)))
      (fun z => markX s ((s.chord y).w (a.1, z * s.S))) := by
  let I := Set.uIcc 0 (s.af a).2
  have u (t) (ht : t ∈ I) := h.pattern.window (h.earlier ha ht)
  have d (t) (ht : t ∈ I) := h.rates_key hy (h.earlier ha ht)
  have g := h.safe hy
  have z := g.w_zero (h.pattern.labels ha.1)
  have k : LiftsOn (fun t => (a.1, t * s.S)) I := .pair (.const _) (.mul .id (.const _))
  have w := g.toOptic.w_rate.lifts.comp k (fun _ => u _)
  have df (t) (ht : t ∈ I) := dif_live
    (show HolAt (s.chord y).w (a.1, t * s.S) from ⟨_, g.w_rate.hol _ (u t ht)⟩)
  refine {
    lifts_r := ?_
    lifts_y := w.linear _
    lifts_x := w.linear _
    anchor := by rw [zero_mul]; exact (h.anchor_key hy ha.1).symm
    y_zero := by rw [zero_mul, z, map_zero]
    x_zero := by rw [zero_mul, z, map_zero]
    r := ?_
    y := ?_
    x := ?_ }
  · simp only [div_eq_mul_inv]
    exact (g.τ_rate.lifts.comp k (fun _ => u _)).mul (.const _)
  all_goals
    intro t ht
    rw [show (s.af a).1 = s.key a.1 by rfl]
  · have D := dif_live
      (show HolAt (s.chord y).τ (a.1, t * s.S) from ⟨_, g.τ_rate.hol _ (u t ht)⟩)
    rw [g.toReady.dτ (u t ht)] at D
    have E := D.linear (LinearMap.mulRight K s.S⁻¹)
    rw [LinearMap.mulRight_apply, smul_eq_mul, mul_comm s.S, mul_inv_cancel_right₀ h.pos_S.ne'] at E
    simp only [div_eq_mul_inv, (d t ht).1]
    exact E
  · rw [(d t ht).2, ← (h.mark_rate hy (u t ht)).1]
    exact (df t ht).linear _
  · rw [(d t ht).2, ← (h.mark_rate hy (u t ht)).2]
    exact (df t ht).linear _

omit [ArcTheory] in
lemma pair_q (m : Mat2 K) :
    Wing.pair ((s.scale ^ 2)⁻¹ • m) s.Q = (m 0 0 + m 1 1) / s.L := by
  simp [Wing.pair, Q, calibrateQ, Fin.sum_univ_two]
  have hs := h.pos_scale.ne'
  unfold L
  have hl := h.pos_ℓ.ne'
  field_simp

omit [ArcTheory] in
lemma pair_p (m : Mat2 K) :
    Wing.pair ((s.scale ^ 2)⁻¹ • m) s.P =
      s.d.χ * (m 1 1 - m 0 0) / s.L ^ 2 := by
  simp [Wing.pair, P, calibrateP, Fin.sum_univ_two]
  have hs := h.pos_scale.ne'
  unfold L
  have hl := h.pos_ℓ.ne'
  field_simp
  ring

omit [ArcTheory] in
lemma sl_bend (a : Coord K) :
    s.sl (s.warp.bend a) = s.fiddle.warp.bend (s.af a) :=
  Prod.ext rfl (div_mul_cancel₀ _ h.pos_χ.ne')

lemma calibration (g : s.fiddle.Rich 0)
    (hy : s.Center y) (ha : s.Wavy y a) :
    s.warp.slope a = (s.chord y).τ a / s.L ∧
    Wing.pair (s.w a) s.Q = s.warp.g (s.warp.bend a) ∧
    Wing.pair (s.w a) s.P =
      s.warp.slope a * s.warp.g (s.warp.bend a) - s.leg (s.warp.bend a) := by
  have b : (a.1, (s.af a).2 * s.S) = a :=
    Prod.ext rfl (div_mul_cancel₀ _ h.pos_S.ne')
  have d := g.calibrate (h.match_fiddle hy ha)
  rw [b] at d
  have sc (t : K) : (t / s.S) / s.d.χ = t / s.L := by
    rw [div_div, S, div_mul_cancel₀ _ h.pos_χ.ne']
  refine ⟨(congrArg (· / s.d.χ) d.1.symm).trans (sc _), ?_, ?_⟩
  · rw [h.w_eq hy ha, h.pair_q]
    change _ = s.fiddle.warp.g (s.sl (s.warp.bend a)) / s.d.χ
    rw [h.sl_bend, ← d.2.1]
    exact (sc _).symm
  · rw [h.w_eq hy ha, h.pair_p]
    change _ = s.fiddle.warp.slope (s.af a) / s.d.χ *
      (s.fiddle.warp.g (s.sl (s.warp.bend a)) / s.d.χ) -
      s.fiddle.leg (s.sl (s.warp.bend a)) / s.d.χ ^ 2
    rw [h.sl_bend, div_mul_div_comm, ← sq, ← sub_div, ← d.2.2]
    change _ = (_ / s.S ^ 2) / _
    rw [div_div, ← mul_pow, S, div_mul_cancel₀ _ h.pos_χ.ne']

end Order
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
