module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BHardPixel

/-!
# Windows for hard and mask pixels

Put windows on the posed spots. The hard plan uses windows for
the permissible nonzero labels; the mask plan does something similar
for the scalar frequencies on the mask clock. The plans also demand
amplitude holomorphicity on strips, on top of requirements like the
frequency range and the mode footprint constraints.

Each window can see across an entire portion of a ruling in the
brighter part of the aperture, enough for both forward and backward
rail operations, and it includes a whole range of transverse offsets
for the pose chart. The same pixel formula thus shows up through a large
part of the patch. Some fields, like phase and density, are specific to
the window/user's frame rather than built into the buttons. For example
the signed density for calibrating the response uses both the chart's
orientation and the nominal metric volume; in the pixel formula for
boosting source fields only the latter shows up.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Axis ZoomCalc DSL PoseChart
open scoped Matrix

variable [Zoom]

namespace Pen.Armor

/-- Panel of transverse offsets used in the window. -/
def span (k : Key) : Set (Launch K) :=
  {ζ | High (-k.w 113000) ζ}

/-- A strip for amplitude holomorphicity in an Armor window. -/
def strip (k : Key) (t : K) : Set K4 :=
  {y | trans y ∈ span k ∧ y 3 ∈ disc (k.w 104000) t}

def StripSoft (k : Key) (w : Window) (g : K4 → KC) : Prop :=
  ∀ y ∈ w.S, Hol (fun z => (w.e z)⁻¹ * g (w.chart z)) (strip k (y 3))

end Pen.Armor

/-! ## Motion in a pose chart -/

namespace Wing

def PinOk (w : Wing K) (l : Launch K) (b : Bool) (t : K) : Prop :=
  w.canvas (l, t) = 1 ∧ w.latch l t = if b then 1 else 0

open Classical in
/-- Locations for pinning the hinge. -/
def placePin (w : Wing K) (l : Launch K) (pin : Bool → K) (b : Bool) : K :=
  if w.PinOk l b (pin b) then pin b else Classical.epsilon (w.PinOk l b)

end Wing

namespace PoseChart

variable (c : PoseChart)

/-- Portion of the ruling used for motion. -/
def times : Set K :=
  {t | SlotAperture.ShadeLE 0.2 (c.f.canvas (c.l, t))}

def domain (k : Pen.Key) : Set K4 :=
  {y | trans y ∈ Pen.Armor.span k ∧ y 3 ∈ c.times}

def slide (y : K4) (t : K) : K4 :=
  y + axis (t - y 3)

def switch (y : K4) : K :=
  c.f.hinge (c.a y)

def taper (y : K4) : K :=
  c.f.fringe (c.a y)

def endpt (pin : Bool → K) (y : K4) : Bool → K :=
  c.f.placePin (c.L (trans y)) pin

/-- Rail for each point. Aimed at endpoints flush with the two sides
of the hinge transition and in the clearer part of the canvas
(exact choice doesn't matter). -/
def rail (pin : Bool → K) (y : K4) : Rail where
  now := y 3
  curve := slide y
  left := c.endpt pin y false
  right := c.endpt pin y true
  switch := c.f.latch (c.L (trans y))
  domain := c.times

theorem trans_slide (y : K4) (t : K) :
    trans (slide y t) = trans y := by
  change trans y + trans (axis _) = _
  rw [trans_axis, add_zero]

theorem slide_end (y : K4) (t : K) : slide y t 3 = t := by
  rw [slide, Pi.add_apply, axis_end, add_sub_cancel]

theorem slide_self (y : K4) : slide y (y 3) = y := by
  rw [slide, sub_self, axis, Pi.single_zero, add_zero]

theorem rail_switch (pin : Bool → K) (y : K4) (t : K) :
    (c.rail pin y).switch t = c.switch (slide y t) := by
  rw [switch, a, trans_slide, slide_end]
  rfl

theorem endpt_slide (pin : Bool → K) (y : K4) (t : K) :
    c.endpt pin (slide y t) = c.endpt pin y := by
  rw [endpt, endpt, trans_slide]

theorem endpt_axis (pin : Bool → K) (t : K) (b : Bool) (h : c.f.PinOk c.l b (pin b)) :
    c.endpt pin (axis t) b = pin b := by
  rw [endpt, trans_axis, L_zero, Wing.placePin, ite_eq_left h]

end PoseChart

namespace Pen.Armor

variable {s : Staff}

/-! ## Individual windows -/

/-- Enough to aim a posing-chart window: use this flavor on the stated
wing, at the given spot. -/
structure Aim (s : Staff) where
  e : Bool
  f : Flavor s
  q : Spot
  /-- Preferred pin locations for the hinge (both sides). -/
  pin : Bool → K

/-- Admissible for window estimates (we haven't restricted the hard
label by the test range here). -/
def Flavor.allowed (k : Key) : Flavor s → Prop
  | .hard i h => h ≠ 0 ∧ s.Takes i h
  | .mask j => Alive k j

def Flavor.present (p : Snap s K) (e : Bool) (q : Spot) : Flavor s → Prop
  | .hard i _ => p.live e i q
  | .mask _ => p.face e q

namespace Aim

variable (a : Aim s) (k : Key) (p : Snap s K)

structure Valid : Prop where
  allowed : a.f.allowed k
  present : a.f.present p a.e a.q

def chart : PoseChart where
  f := p.wing a.e
  z := a.q.z
  l := a.q.l
  β := a.f.β p.mill

/-- Mask evaluated in the pose chart. -/
def mask (y : K4) : K :=
  (a.chart p).mask p.mill.toDials.ratio (trans y)

/-- The same settings of both scalar clocks as at `a.q`. -/
def move (y : K4) : Spot :=
  ((a.chart p).Z y, (a.chart p).a y, p.clkM a.e a.q + a.mask p y)

/-- Static model on the window. We continue the moments of the
anchor spot throughout. -/
def payload (y : K4) : Pixel KC :=
  (sheet p 0 a.e (a.move p y)).pixel 0 (a.f.β p.mill) (a.f.ν p.mill) (a.f.vel p.mill)
    (a.f.model p a.e a.q) (a.f.shadow p.mill)

/-- Oscillation stripped by the window. -/
def wave (y : K4) : KC :=
  match a.f with
  | .hard i h => p.rep a.e i h (a.move p y)
  | .mask j => KC.wave (j * a.mask p y)

/-- Hard wave-number, incorporating payment for the whole canonical voice. -/
def hardK (y : K4) : K4 :=
  let m := a.f.adjusted p a.e a.q
  SW.Rosen.vec m.a m.T 0 + fun i =>
    contract (difZ (a.chart p).w y (Pi.single i 1)) m.L

def maskK (y : K4) : K4 :=
  fun i => difZ (a.mask p) y (Pi.single i 1) / p.mill.n

def waveK : K4 → K4 :=
  match a.f with
  | .hard .. => a.hardK p
  | .mask .. => a.maskK p

open Classical in
def window : Window where
  secular := decide a.f.secular
  fee := k.w 110000
  rate := k.w 110000
  speed := Classical.epsilon (fun r : ℝ => ExactPrice (-r) (a.f.ν p.mill))
  S := (a.chart p).domain k
  chart := (a.chart p).hit
  scale := KC.ofK (((a.f.β p.mill) ^ 2)⁻¹)
  e := a.wave p
  n := KC.ofK (a.f.ν p.mill)
  k y := KC.cvec (a.waveK p y)
  m y := (a.payload p y).m
  u y := (a.payload p y).u
  p y := (a.payload p y).p
  v y := (a.payload p y).v
  vol y := KC.ofK ((a.chart p).density p.nom y)
  h y := (a.payload p y).h
  amp y := (a.payload p y).amp
  b y := (a.payload p y).b
  rail y := some ((a.chart p).rail a.pin y)
  socket := 0
  taper y := KC.ofK ((p.wing a.e).fringe ((a.chart p).a y))
  fine := 1
  fineTT := 1

/-! ## Window kinematics -/

theorem move_axis (t : K) :
    a.move p (axis t) = a.q.slide t := by
  rw [move, Z_axis, a_axis, mask, trans_axis, PoseChart.mask, L_zero, offset_zero]
  rw [Snap.clkM]
  simp only [chart, sub_add_cancel]
  rfl

theorem move_anchor :
    a.move p (axis a.q.r) = a.q := by rw [move_axis]; rfl

theorem clkT_move (y : K4) :
    p.clkT a.e (a.move p y) = p.clkT a.e a.q := by
  let t := (p.wing a.e).theta
  let l := (a.move p y).l
  change Wing.sign a.e * (a.q.z + (t l - t a.q.l) - t l) = Wing.sign a.e * (a.q.z - t a.q.l)
  exact congrArg _ (by ring)

theorem clkM_move (y : K4) :
    p.clkM a.e (a.move p y) = p.clkM a.e a.q :=
  add_sub_cancel_right _ _

theorem move_slide (y : K4) (t : K) :
    a.move p (slide y t) = (a.move p y).slide t := by
  rw [move, mask, PoseChart.a, Z, trans_slide, slide_end]
  rfl

open Classical in
theorem window_secular : (a.window k p).secular = true ↔ a.f.secular := decide_eq_true_iff

theorem window_rail (y : K4) : (a.window k p).rail y = some ((a.chart p).rail a.pin y) := rfl

theorem window_chart (y : K4) : (a.window k p).chart y = p.hit a.e (a.move p y) := rfl

theorem window_anchor : (a.window k p).chart (axis a.q.r) = p.hit a.e a.q := by
  rw [window_chart, move_anchor]

theorem Valid.face {a : Aim s} {k : Key} {p : Snap s K} (h : a.Valid k p) :
    p.face a.e a.q := by
  have := h.present
  revert this
  cases a.f
  · exact fun h => h.1
  · exact id

theorem mem_domain_anchor (h : p.face a.e a.q) :
    axis a.q.r ∈ (a.window k p).S := by
  constructor
  · rw [trans_axis]
    exact High.zero
  · rw [axis_end]
    exact h.canvas

end Aim

/-! ## Plans -/

variable (k : Key) (p : Snap s K)

def makePlan {ι : Type} [Finite ι] (r : Set (Clock ι))
    (face : Clock ι → Set K4) (win : Clock ι → Set Window) : Plan ι where
  Λ := {Λ | Price (-k.w 0) Λ}
  range := r
  face := face
  windows := win
  extra f := ∀ κ ∈ r, CartInt κ → ∀ w ∈ win κ, StripSoft k w (Clock.mode f κ)

def hWindows (ct cm : K) (h : Label) : Set Window :=
  {w | ∃ e i, s.Takes i h ∧ ∃ q,
    p.live e i q ∧ IntK (ct - p.clkT e q) ∧ IntK (cm - p.clkM e q) ∧
    ∃ pin, w = Aim.window ⟨e, .hard i h, q, pin⟩ k p}

def mWindows (ct j : K) : Set Window :=
  {w | ∃ e q, p.face e q ∧ IntK (ct - p.clkT e q) ∧
    ∃ pin, w = Aim.window ⟨e, .mask j, q, pin⟩ k p}

open Label (band band_injective whole_band)

def hPlan (ct cm : K) : Plan (Fin 23) :=
  makePlan k (band '' {h | Active p.mill.tests h})
    (fun κ => {x | ∃ h, κ = band h ∧ p.hardFace h x ct cm})
    (fun κ => {w | ∃ h, κ = band h ∧ w ∈ hWindows k p ct cm h})

def mPlan (ct : K) : Plan (Fin 1) :=
  makePlan k {κ | Alive k (κ 0)}
    (fun _ => {x | p.maskFace x ct})
    (fun κ => mWindows k p ct (κ 0))

def hHorn (ct cm : K) : Horn (Fin 23) :=
  Button.horn (hButton p ct cm)

def mHorn (ct : K) : Horn (Fin 1) :=
  Button.horn (mButton p ct)

/-! ## Convenient field formulas -/

theorem hPlan_has (ct cm : K) (κ : Clock (Fin 23)) :
    (hPlan k p ct cm).Has κ ↔ ∃ h, Active p.mill.tests h ∧ κ = band h := by
  constructor
  · rintro ⟨-, h, ha, rfl⟩
    exact ⟨h, ha, rfl⟩
  · rintro ⟨h, ha, rfl⟩
    exact ⟨whole_band h, h, ha, rfl⟩

theorem hPlan_has_band (ct cm : K) (h : Label) :
    (hPlan k p ct cm).Has (band h) ↔ Active p.mill.tests h := by
  rw [hPlan_has]
  constructor
  · rintro ⟨_, ha, e⟩
    exact band_injective e ▸ ha
  · exact fun ha => ⟨_, ha, rfl⟩

theorem mPlan_has (ct : K) (κ : Clock (Fin 1)) :
    (mPlan k p ct).Has κ ↔ Alive k (κ 0) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro ⟨i, j⟩
  obtain rfl : i = 0 := Subsingleton.elim ..
  exact h.2.1

theorem hPlan_face (ct cm : K) (h : Label) :
    (hPlan k p ct cm).face (band h) = {x | p.hardFace h x ct cm} := by
  ext x
  constructor
  · rintro ⟨h', e, h'⟩
    obtain rfl := band_injective e
    exact h'
  · exact fun hx => ⟨_, rfl, hx⟩

theorem hPlan_windows (ct cm : K) (h : Label) :
    (hPlan k p ct cm).windows (band h) = hWindows k p ct cm h := by
  ext w
  constructor
  · rintro ⟨h', e, h'⟩
    obtain rfl := band_injective e
    exact h'
  · exact fun hw => ⟨_, rfl, hw⟩

theorem mPlan_face (ct : K) (κ : Clock (Fin 1)) :
    (mPlan k p ct).face κ = {x | p.maskFace x ct} := rfl

theorem mPlan_windows (ct : K) (κ : Clock (Fin 1)) :
    (mPlan k p ct).windows κ = mWindows k p ct (κ 0) := rfl

/-! ## Guard erasure

These definitions (including choices) don't use the ruling guards.
-/

private theorem mark_free : mark p.free = mark p := rfl

private theorem ticket_free : ticket p.free = ticket p := by
  unfold ticket
  rw [Snap.live_free]
  rfl

theorem page_free : page p.free = page p := by
  unfold page
  rw [Snap.hardFoot_free, ticket_free, mark_free]

theorem hLight_free : hLight p.free = hLight p := rfl

theorem mLight_free : mLight p.free = mLight p := rfl

private theorem horn_free {ι : Type} (ct : K)
    (u v : Clock ι → Bool → K → Coord K → Pulse KC) (e : u = v) :
    Button.horn (fun κ => ⟨p.free.stave, ct, u κ⟩) =
    Button.horn (fun κ => ⟨p.stave, ct, v κ⟩) := by
  cases e
  rfl

theorem mHorn_free (ct : K) : mHorn p.free ct = mHorn p ct :=
  horn_free p ct (fun κ => (mButton p.free ct κ).pulse)
    (fun κ => (mButton p ct κ).pulse) rfl

private theorem listen_free (tests : ℕ) : listen tests p.free = listen tests p := rfl
private theorem timed_free : timed p.free = timed p := rfl

theorem hHorn_free (ct cm : K) : hHorn p.free ct cm = hHorn p ct cm :=
  horn_free p ct (fun κ e z a => listen p.free.mill.tests p.free κ e (timed p.free cm e z a))
    (fun κ e z a => listen p.mill.tests p κ e (timed p cm e z a))
    (by rw [listen_free, timed_free]; rfl)

namespace Aim

variable (a : Aim s)

private theorem mill_free : p.free.mill = p.mill := rfl
private theorem sheet_free : sheet p.free = sheet p := rfl
private theorem model_free (f : Flavor s) : f.model p.free = f.model p := rfl
private theorem rep_free : p.free.rep = p.rep := rfl

private theorem move_free : a.move p.free = a.move p := rfl
private theorem mask_free : a.mask p.free = a.mask p := rfl
private theorem waveK_free : a.waveK p.free = a.waveK p := rfl

private theorem payload_free : a.payload p.free = a.payload p := by
  unfold payload
  rw [move_free, sheet_free, mill_free, model_free]

private theorem wave_free : a.wave p.free = a.wave p := by
  unfold wave
  rw [move_free, mask_free, rep_free]

private theorem rail_free : (a.chart p.free).rail = (a.chart p).rail := rfl
private theorem coord_free : (a.chart p.free).a = (a.chart p).a := rfl
private theorem hit_free : (a.chart p.free).hit = (a.chart p).hit := rfl
private theorem frame_free : (a.chart p.free).frame = (a.chart p).frame := by
  unfold PoseChart.frame
  rw [coord_free]
  have hz : (a.chart p.free).Z = (a.chart p).Z := rfl
  rw [hz]
  rfl

private theorem density_free :
    (a.chart p.free).density p.free.nom = (a.chart p).density p.nom := by
  unfold density PoseChart.jac
  rw [frame_free, hit_free]
  rfl

private theorem window_free : a.window k p.free = a.window k p := by
  unfold window
  rw [mill_free, payload_free, wave_free, waveK_free, rail_free, coord_free, hit_free,
    density_free]
  rfl

end Aim

private theorem hWindows_free : hWindows k p.free = hWindows k p := by
  funext ct cm h
  simp only [hWindows, Snap.live_free, Aim.window_free]
  rfl

private theorem mWindows_free : mWindows k p.free = mWindows k p := by
  funext ct j
  simp only [mWindows, Snap.spot_face_free, Aim.window_free]
  rfl

theorem hPlan_free : hPlan k p.free = hPlan k p := by
  unfold hPlan
  rw [Snap.hardFace_free, hWindows_free]
  rfl

theorem mPlan_free : mPlan k p.free = mPlan k p := by
  unfold mPlan
  rw [Snap.maskFace_free, mWindows_free]

end Pen.Armor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
