module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Marking a deliberate full encounter

The local scalar part of the *cut* and *star* launch programs for ADS
`dann` and F, D7/D10, nearest respectively the taper and the optical
corrections.

An exercise in synthesizing one scalar on the (already calibrated) full
product. This is done on the **deep** launches—not a new prescription at
the meeting—and with one free input, the marker. It works with the fixed
schedule of the remaining legs. For these two types of encounters we have
reserved

* cash digits: so that an undetermined axial frequency can be specified,
* echo digits: so that a mate can carry an extra frequency on its spatial
  intercept.

The two intercepts span the spatial variables and the marker gets the
coefficients. In particular the desired signals don't need to be sums of
few separated products. We use ordinary Fourier series in K.

Here:

* the explicit rule (`still`, `msg`) and its delivery law (`BlinkLaw`);
* `MosaicLaw` including a partition for calendar cells and the estimate for
  summing errors local to their windows;
* vocabulary for requesting optical aperture corrections (`AXJet`).

The delivery law is **local**. It doesn't state existence of a device solution
or compute a fee with the response of the device included. Rather, the user
pays for transaction errors and applies it at the calibration.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place T.Glide
open Aurora (Widths)
open scoped ComplexConjugate

/-! ## Vocabulary -/

abbrev Text [Zoom] := K → KV 4 → KC

section
variable [Request] [Design] [Forecast]

abbrev Slot (m : Menu) := Ark.Spot (G.Spice.optic m)

variable [Zoom]

abbrev AXJet (m : Menu) := K → KV 4 → Slot m → KC

def zstep (b : Book) : K := 2 * K.pi / b.cashUnit

/-- Axial mean. -/
def zmean (b : Book) (F : Text) (v : K) (p : KV 4) : KC :=
  ∫ᶻ z, F v (T.Glide.slide 0 (zstep b * z) p) ∂unitZ

/-- Signal in one pocket patch (plus a passive variable). -/
structure Text.Valid (b : Book) (F : Text) (w : Widths) : Prop where
  lift : Lifts (Function.uncurry F)
  deck {v t z} : b.DeckT v t → b.DeckZ z →
    ∀ v' p, F (v'+v) (T.Glide.slide t z p) = F v' p
  hol (v p) : Hol (Function.uncurry F)
    (disc w.pass v ×ˢ box (w.pocket b) p)

variable {b : Book}

/-- A request for one optical cohort. -/
structure AXJet.Valid (a : Atlas b) (F : AXJet b.page)
    (d : Date b.page) (w : Widths) : Prop where
  page (i) : Text.Valid b (fun v p => F v p i) w
  real (v p i) : (F v p i).im = 0
  period {y} : Turn y → ∀ v p, F v (p + Pi.single 3 (b.ann.a * y)) = F v p
  mean (i v p) : zmean b (fun v p => F v p i) v p = 0
  band {v p} : F v p ≠ 0 →
    a.Zone (.star d) (a.day p) ∧ b.dial.Ap b.ann 601 (p 3)

end

/-! ## Mosaic -/

def patch [Zoom] (q : ℝ) (x : K) : K :=
  K.smoothTransition (2 + x / mon q) * K.smoothTransition (2 - x / mon q)

section

variable [Request] [Design] [Forecast] [Zoom] {b : Book} (a : Atlas b)

/-- Scalar prerequisites. -/
structure Pane : Prop where
  pos : 0 < b.f
  angle : Low (0.01*b.d) b.ann.a
  cash : Low (b.i 1) b.cashUnit
  venue : a.Venue
  alpha : Lifts (fun c => (a.lensAt c).α)
  beta : Lifts (fun c => (a.lensAt c).β)
  curve : Lifts (fun c => (a.lensAt c).κ)
  scale : Lifts (fun c => (a.lensAt c).A)
  slip (c j) {p} : p ∈ Glass.window b.d (a.y c) → ∀ ξ ∈ unitZ.set,
    let q := a.unroll c j ξ p
    Price (0.2*b.d)
      (ξ - a.pulse c j + a.lamp.L * (a.lensAt c).A * Aurora.vert a q) ∧
    Price (0.8*b.d) (p 0 - a.time c j ξ p) ∧
    Price (0.8*b.d) (p 1 - a.lamp.τ^13 * (a.lensAt c).C * q 0)

def tileX (b : Book) := 2*b.d + 8*b.pad
def tileY (b : Book) := b.d + 8*b.pad

/-- Near the central visit, expressed in pocket coordinates. -/
def Focus (c : a.Cell) (p : KV 4) :=
  Price (tileX b) (p 2 - a.depth (a.rho c)) ∧ Price (tileY b) (p 3 - a.y c)

def xpatch (c : a.Cell) (x : K) := patch (tileX b) (x - a.depth (a.rho c))

def ringY (b : Book) := b.ann.a * (2 * K.pi)

def drum (b : Book) (y : K) : K :=
  periodizeZ (fun z => patch (tileY b) (ringY b * z)) (y / ringY b)

def dialSum (g : Purpose b.page) (p : KV 4) : K :=
  ∫ᶻ c, (if a.purpose c = g then xpatch a c (p 2) * drum b (p 3 - a.y c) else 0) ∂tabZ _

/-- Low-end protection of the denominator away from the area of a cover. -/
def clamp (x : K) := x + K.smoothTransition (2 - 2*x)

/-- Partition weight on this sheet (not periodized). -/
def tile (c : a.Cell) (p : KV 4) : K :=
  xpatch a c (p 2) * patch (tileY b) (p 3 - a.y c) /
    clamp (dialSum a (a.purpose c) p)

structure Mosaic : Prop where
  window {c p} : Focus a c p → p ∈ Glass.window b.d (a.y c)
  focus {c p} : tile a c p ≠ 0 → Focus a c p
  slide (c p t z) : tile a c (T.Glide.slide t z p) = tile a c p
  price (c p) : Price 0 (tile a c p)
  lift : Lifts (Function.uncurry (tile a))
  liftPull : Lifts (fun z : a.Cell × KV 4 => tile a z.1 (a.pull z.1 z.2))
  hol (w : Widths) : b.blank ≤ w.x → ∀ c p, Hol (tile a c) (box (w.pocket b) p)
  cover {g : Purpose b.page} {p} : a.Zone g (a.day p) → b.dial.Ap b.ann 601 (p 3) →
    (∫ᶻ c, (if a.purpose c = g then tile a c (a.pull c p) else 0) ∂tabZ _) = 1
  near {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
      {f : a.Cell → B} (hl : Lifts f) {q : ℝ} (hp : ∀ c, Price q (f c))
      (p : KV 4) (hs : ∀ c, f c ≠ 0 → a.Close c p) :
    Price (q - b.postage) (integralZ (tabZ _) f)

end

class MosaicLaw : Prop where
  mosaic [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b} :
    Pane a → Mosaic a

/-! ## Echo letters -/

abbrev Light [Zoom] := KV 4 → KC

section
variable [Request] [Design] [Forecast] [Zoom]

/-- Scalar spark condition with angular peel. -/
structure Soft (b : Book) (w : Widths) (echo : K) (f : Light) : Prop where
  hol (u) : Hol (fun z => KC.wave (-(echo * z 0)) * f z) (box (w.spark b) u)
  support {u} : f u ≠ 0 → Price (2*b.pad) (u 0) ∧ Price (2*b.pulse + b.clock) (u 1)
  deck {v t} : b.DeckT v t → ∀ u, f (u + ![0, 0, t, v]) = f u

/-- Unmarked player. (Echo charge zero except on the mate.) -/
def still (b : Book) (echo : K) : Light :=
  fun u => KC.wave (echo * u 0) *
    (↑(patch (2*b.pad) (u 0) * patch (2*b.pulse + b.clock) (u 1)) : KC)

/-- Marker pulse with integral one. -/
def flash (b : Book) (x : K) : K :=
  difZ (fun t => K.smoothTransition (t / mon (4*b.pulse))) x 1

variable {b : Book} (a : Atlas b) (c : a.Cell) (e : Ask b.page)

/-- Solve for Penrose spatial coordinates, given the two intercepts. -/
def rule (Y y : K) : K × K :=
  let m := e.hit dims.mark
  let n := e.hit dims.mate
  let s := (y + a.bias c n - Y - a.bias c m) /
    ((a.line c m).vX - (a.line c n).vX)
  (Y + a.bias c m + (a.line c m).vX * s, s)

/-- Approximate pocket query as a function of the marker arguments and two
Fourier series variables. -/
def post (u : KV 4) (z : K × K) : KV 4 :=
  let r := rule a c e (u 0) (z.2 - 1/2)
  ![u 2,
    zstep b * z.1,
    a.lamp.D^2 * ((a.lensAt c).α * r.1 - (a.lensAt c).κ * r.2^2),
    a.y c + a.lamp.D * (a.lensAt c).β * r.2]

def size : K := a.lamp.L * (a.lensAt c).A

/-- Marked player. Pair of frequencies in cash and echo, respectively. -/
def msg (F : Text) (k : K × K) : Light :=
  fun u =>
    flash b (-size a c * u 1) •
      (KC.wave (k.2 * (1/2)) *
        fourierCoeffZ (fun z => F (u 3) (post a c e u z)) k)

/-- Leg assignments. -/
def lamps (F : Text) (k : K × K) (i : Part) : Light :=
  if i = dims.mark then msg a c e F k
  else still b (if i = dims.mate then k.2 else 0)

/-- Reconstruct at a pulse slot using the players' respective launch arguments,
plus cash phase. -/
def readout (F : Text) (ξ : K) (v : K) (p : KV 4) : KC :=
  ∫ᶻ k : K × K, KC.phase (a.bar c e.node.job (k.1 * b.mz) ξ p) *
    ∏ i, lamps a c e F k i (Aurora.mark a c (e.hit i) ξ p v)
    ∂gridZ

/-- Stamp of the marked leg in the result. -/
def stamp (ξ : K) (p : KV 4) : K :=
  flash b (ξ - a.pulse c e.node.job +
    size a c * Aurora.slope a c (e.hit dims.mark) *
      ((p 3 - a.y c) / (a.lamp.D * (a.lensAt c).β)))

def Visit :=
  a.works c e.node.job ∧ e.node = .root e.node.job

def Gentle (b : Book) (w : Widths) :=
  b.blank ≤ w.x ∧ w.x ≤ b.band ∧ w.time ≤ b.tz

/-- Letter delivery law with width, frequency and price accounting. -/
structure Delivery (w : Widths) (F : Text) : Prop where
  soft (k) : Soft b w 0 (msg a c e F k)
  money {k} (hk : CartInt k) : msg a c e F k ≠ 0 →
    Price (-w.time) (k.1 * b.cashUnit) ∧ Price (-w.x) k.2
  mean (hmean : ∀ v p, zmean b F v p = 0) (j) : msg a c e F (0, j) = 0
  price {r : ℝ} (hp : ∀ v p, Price r (F v p)) (k u) :
    Price (r - 4*b.pulse) (msg a c e F k u)
  delivered {r : ℝ} (hp : ∀ v p, Price r (F v p)) {ξ : K} (hξ : ξ ∈ unitZ.set)
      (v) {p} (near : p ∈ Glass.window b.d (a.y c)) :
    Price (r + 0.1*b.d)
      (readout a c e F ξ v p - stamp a c e ξ p • F v p)

structure Blink : Prop where
  still_price (echo u) : Price 0 (still b echo u)
  still_soft {w : Widths} (le : b.blank ≤ w.x) (echo) :
    Soft b w echo (still b echo)
  still_lift : Lifts (Function.uncurry (still b))
  flash_lift : Lifts (flash b)
  flash_price (x) : Price (-(4*b.pulse)) (flash b x)
  stamp_lift : Lifts (fun z : a.Cell × Ask b.page × K × KV 4 =>
    stamp a z.1 z.2.1 z.2.2.1 z.2.2.2)
  stamp_near {c : _} {e : _} (he : Visit a c e) {p} (near : p ∈ Glass.window b.d (a.y c)) {ξ} :
    stamp a c e ξ p ≠ 0 → Price (4*b.pulse) (ξ - a.pulse c e.node.job)
  stamp_unit {c : _} {e : _} (he : Visit a c e) {p} (near : p ∈ Glass.window b.d (a.y c)) :
    (∫ᶻ ξ, stamp a c e ξ p ∂unitZ) = 1
  msg_liftsOn {B R : Type} [Reps B R] {s : Set B}
      {c : B → a.Cell} {e : B → Ask b.page} {F : B → Text}
      {k : B → K × K} {u : B → KV 4}
      (hc : LiftsOn c s) (he : LiftsOn e s)
      (ok : ∀ x ∈ s, Visit a (c x) (e x))
      (hf : LiftsOn (fun z : B × K × KV 4 => F z.1 z.2.1 z.2.2) (s ×ˢ Set.univ))
      (hk : LiftsOn k s) (hu : LiftsOn u s) :
    LiftsOn (fun x => msg a (c x) (e x) (F x) (k x) (u x)) s
  deliver {c : _} {e : _} (he : Visit a c e)
      {w} (hw : Gentle b w)
      {F} (hf : Text.Valid b F w)
      (focused : ∀ v p, F v p ≠ 0 → Focus a c p) :
    Delivery a c e w F

end

class BlinkLaw : Prop where
  blink [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b} :
    Pane a → Blink a

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

theorem Pane.mosaic [MosaicLaw] (h : Pane a) : Mosaic a :=
  MosaicLaw.mosaic h

theorem Pane.blink [BlinkLaw] (h : Pane a) : Blink a :=
  BlinkLaw.blink h

/-- Using the scalar with fixed polarization gives launch shape. -/
theorem Soft.shape {w : Widths} {echo : K} {f : Light} (h : Soft b w echo f)
    {pad pulse} (hy : pad ≤ 2*b.pad) (hb : pulse ≤ 2*b.pulse) (v : Fin 2 → KC) :
    Aurora.Spark.Shape b pad pulse w echo (fun u => f u • v) where
  hol u := by
    unfold Aurora.Spark.slow
    simp only [smul_smul]
    exact (h.hol u).smul' (Hol.const _)
  support u ne := by
    have hf : f u ≠ 0 := fun he => ne (by rw [he, zero_smul])
    exact ⟨(h.support hf).1.mono hy, (h.support hf).2.mono (by gcongr)⟩
  period u _ _ hg := by simp only [h.deck hg]

theorem conj_still (echo u) : conj (still b echo u) = still b (-echo) u := by
  simp only [still, map_mul, KC.conj_ofK, KC.conj_wave, neg_mul]

variable (a) (c : a.Cell) (e : Ask b.page)

theorem msg_zero : msg a c e 0 = 0 := by
  funext k u
  simp [msg, fourierCoeffZ_zero]

theorem msg_add (F G) : msg a c e (F + G) = msg a c e F + msg a c e G := by
  funext k u
  simp only [msg, Pi.add_apply, fourierCoeffZ_add, mul_add, smul_add]

theorem msg_smul (r : KC) (F) : msg a c e (r • F) = r • msg a c e F := by
  funext k u
  simp only [msg, Pi.smul_apply, fourierCoeffZ_smul]
  rw [mul_smul_comm, smul_comm]

theorem conj_msg (F k u) :
    conj (msg a c e F k u) = msg a c e (fun v p => conj (F v p)) (-k) u := by
  simp only [msg, KC.smul_def, map_mul, KC.conj_ofK, KC.conj_wave, conj_fourierCoeffZ,
    Prod.snd_neg, neg_mul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
