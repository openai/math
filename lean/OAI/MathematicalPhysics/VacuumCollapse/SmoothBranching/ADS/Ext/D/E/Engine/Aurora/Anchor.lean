module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing

/-!
# EH windows

For every E code that can enter through our calendar (at any schedule
and with arbitrary other labels), we specify the corresponding
boosted window. This includes a secular one per single-ray code.

The code and cell anchor the window; they determine its phase,
chart and domain. For the secular case they determine even the
transport rail; whether to *use* this rail for inversion depends
also on the G label. We will arrange that paid fields in all other
secular cases already undergo fast, definite oscillation along the
rail, so we plug (use a local algebraic inverse).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} (j : Jar b)

/-- Anchor at which a window should be available. -/
def Anchor (c : j.a.Cell) (job : Job b.page) (e : Code b.page K) : Prop :=
  e ≠ 0 ∧ ∃ s : Show j, s.Sound ∧ ∃ d y, s.Entry d c job e y

variable {m : Menu}

/-- Read off a stem from a cell and code. For use when single. -/
def ticketStem (c : j.a.Cell) (e : Code b.page K) : Stem j.a :=
  (c, e.point, e.phrase)

/-- The leg fee for single; the default E witness otherwise.
The latter needn't be supported in the window. -/
def receipt (e : Code m K) : Slate m K :=
  if e.Single then e.point.put e.phrase else e.1

/-- No extra G label to disturb a resonance. -/
def OnRail (l : Ticket m) :=
  l.1.Single ∧ l.2 = Slate.copy (receipt l.1)

/-- Packaging some choices involved in the window. -/
structure ReelBox where
  schedule : Schedule j.a
  lid : K → K
  juice : j.a.Cell → Ticket b.page → KV 4 → KC
  petal : ℝ

section
variable (c : j.a.Cell) (e : Code b.page K)

namespace Anchor

def plate : Pane.Plate := ⟨b.ann, j.a.lamp, j.a.lensAt c, b.d, b.w⟩

def freq : K :=
  if e.Single then j.a.bell c (receipt e) 0 0 else j.a.base

def momentum (q : KV 4) : KV 4 :=
  (freq j c e)⁻¹ • j.a.bell c (receipt e) q

def gauge (q : KV 4) : KV 4 :=
  let g := ((plate j c).M q)⁻¹
  let p := momentum j c e q
  if e.Pole then (SW.sq g p)⁻¹ • (g *ᵥ p)
  else Pi.single 0 (p 0)⁻¹

def seats : Set (KV 4) :=
  if e.Single then j.a.rowSeats c e.point else j.a.Seats c

/-- Momentum for a slate, expressed as a phase differential
in Cartesian coordinates. -/
def pitch (y : Slate b.page K) (q : KV 4) : KV 4 :=
  (((plate j c).jac q)ᵀ)⁻¹ *ᵥ j.a.bell c y q

end Anchor
end

abbrev reach (b : Book) : ℝ := Rung.freq * b.d

namespace ReelBox

open Anchor
variable {j} (i : ReelBox j)

def scene (c : j.a.Cell) (l : Ticket b.page) : Pane.Scene where
  sec := decide l.1.Single
  φ := j.a.tel c (receipt l.1)
  n := freq j c l.1
  k := momentum j c l.1
  gauge := gauge j c l.1
  fee := if l.1.Single ∧ ¬ OnRail l then i.petal else b.i 32
  rate := if OnRail l then 0.06*b.d else b.d*b.page.v 12.1
  speed := Classical.epsilon fun s => ExactPrice (-s) (freq j c l.1)
  S := seats j c l.1
  rail q := if OnRail l then some (i.schedule.rail c l.1.point q) else none
  socket := i.juice c l
  taper q := i.lid (b.ann.level (j.a.screen c q))

def window (c : j.a.Cell) (l : Ticket b.page) : Axis.Window :=
  (plate j c).window (i.scene c l)

structure Proper (v : Vignette j) (c : j.a.Cell) (l : Ticket b.page) : Prop where
  ready : (plate j c).Ready (i.scene c l)
  speed : |(i.window c l).speed - reach b| ≤ b.i 22
  view : l.1.Single → ∀ {q}, q ∈ (i.window c l).S →
    v.view (j.a.screen c q) l.1 = (i.window c l).pixel q

end ReelBox

section Pixelwise
variable {A : Type} (p : A → Axis.Pixel KC) (P : (A → KC) → Prop)

/-- Test a condition on the entries. -/
structure Pixelwise : Prop where
  jac (i j) : P (fun x => (p x).jac i j)
  ijac (i j) : P (fun x => (p x).ijac i j)
  scale : P (fun x => (p x).scale)
  iscale : P (fun x => (p x).iscale)
  m (i j) : P (fun x => (p x).m i j)
  u (i j) : P (fun x => (p x).u i j)
  p' (i) : P (fun x => (p x).p i)
  v (i) : P (fun x => (p x).v i)
  iq : P (fun x => (p x).iq)
  h (k i j) : P (fun x => (p x).h k i j)
  amp : P (fun x => (p x).amp)
  iamp : P (fun x => (p x).iamp)
  b : P (fun x => (p x).b)
  factor : P (fun x => (p x).factor)
  n1 : P (fun x => (p x).n1)
  n2 : P (fun x => (p x).n2)

end Pixelwise

namespace Vignette
variable {j} (v : Vignette j)

structure Visible : Prop extends v.Coinage where
  entries : Pixelwise (Function.uncurry v.view)
    (fun f => LiftsOn f (faces j) ∧ ∀ x ∈ faces j, Price (-j.wide) (f x))
  arc ⦃s : Show j⦄ : s.Sound → ∀ ⦃d k⦄, s.ZoomPose s.day d →
    s.Speaks (d 0) k → Pixelwise (fun t => v.view (d t).2.2 k.code) Arc

end Vignette

namespace ReelBox
open Anchor
variable {j} (i : ReelBox j)

structure Valid (v : Vignette j) : Prop where
  schedule : i.schedule.Valid
  taper : b.Taper i.lid
  fee : 0 < i.petal
  plate (c) : (plate j c).Ink
  proper ⦃c job l⦄ : Anchor j c job l.1 → i.Proper v c l
  seats ⦃s : Show j⦄ : s.Sound → ∀ ⦃d c job e y q⦄, s.Entry d c job e y →
    e ≠ 0 → j.Point c d q → q ∈ seats j c e
  visible : v.Visible

end ReelBox

namespace Show
variable {j} (s : Show j)

/-- Read the slot through a pocket representative. -/
structure Staged (d : SeatPoint) (c : j.a.Cell) (job : Job b.page)
    (p : KV 4) (ξ : K) : Prop where
  active : s.Active d c job ↔ s.program.Slot c job ξ p
  beat : s.Active d c job → j.beat d = ξ
  hit (r) : s.Hit d c job r ↔ s.program.Hit c job p r

/-- Further recognition facts. -/
structure Lobby : Prop where
  wide ⦃X Y⦄ : b.Lit X → High (2.15*b.d) (Y-X) → b.Lit Y
  staged ⦃c d q ξ⦄ : j.Point c d q → ξ ∈ Set.Icc 0 1 → IntK (ξ - j.beat d) →
    ∀ job, s.Staged d c job (j.booth c d q) ξ
  tall ⦃c⦄ (n : Node b.page) : j.a.works c n.job →
    Fuzzy b.stepup (j.a.depth (j.a.birth c n))

structure Hall : Prop extends s.Lobby where
  spark (w) (k : Stem j.a) (f) :
    Spark.Fit s.program j.g w k.c k.r k.x →
    Spark.Shape b s.program.pad s.program.pulse w (Spark.toll s.program k.r k.x) f →
    ∀ ⦃p ξ v⦄, b.Shutter p → p ∈ j.a.window k.c →
    f (mark j.a k.c k.r ξ p v) ≠ 0 →
      s.program.Slot k.c k.job ξ p ∧ s.program.Hit k.c k.job p k.r

open scoped ComplexConjugate

/-- Fixed raw angle poses on a fine Cartesian disc.
Through an admission, the demodulator behaves like a linear phase. -/
structure Drizzle : Prop where
  pose (v θ) {X} : b.Lit X → ∀ {x}, Arc x →
    Set.MapsTo x delta (disc (0.7 * reach b) X) →
    s.ZoomPose s.day (fun t => (v, θ, x t))
  twist ⦃d c job l y q⦄ : s.Entry d c job l.1 y → s.Admits d l → j.Point c d q →
    Hol (fun x =>
      KC.phase ((-Anchor.pitch j c y q) ⬝ᵥ (x - d.2.2)) *
      conj (s.dye (d.1, d.2.1, x) l))
      (disc (0.7 * reach b) d.2.2)

end Show

section
open Aurora.Raw Axis
variable [Size] [Socket]

/-- Seat at fixed sky, angle and ticket. -/
def stillFrame (y : Site (Fin (G.dim m)) → KM) (l : Ticket m) (v : Air) (θ : K) : MF :=
  fun X => seat y (v, θ, X) l

namespace ReelBox
variable {j} (i : ReelBox j)

/-- Value in-window of the TT label, before taper. -/
def card (j : Jar b) (F : Kick j.a) (k : Stem j.a) (v : Air) (θ : K) (q : KV 4) : SW.Lane KC :=
  let d := (v, θ, j.a.screen k.c q)
  let p := j.booth k.c d q
  KC.phase (j.a.theme k.c k.page (j.beat d) p - j.a.tel k.c k.page q) •
    F k (mark j.a k.c k.r (j.beat d) p (v 2))

/-- Value formula for the seed through a window. -/
structure Plays (c : j.a.Cell) (l : Ticket b.page)
    (F : Kick j.a) (v : Air) (θ : K) (y : MF) : Prop where
  value ⦃q⦄ : q ∈ (i.window c l).S →
    (i.window c l).Y y q = if OnRail l then
      (i.window c l).taper q •
        (i.window c l).render q (card j F (ticketStem j c l.1) v θ q)
      else 0
  clear ⦃q⦄ : q ∈ (i.window c l).S →
    Fuzzy b.stepup (b.ann.level (j.a.screen c q)) → (i.window c l).Clear q y
  constant ⦃q⦄ : q ∈ (i.window c l).S → OnRail l →
    ∀ ⦃t⦄, move j.a c l.1.point q t ∈ (i.window c l).S →
    card j F (ticketStem j c l.1) v θ (move j.a c l.1.point q t) =
    card j F (ticketStem j c l.1) v θ q

/-- Performance of a paid launch as the seed. -/
structure Performance (s : Show j) (F : Kick j.a)
    (Y : Site (Fin (G.dim b.page)) → KM) : Prop where
  canvas (a b) : s.canvas.Holds fun z => Y z a b
  voice ⦃d l⦄ : CartInt l → seat Y d l ≠ 0 →
    ∃ k, s.Speaks d k ∧ k.word = l ∧ F k ≠ 0
  play ⦃c job l⦄ : CartInt l → Anchor j c job l.1 → ∀ v θ,
    i.Plays c l F v θ (stillFrame Y l v θ)

/-- Calibration through a single seat. -/
structure Sensitive (s : Show j) : Prop where
  soft ⦃f⦄ : s.canvas.Holds f →
    ∀ ⦃c job l⦄, CartInt l → Anchor j c job l.1 →
    ∀ v θ, (i.window c l).Soft fun X => seat f (v, θ, X) l
  tracks (Y : Site (Fin (G.dim b.page)) → KM) :
    (∀ a b, s.canvas.Holds fun z => Y z a b) →
    ∀ ⦃c job l⦄, CartInt l → Anchor j c job l.1 → ∀ v θ p,
    let w := i.window c l
    let y := stillFrame Y l v θ
    w.Weight w.S p y → w.Tracks w.S p y

end ReelBox
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
