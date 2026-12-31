module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Pulse

/-!
# Label admission and wages

Calendar on the ambient annulus. A common engine is to work under
many schedules. Here we specify

* the Jar: common geometry and G hue predicates;
* a Show: choice of slot program, day widths, cellar option;
* slot status at each point and label;
* admissible labels;
* dye for the E side of the slot gauge;
* weather probes;
* further requirements on launch keys.

For ADS `dann`, F.D. See `Aurora.Stage` for the slot-local ingredients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace D.E

open ZoomCalc T.Glide
open scoped Classical
variable [Request] [Design] [Forecast] [Zoom]

namespace Place.Book
variable (b : Book)

/-- Pocket under sky variation. -/
def fly (v : KV 3) : KV 4 → KV 4 :=
  slide (v 0 / b.ann.red / b.ann.pocketUnit) (v 1 * 3 / b.ann.pocketUnit)

/-- Is χ allowed here? -/
def Lit (X : KV 4) : Prop := ∃ p, b.Shutter p ∧ b.ann.pocketChart p = X

def eye (X : KV 4) : KV 4 :=
  Classical.epsilon fun p => b.Shutter p ∧ b.ann.pocketChart p = X

end Place.Book

namespace Engine.Aurora
open Place G.Head

abbrev SeatPoint := KV 3 × K × KV 4
abbrev Ticket (m : Menu) := Code m K × Score m K

/-- References for the various agendas over one calendar.

The intended soft predicate allows even hue mask signals.
The hard predicate gives an additional approval required as soon
as there's knot or tick activity. -/
structure Jar (b : Book) where
  a : Atlas b
  g : Roll b.page K
  wide : ℝ
  soft : KV 4 → G.Hue b.page → Prop
  hard : Stage → KV 4 → G.Hue b.page → Prop
  toll : G.Hue b.page → Tag → ℝ

variable {b : Book}

structure Show (j : Jar b) where
  program : Program j.a
  x : ℝ
  time : ℝ
  /-- Work under just a cutting target at one pitch, instead
  of asking for the sheared tests on the whole transaction. -/
  cellar : Option (Target b.page × K)

namespace Show
variable {j : Jar b} (s : Show j)

structure Sound : Prop where
  program : s.program.Sound
  x : s.x ∈ Set.Icc b.blank b.band
  time : s.time ∈ Set.Icc (0.9 * b.tz) b.tz
  cellar {t σ} : s.cellar = some (t, σ) → s.program.stage = .cut ∧
    ∀ c job, s.program.book c job → job = .cut t

def widths : Widths := ⟨s.x, s.time, s.time, False⟩

def Open (X : KV 4) : Prop :=
  s.program.stage ≠ .late ∨ max (j.a.toFieldData.day b (b.ann.level X) - 0.45) 0 ≺ₖ 1

end Show

namespace Jar
variable (j : Jar b)

/-- Pulse yaw. Only used modulo integers where Lit. -/
def yaw (v : KV 3) (X : KV 4) : K :=
  if b.Lit X then j.a.lamp.χ (b.fly v (b.eye X)) else 0

def ring (v : KV 3) (ξ : K) (X : KV 4) : SeatPoint :=
  (v, ξ - j.yaw v X, X)

def beat (d : SeatPoint) := dial (d.2.1 + j.yaw d.1 d.2.2)

def here (c : j.a.Cell) (d : SeatPoint) : KV 4 :=
  b.fly d.1 (j.a.pull c (b.eye d.2.2))

/-- Point given sky, pulse and pocket (before the sky slide). -/
def field (v : KV 3) (ξ : K) (p : KV 4) : SeatPoint :=
  j.ring v ξ (b.ann.pocketChart p)

end Jar

namespace Show
variable {j : Jar b} (s : Show j)

/-- At this point, the slot is active. -/
structure Active (d : SeatPoint) (c : j.a.Cell) (job : Job b.page) : Prop where
  lit : b.Lit d.2.2
  slot : s.program.Slot c job (j.beat d) (j.here c d)

structure Entry (d : SeatPoint) (c : j.a.Cell) (job : Job b.page)
    (e : Code b.page K) (y : Slate b.page K) : Prop extends s.Active d c job where
  witness : s.program.Witness j.g c job (j.here c d) y
  wire : Place.wire (j.a.lane c job) y = e

structure LitUp (X : KV 4) (g : Score b.page K) : Prop where
  soft (h) : g h ≠ 0 → j.soft X h
  hard (h) : (g h).hard ≠ 0 → j.hard s.program.stage X h

structure Cellared (t : Target b.page) (σ : K) (l : Ticket b.page) : Prop where
  raw : ∃ k, (l.2 t.hue).hard.knot = t.embed k ∧ (l.2 t.hue).hard.tick = t.embed (σ * k)
  other {h} : h ≠ t.hue → l.2 h = 0
  code (r) : l.1.1 r (0, .tick) = σ * l.1.1 r (0, .knot)

def CellarOK (l : Ticket b.page) : Prop :=
  ∀ ⦃t σ⦄, s.cellar = some (t, σ) → Cellared t σ l

/-- Allow non-E tickets subject to G lights and raw budget.
For a nonzero E code require a witness in a slot.
After transition (late program in suffix) the G label is exhausted
by the copy from an E witness, and is zero if E is zero. -/
structure Admits (d : SeatPoint) (l : Ticket b.page) : Prop where
  budget : RawBudget b.f j.g s.program.raw l.2
  light : s.LitUp d.2.2 l.2
  cellar : s.CellarOK l
  entry : l.1 ≠ 0 → ∃ c job y, s.Entry d c job l.1 y
  zero : ¬s.Open d.2.2 → l.1 = 0 → l.2 = 0
  copy : ¬s.Open d.2.2 → ∀ ⦃c job y⦄, s.Entry d c job l.1 y → l.2 = Slate.copy y

/-- Slot wage in radians. Only of interest on admitted tickets. -/
def wage (d : SeatPoint) (e : Code b.page K) : K :=
  if h : ∃ t : j.a.Cell × Job b.page, s.Active d t.1 t.2 then
    s.program.wage h.choose.1 h.choose.2 e (j.beat d) (j.here h.choose.1 d)
  else 0

/-- E demodulation: negative sign. -/
def dyeE (d : SeatPoint) (e : Code b.page K) : KC :=
  KC.phase (-s.wage d e)

/-- Weather poses. Day probe together with an independent pulse pose. -/
structure Pose (v : K → KV 3) (ξ : K → K) (p : K → KV 4) : Prop where
  probe : G.Wx.Probe b.ann (G.Wx.dayScope b.yr s.time s.x) v p
  arc : Arc ξ
  pulse {t} : t ∈ delta → High s.x (ξ t - ξ 0)

end Show

namespace Stem
variable {a : Atlas b} (k : Stem a)

abbrev c := k.1
abbrev r := k.2.1
abbrev x := k.2.2
abbrev job := k.r.node.job

def page := k.r.put k.x

def code : Code b.page K := wire (a.lane k.c k.job) k.page

def word : Ticket b.page := (k.code, Slate.copy k.page)

def bill := Slate.cash k.page

end Stem

namespace Show
variable {j : Jar b} (s : Show j)

/-- Extra requirements on paid launch keys.
`light` is through the pocket window of the entire cell, thus
doesn't need to refer to actual spark support. -/
structure Fare (w : Widths) (k : Stem j.a) : Prop where
  budget : RawBudget b.f j.g s.program.raw k.word.2
  cellar : s.CellarOK k.word
  light {p} : b.Shutter p → p ∈ Glass.window b.d (j.a.y k.c) →
    s.LitUp (b.ann.pocketChart p) k.word.2
  bill : Price (-w.time) (k.bill * b.cashUnit)
  axial : w.axial → k.bill = 0

/-- Paid launch. May optionally be requested with broader widths, e.g.
in the idle program. -/
structure Offers (w : Widths) (F : Kick j.a) : Prop where
  setUp : Kick.SetUp s.program j.g w F
  fare {k} : F k ≠ 0 → s.Fare w k

def Call (F : Kick j.a) : Prop := s.Offers s.widths F

end Show

/-- Selected Window data on E labels.

Needed through eligibility; in particular, the polarizations in
`view` give the launch frame; `coin` on single-ray labels will be the
axial frequency of the *leg* (not some canonical version reduced by
the wire); `grad` on a nonzero label will be an actual phase
differential useful for calibration in earlier ruling tests. -/
structure Vignette (j : Jar b) where
  view : KV 4 → Code b.page K → Axis.Pixel KC
  coin : KV 4 → Code b.page K → K
  grad : KV 4 → Code b.page K → KV 4

end Engine.Aurora
end D.E
end

namespace Axis

/-- Payment test pair (includes model volume division). -/
def Pixel.pay {R : Type} [CommRing R] (p : Pixel R) (f : SW.Mat R) : SW.Lane R :=
  fun i => EE.pair (p.h i) (p.load f)

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
