module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Proscenium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fireworks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream

/-!
# Further admission rules

In particular:

* Wax width of the fee corrector in a pen chart (Cue: use at a small
  chord transaction).
* For speaking stems: transitions between launch fee and slot fee,
  going through a pose, along a rail between two poses, or scanning
  through changes in a wage tag.
* Raw G conclusions, and widening through ages.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-! ## Across ages -/

namespace Show
variable (s t : Show j)

/-- Allow the wider schedule and its payout rules.
For the scan through to a late program, check new admission
of existing seats in the suffix. -/
structure Widens [Size] [Socket] : Prop where
  call ⦃F⦄ : s.Call F → t.Call F
  contract ⦃F⦄ : s.Contract F → t.Contract F
  admits ⦃d l⦄ : s.Admits d l → (s.Open d.2.2 → t.Open d.2.2) → t.Admits d l
  canvas ⦃f⦄ : s.canvas.Holds f →
    (s.program.stage ≠ .late →
      ∀ d l, ¬t.Open d.2.2 → CartInt l → seat f d l ≠ 0 → t.Admits d l) →
    t.canvas.Holds f

/-! ## Further calendar rules -/

/-- Through an exit collar. -/
structure Exit : Prop where
  hit ⦃d c job r r'⦄ : s.Active d c job → |b.ann.level d.2.2| ≤ 1e-5*b.δ^2 →
    s.Hit d c job r → s.Hit d c job r' → r = r'
  single ⦃d c job e y⦄ : s.Entry d c job e y → e ≠ 0 →
    |b.ann.level d.2.2| ≤ 1e-5*b.δ^2 → e.Single

/-- Fee correction through small changes in Penrose coordinates. -/
def CurtainPlus : Prop :=
  ∀ {d c job e y q}, s.Entry d c job e y → j.Point c d q →
    Hol (fun q' =>
      let d' := j.patron c d q'
      s.dye d' (e,Slate.copy y) *
        KC.phase (j.a.theme c y (j.beat d') (j.booth c d' q')))
      (disc (b.i 50) q)

open G.Head

/-- Consequences at a seat, through Cartesian labels or day poses. -/
structure Presence : Prop where
  lattice ⦃d l⦄ : s.Admits d l → CartInt l
  ticket ⦃d c job e y⦄ : s.Entry d c job e y → CartInt e ∧ CartInt y
  glow ⦃d l⦄ : s.Admits d l →
    j.g.Shining l.2 (flight d.1 d.2.2) ∧ j.g.StreamRange b.f l.2
  copy ⦃d c job e y⦄ : s.Entry d c job e y →
    j.g.Shining (Slate.copy y) (flight d.1 d.2.2) ∧
      j.g.StreamRange b.f (Slate.copy y)
  shift (f : Fuse b.page) : f.Ready s → ∀ ⦃d k⦄, s.Speaks d k →
    ∀ t, (f.stem t k).word = f.shift t k.word
  slip (q) ⦃d k⦄ : s.Speaks d k → s.Open d.2.2 →
    ∀ t, (k.shift q t).word = q.slide t k.word

def FullFare [Size] [Socket] : Prop :=
  ∀ ⦃f⦄, s.canvas.Holds f → ∀ ⦃d l⦄, CartInt l → seat f d l ≠ 0 → s.Paid d l

open scoped ComplexConjugate

/-- Fees translating between launch and slot for a speaking stem. -/
structure Purse : Prop where
  spark (w F) : s.Offers w F → w.Moderate b s.x → w.x ≤ s.x →
    ∀ ⦃d q⦄ (k : Stem j.a), j.Track w s.x k.c d q → s.Speaks (d 0) k →
      Arc fun t => s.fee (d t) k •
        F k (mark j.a k.c k.r (j.beat (d t)) (j.here k.c (d t)) ((d t).1 2))
  ratio (w) (k : Stem j.a) : Widths.Moderate w b s.x → ∀ ⦃d d' q q'⦄,
    j.Track w s.x k.c d q → j.Track w s.x k.c d' q' →
    s.Speaks (d 0) k → s.Speaks (d' 0) k →
    (∀ t ∈ delta, Price (0.8*b.d)
      (j.booth k.c (d t) (q t) - j.booth k.c (d' t) (q' t))) →
    (s.program.delay k.job → ∀ t ∈ delta, q t - q' t = q 0 - q' 0) →
    Arc fun t => s.fee (d t) k * conj (s.fee (d' t) k)
  ruler (d k q) : s.Speaks d k → s.Open d.2.2 →
    let ℓ := j.toll q.hue q.tag
    ∃ z, Slow ℓ z ∧ ∀ t ∈ Slow.domain ℓ, s.Speaks d (k.shift q t) →
      z t = KC.wave (t * q.a k.word * j.g.pool q.pool) * s.fee d (k.shift q t)
  head (f : Fuse b.page) : f.Ready s → ∀ ⦃d k t⦄, s.Speaks d k →
    s.Speaks d (f.stem t k) → s.fee d (f.stem t k) = s.fee d k

/-- Sky and spacetime control in the day pose test at the aperture. -/
structure Porch : Prop where
  arc ⦃d⦄ : s.ZoomPose s.day d → b.Lit (d 0).2.2 →
    let f := fun t => ((d t).1, (d t).2.2)
    Arc f ∧ Set.MapsTo f delta (disc (10^6*b.w) (f 0))

/-- Rule needed also off the day pose domain: agreement of slot
wages through other booth choices. -/
def Screened : Prop :=
  ∀ ⦃d c job e y⦄, s.Entry d c job e y → ∀ ⦃p⦄,
    p ∈ j.a.window c → b.ann.pocketChart p = flight d.1 d.2.2 →
    KC.phase (j.a.theme c y (j.beat d) (j.here c d)) =
    KC.phase (j.a.theme c y (j.beat d) p)

/-- Small dye variation test. -/
def Veil : Prop :=
  ∀ ⦃d : K → SeatPoint⦄ ⦃l⦄, Arc d → Set.MapsTo d delta (disc j.wide (d 0)) →
    b.Lit (d 0).2.2 → s.Admits (d 0) l → Arc (fun z => s.dye (d z) l)

end Show

def glow (j : Jar b) [Size] [Socket] : Set (Spool b.page) :=
  {k | IntK (chi k) ∧ Price (-(b.d * c 13.02)) (chi k) ∧
    ∃ s : Show j, s.Sound ∧ ∃ d, s.Paid d (stub k)}

namespace Jar
variable (j)

/-- Prelude to slot admission. -/
structure Usher : Prop where
  geometry : j.Geometry
  lobby ⦃s : Show j⦄ : s.Sound → s.Lobby
  sturdy ⦃s : Show j⦄ : s.Sound → s.Sturdy
  porch ⦃s : Show j⦄ : s.Sound → s.Porch
  screened ⦃s : Show j⦄ : s.Sound → s.Screened
  soft ⦃X h⦄ : j.soft X h → ∀ a, j.g.On h (flight a X)

/-- Collect calendar requirements, excluding later scene
and analytic closure conclusions. -/
structure Fanfare [Size] [Socket] : Prop where
  usher : j.Usher
  grammar ⦃s : Show j⦄ : s.Sound → s.Grammar
  presence ⦃s : Show j⦄ : s.Sound → s.Presence
  admission ⦃s : Show j⦄ : s.Sound → s.Veil → s.Admission
  fullFare ⦃s : Show j⦄ : s.Sound → s.FullFare
  purse ⦃s : Show j⦄ : s.Sound → s.Purse
  widens ⦃e e' : Age⦄ : e.Valid b → e'.Valid b → e.Widens e' →
    (e.showing j).Widens (e'.showing j)
  exit ⦃s : Show j⦄ : s.Sound → s.Exit
  curtain_plus ⦃s : Show j⦄ : s.Sound → s.CurtainPlus
  weight : Clock.Weight (glow j) (priceTag b)

end Jar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
