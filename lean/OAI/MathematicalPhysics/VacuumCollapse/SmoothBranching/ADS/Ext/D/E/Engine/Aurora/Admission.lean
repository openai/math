module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence

/-!
# Admission and its consequences

API of rules for the calendar at any sound show.
In addition to the geometric rules themselves (see `Showtime`) this includes

* decoding a single-ray word as a stem witness (including the case
  that only a competing witness is given),
* copy cost of a witness and its admissibility in a late show,
* compatibility with axial shifts and very small or weather changes,
* fee correction to and from the leg phases,
* cost of existing axial cash digits of witnesses in older transactions
  at the current age.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Place G.Head
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

namespace Show

section
variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
variable {e e' : Code b.page K} {y y' : Slate b.page K}

theorem Entry.add (u : s.Entry d c job e y) (v : s.Entry d c job e' y') :
    s.Entry d c job (e+e') (y+y') :=
  ⟨u.toActive, u.witness.add v.witness, by rw [map_add, u.wire, v.wire]⟩

theorem Entry.zero (u : s.Active d c job) :
    s.Entry d c job 0 0 :=
  ⟨u, .zero, map_zero _⟩

theorem Entry.neg (u : s.Entry d c job e y) :
    s.Entry d c job (-e) (-y) :=
  ⟨u.toActive, u.witness.neg, by rw [map_neg, u.wire]⟩

theorem Entry.sub (u : s.Entry d c job e y) (v : s.Entry d c job e' y') :
    s.Entry d c job (e-e') (y-y') :=
  ⟨u.toActive, u.witness.sub v.witness, by rw [map_sub, u.wire, v.wire]⟩

variable (s)

/-- Rays active. -/
def Hit (d : SeatPoint) (c : j.a.Cell) (job : Job b.page) (r : Ray b.page) :=
  s.program.Hit c job (j.here c d) r

/-- A stem that speaks in the slot and fits the budget. -/
structure Speaks (d : SeatPoint) (k : Stem j.a) : Prop where
  active : s.Active d k.c k.job
  visible : k.r.Visible k.x
  ne : k.x ≠ 0
  budget : Budget j.a j.g s.program.level k.job k.x
  hit : s.Hit d k.c k.job k.r

variable {s}

theorem Speaks.entry {k : Stem j.a} (u : s.Speaks d k) :
    s.Entry d k.c k.job k.code k.page :=
  ⟨u.active, .put u.hit u.budget, rfl⟩

/-- Consequences of speaking. -/
structure Read (k : Stem j.a) : Prop where
  single : k.code.Single
  ne : k.code ≠ 0
  point : k.code.point = k.r
  phrase : k.code.phrase = k.x
  price : Price (-b.i 3) k.x

end
variable (s : Show j)

/-- Well formed late show: invests the same budget level in raw G as in E.
This includes showing any late age. -/
def Replete := s.program.stage = .late ∧ s.program.raw = s.program.level

/-- A single wing in the slot. -/
def Wing (d : SeatPoint) (c : j.a.Cell) (job : Job b.page) (n : Node b.page) :=
  n.job = job ∧ s.program.Allows n ∧
    j.a.OnNode c ((j.a.lensAt c).back (j.here c d)) s.program.pad n

/-- Which rays can be present? Consequences of the placement. -/
structure Occupancy : Prop where
  wing ⦃d c job n⦄ : s.Active d c job → s.Wing d c job n →
    {r | s.Hit d c job r} = n.wing ∧
    (¬ s.Open d.2.2 → n.kind ≠ .cut)
  crossing ⦃d c job⦄ : s.Active d c job → (∃ r, s.Hit d c job r) →
    (∃ n, s.Wing d c job n) ∨ (∃ r r', {t | s.Hit d c job t} = ({r, r'} : Set _))
  cluster ⦃d c job e y⦄ : s.Entry d c job e y → y ≠ 0 →
    ∀ dates, (∀ r, y r ≠ 0 → r.node.date ∈ dates) → Atlas.Cluster y job dates

/-- Consequences of slot geometry and budget arithmetic. -/
structure Grammar : Prop extends s.Occupancy where
  single ⦃d c job e y⦄ : s.Entry d c job e y → e.Single →
    (e.point.node.job = job ∧
      Place.wire (j.a.lane c job) (e.point.put e.phrase) = e ∧
      s.Speaks d (c, e.point, e.phrase))
  read ⦃d k⦄ : s.Speaks d k → Read (j := j) k
  price ⦃d c job e y⦄ : s.Entry d c job e y →
    Price (-b.i 3) y ∧ Price (-j.wide) e
  young ⦃d c job e y⦄ : s.Entry d c job e y → s.Open d.2.2 → Shear.Young y
  copy_eq ⦃d c job e y y'⦄ : s.Entry d c job e y → s.Entry d c job e y' →
    ¬ s.Open d.2.2 → Slate.copy y = Slate.copy y'

/-- Consequences also using G activation and raw budgets. -/
structure Affordable : Prop where
  price ⦃d l⦄ : s.Admits d l → Price (-j.wide) l
  zero (d) : s.Admits d 0
  neg ⦃d l⦄ : s.Admits d l → s.Admits d (-l)
  add ⦃d l l'⦄ : s.Admits d l → s.Admits d l' → s.Admits d (l+l')
  entry ⦃d c job e y⦄ : s.Entry d c job e y → s.Replete → s.Admits d (e, Slate.copy y)
  pay ⦃d c job e y⦄ : s.Entry d c job e y →
    RawBudget b.f j.g s.program.raw (Slate.copy y) → s.LitUp d.2.2 (Slate.copy y) →
    s.CellarOK (e, Slate.copy y) → s.Admits d (e, Slate.copy y)
  fare ⦃k : Stem j.a⦄ : s.Replete → j.a.works k.c k.job →
    Budget j.a j.g s.program.level k.job k.x →
    Price (-s.time) (k.bill * b.cashUnit) →
    s.Fare s.widths k

/-- Keeping a seat with the same possibilities. -/
structure Also (d d' : SeatPoint) : Prop where
  lit : b.Lit d.2.2 ↔ b.Lit d'.2.2
  open_slot : b.Lit d.2.2 → (s.Open d.2.2 ↔ s.Open d'.2.2)
  active {c job} : s.Active d c job ↔ s.Active d' c job
  hit {c job r} : s.Active d c job → (s.Hit d c job r ↔ s.Hit d' c job r)
  node {c job w n} : s.Active d c job → w ≤ s.x →
    (j.a.OnNode c ((j.a.lensAt c).back (j.here c d)) w n ↔
     j.a.OnNode c ((j.a.lensAt c).back (j.here c d')) w n)
  entry {c job e y} : s.Entry d c job e y ↔ s.Entry d' c job e y
  speaks {k} : s.Speaks d k ↔ s.Speaks d' k
  admits {l} : s.Admits d l ↔ s.Admits d' l

/-- Stability under small moves. Sky shifts in coordinate 1 are unrestricted. -/
structure Sturdy : Prop where
  flight ⦃d d' v⦄ : flight v d.2.2 = d'.2.2 → j.beat d = j.beat d' → s.Also d d'
  shift (d ζ) : j.yaw (PixelSite.shift d ζ).1 d.2.2 = j.yaw d.1 d.2.2 ∧
    s.Also d (PixelSite.shift d ζ)
  pose ⦃d t t'⦄ : s.ZoomPose s.day d → t ∈ delta → t' ∈ delta →
    b.Lit (d t).2.2 → s.Also (d t) (d t')
  small ⦃d d' : SeatPoint⦄ : b.Lit d.2.2 → High (100*b.d) (d'-d) → s.Also d d'
  wide ⦃d d' : SeatPoint⦄ : b.Lit d.2.2 → High j.wide (d'-d) → s.Also d d'
  tiny ⦃d : K → SeatPoint⦄ : Arc d → Set.MapsTo d delta (disc j.wide (d 0)) →
    b.Lit (d 0).2.2 → s.ZoomPose s.day d

/-- Deck and fee correction when using the copy of an E witness. -/
structure Curtain (c : j.a.Cell) (job : Job b.page) (d : SeatPoint)
    (e : Code b.page K) (y : Slate b.page K) : Prop where
  theme {p} : p ∈ j.a.window c → b.ann.pocketChart p = flight d.1 d.2.2 →
    KC.phase (j.a.theme c y (j.beat d) (j.here c d)) =
    KC.phase (j.a.theme c y (j.beat d) p)
  unit : conj (s.dye d (e, Slate.copy y)) * s.dye d (e, Slate.copy y) = 1
  shift (ζ) : s.dye (PixelSite.shift d ζ) (e, Slate.copy y) =
    s.dye d (e, Slate.copy y) * KC.phase ((Slate.cash y * b.mz - j.a.toll c y) * ζ)
  ratio ⦃d' t⦄ : s.program.delay job = false → Price (-s.time) (Slate.cash y * b.cashUnit) →
    s.ZoomPose s.day d' → t ∈ delta → d' t = d →
    Arc fun z => s.dye (d' z) (e, Slate.copy y) *
      KC.phase (j.a.theme c y (j.beat (d' z)) (j.here c (d' z)))

/-- Affordable cash. A relation with the age is included as a hypothesis. -/
structure Aged : Prop where
  cash (u : Age) : u.Valid b → s.program = u.program j.a → s.time = (u.widths b).time →
    ∀ ⦃c job d e y⦄, s.Entry d c job e y →
    (∀ r, y r ≠ 0 → r.node.date.val < u.j) →
    Price (-s.time) (Slate.cash y * b.cashUnit)

/-- Facts also involving G dyes. -/
structure Payable : Prop where
  canvas : s.canvas.Valid
  unit ⦃d l⦄ : s.Admits d l → conj (s.dye d l) * s.dye d l = 1
  curtain ⦃d c job e y⦄ : s.Entry d c job e y → s.Curtain c job d e y
  tiny ⦃d : K → SeatPoint⦄ ⦃l⦄ : Arc d → Set.MapsTo d delta (disc j.wide (d 0)) →
    b.Lit (d 0).2.2 → s.Admits (d 0) l → Arc (fun z => s.dye (d z) l)
  wide (l) ⦃f : SeatPoint → KC⦄ : Lifts f →
    (∀ d, f d ≠ 0 → b.Lit d.2.2 ∧ s.Admits d l) →
    (∀ d, s.ZoomPose s.day d → Arc fun z => s.dye (d z) l * f (d z)) →
    UniformZ j.wide f

structure Admission : Prop where
  grammar : s.Grammar
  affordable : s.Affordable
  sturdy : s.Sturdy
  aged : s.Aged
  payable : s.Payable

end Show

namespace Vignette

variable (v : Vignette j)

/-- Where a coin can be needed. -/
def faces (j : Jar b) : Set (KV 4 × Code b.page K) :=
  {z | ∃ (s : Show j), s.Sound ∧
    ∃ d k, s.Speaks d k ∧ d.2.2 = z.1 ∧ k.code = z.2}

/-- Leg coin. Through entry of a single ray, pays the coin of the ray. -/
structure Coinage : Prop where
  zero (X) : v.coin X 0 = 0
  speaks ⦃s : Show j⦄ : s.Sound → ∀ ⦃d k⦄, s.Speaks d k →
    v.coin d.2.2 k.code = j.a.coin k.c k.r k.x ∧
    IntK (v.coin d.2.2 k.code / b.mz) ∧ Price (-j.wide) (v.coin d.2.2 k.code)
  lift : LiftsOn (Function.uncurry v.coin) {z | z ∈ faces j ∨ z.2 = 0}

end Vignette

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
