module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission

/-!
# Era rigging with screens

Criteria for solving under additional slot support and symmetry tests.
In particular this can protect axialization on a region.

* A `Tile` specifies a locally stable screen. We can finish with
  optical averaging. The earlier excursions of the oracle require
  a region closed under trips.
* A `Rail` additionally compares slots and their sky fees along
  ray rides. With this in place we can do oscillator elimination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Place Aurora
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book} {j : Jar b}

def Ret.release : Ret → ℕ → Prop
  | .mac none, _ => False
  | .mac (some j), k => j ≤ k
  | _, _ => True

/-- Nonlocal axial sample allowed at this retention. -/
structure Ride (s : Show j) (t : Ret) (d d' : SeatPoint) (k : Stem j.a) : Prop where
  fixed : d.1 = d'.1 ∧ d.2.1 = d'.2.1
  speaks : s.Speaks d k
  child : s.Speaks d' k
  step : b.Step d.2.2 d'.2.2
  day : max (j.a.cartDay d'.2.2 - j.a.cartDay d.2.2) 0 ≺ₖ 1
  birth : max (j.a.birth k.c k.r.node - j.a.cartDay d'.2.2) 0 ≺ₖ 1
  release : t.release k.r.node.date.val
  seats : ∃ q q', j.Point k.c d q ∧ j.Point k.c d' q' ∧
    q' = move j.a k.c k.r q (q' 3 - q 3)

namespace Gate

/-- Spatial projection of the fee test region. -/
def focus (g : Gate m) : Set K4 :=
  {x | g.axis (0, 0, x)}

/-- Same requirements (and, if in force, fees). -/
def Matches (g : Gate m) (d d' : PixelSite) (l : Label m) : Prop :=
  (g.ok d l ↔ g.ok d' l) ∧
  (g.axis d → g.ok d l → ∀ u, g.weight u d l = g.weight u d' l)

variable (g : Gate b.page)

/-- Stable screen. The G-only slots have a special band requirement;
then screening commutes well with projection all the way to individual
modes. -/
structure Tile (s : Show j) (l : Load) : Prop extends g.Valid s.canvas where
  axis {d} : g.axis d ↔ d.2.2 ∈ g.focus
  halo {x} : x ∈ g.focus → Fuzzy |b.ann.level x| (2 * b.dial.Hdiam)
  closed : Closed b l g.focus
  plate {x y} : Price (101 * b.d) (y - x) → x ∈ g.focus → y ∈ g.focus
  still {x y} : Price (101 * b.d) (y - x) → x ∈ g.quiet → y ∈ g.quiet
  band {x y} : Price (101 * b.d) (y - x) →
    ∀ a θ θ' k, g.Matches (a, θ, x) (a, θ', y) (0, k)
  fixed : ∃ w, ∀ ⦃x y⦄, Price w (y - x) → ∀ a θ k, g.Matches (a, θ, x) (a, θ, y) k

/-- If an active slot can sample the child, it should be allowed through the
screen at the parent, and the parent tests should follow from child tests. -/
structure Ticketed (g : Gate m) (d d' : PixelSite) (k : Label m) : Prop where
  ok : g.ok d k
  fee : g.axis d → g.axis d' ∧ ∀ u, g.weight u d k = g.weight u d' k
  quiet : d.2.2 ∈ g.quiet → d'.2.2 ∈ g.quiet

/-- Additional checks for the oscillator operators. -/
structure Rail (s : Show j) (t : Ret) (U : Set K4) : Prop where
  ride {d d' k} : Ride s t d d' k → d'.2.2 ∈ U →
    CartInt k.word → s.Admits d k.word → s.Admits d' k.word →
    g.ok d' k.word → g.Ticketed d d' k.word
  focus : t = .full → g.focus = ∅
  quiet : t = .full → g.quiet = ∅
  global : t = .full → ∀ d d' k, g.ok d (0,k) → g.ok d' (0,k)

end Gate

/-- Hop displacing by a vector. -/
def Hop.shift (v : K4) : Hop m where
  back d _ := (d.1, d.2.1, d.2.2 + v)
  mul _ _ := 1

namespace Office

variable [Size] [Socket] (o : Office b) (s : Show o.toJar) (τ : Season) (g : Gate b.page)

/-- Further screened scalar fields. -/
def booth : Space (Site (Fin (G.dim b.page))) :=
  fun f => o.space s τ f ∧ g.Holds f

/-- Closure claims with screening. -/
structure Corner (l : Load) : Prop where
  room : o.rig.Room l o.ether (o.booth s τ g)
  buzz (t) {f} : (o.booth s τ g).Matrix f →
    (o.booth s τ g).Matrix (fun z =>
      (o.rig.dock.buzz t).play (Clock.osc (fun u => f (z.1, u))) z.2)
  place {t} : (t = .full → s.program.stage ≠ .late) →
    g.Rail s t Set.univ → o.rig.Place l o.ether (o.booth s τ g) t
  small_CT {t U} : (t = .full → s.program.stage ≠ .late) → g.Rail s t U →
    ∀ {f}, (o.booth s τ g).Matrix f → (∀ a k x, x ∉ U → f (a, k, x) = 0) →
    (o.booth s τ g).Matrix (fun z =>
      (o.rig.dock.ops t).C (Clock.osc (fun u => f (z.1, u))) z.2) ∧
    (o.booth s τ g).Matrix (fun z =>
      (o.rig.dock.ops t).T (Clock.osc (fun u => f (z.1, u))) z.2)

/-- Screened certification. -/
structure Guarded : Prop where
  ether {c} : o.ether c → ∀ a u z, Fuzzy |b.ann.level z.1| (2 * b.dial.Hdiam) →
    c (a + Pi.single 1 u) z = c a z
  corner {s : Show o.toJar} {τ : Season} {g : Gate b.page} {l} :
    s.Valid → τ.Valid → g.Tile s l → o.Corner s τ g l

end Office

namespace Gate
variable {s : Show j} {l : Load} {t : Ret} {U V : Set K4}

/-- No extra screening. -/
def blank : Gate m where
  ok _ _ := True
  axis _ := False
  weight _ _ _ := 1
  quiet := ∅

theorem blank_holds [Size] [Socket] (y : Film m) : blank.Holds y where
  ok _ _ := trivial
  axis _ h := h.elim
  quiet h := False.elim h

theorem blank_tile : blank.Tile s l where
  zero _ := trivial
  add _ _ _ _ _ _ := trivial
  weight_zero _ _ := rfl
  weight_add _ _ _ _ _ _ h := h.elim
  axis := Iff.rfl
  halo h := False.elim h
  closed _ _ h := False.elim h
  plate _ h := False.elim h
  still _ h := False.elim h
  band _ _ _ _ _ := ⟨Iff.rfl, fun _ _ _ => rfl⟩
  fixed := ⟨0, fun _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ _ => rfl⟩⟩

theorem blank_rail : blank.Rail s t U where
  ride _ _ _ _ _ _ := ⟨trivial, False.elim, False.elim⟩
  focus _ := rfl
  quiet _ := rfl
  global _ _ _ _ _ := trivial

variable {g : Gate b.page}

theorem Tile.bare (h : g.Tile s l) : g.Tile s .bare :=
  { h with closed := .bare }

theorem Tile.of_full (h : g.Tile s .full) : g.Tile s l :=
  { h with closed := h.closed.of_full }

theorem Rail.subset (h : g.Rail s t V) (hsub : U ⊆ V) : g.Rail s t U :=
  { h with ride := fun hr hm => h.ride hr (hsub hm) }

theorem Rail.mac_none : g.Rail s (.mac none) U where
  ride h := False.elim h.release
  focus h := by cases h
  quiet h := by cases h
  global h := by cases h

end Gate

@[simp] theorem Office.booth_blank [Size] [Socket]
    (o : Office b) (s : Show o.toJar) (τ : Season) :
    o.booth s τ .blank = o.space s τ := by
  funext y
  exact propext (and_iff_left (Gate.blank_holds y))

/-! ## Ceremonies

Regularity for families of screens (at the bare, mac settings).
Here the scans don't move the spatial or observer point, but
can move slot labels. Solving in such families requires
a compatibility check on small displacements, and compatibility
with the mac operators.
-/

/-- A set of scans, with common scan rule. -/
structure Ceremony (m : Menu) where
  wash : Wash
  scans : Set (Scan m)

/-- Criteria on ceremonies for dealing with products and derivatives. -/
structure Ceremony.Valid (c : Ceremony b.page) (s : Show j) : Prop where
  valid : ({ s.canvas with scans := c.scans }).Valid
  wash {p} : p ∈ c.scans → p.wash = c.wash
  path {p} : p ∈ c.scans → ∀ t, p.path t = p.path 0
  tiny : ∃ v, ∀ ⦃h⦄, Price v h → ∀ ⦃p⦄, p ∈ c.scans →
    (Hop.shift h).Safe s.Admits p c.scans
  cover (d) : ∃ p ∈ c.scans, p.path 0 = d

variable [Size] [Socket]

abbrev packet (m : Menu) :=
  Air → MP (Fin (G.dim m))

def Ceremony.sound (c : Ceremony m) (y : K → Film m) : Prop :=
  ∀ s ∈ c.scans, s.Tunes fun t => seat (y t)

def Ceremony.matrix (c : Ceremony m) (y : K → packet m) : Prop :=
  ∀ i j, c.sound (fun t z => y t z.1 z.2 i j)

/-- No G-only frequencies. -/
abbrev hushed (m : Menu) : Space (Site (Fin (G.dim m))) :=
  Confined (fun k => ¬ groupG k)

/-- Has no G-only frequencies. -/
def Hushed (y : packet m) : Prop :=
  (hushed m).Matrix (fun z => y z.1 z.2)

namespace Office
variable (o : Office b) (s : Show o.toJar) (τ : Season)

/-- Screened computing environment. -/
def tent (g : Gate b.page) : Hearth (Fin (G.dim b.page)) :=
  o.rig.hearth o.ether (o.booth s τ g)

/-- Steps for scans with the bare mac solver. Check on house fields;
use gates inside the house to ensure hushed. -/
structure Angled (c : Ceremony b.page) : Prop where
  buzz (date) {y} :
    (∀ t ∈ c.wash.set, (o.house s τ).Has (y t) ∧ Hushed (y t) ∧
      ∀ a, Clock.mean (y t a) = 0) →
    c.matrix y → c.matrix (fun t a => (o.rig.dock.buzz (.mac date)).play (y t a))
  C (date) {y} :
    (∀ t ∈ c.wash.set, (o.house s τ).Has (y t) ∧ Hushed (y t)) →
    c.matrix y → c.matrix (fun t a => (o.rig.dock.ops (.mac date)).C (Clock.osc (y t a)))

  T (date) {y} :
    (∀ t ∈ c.wash.set, (o.house s τ).Has (y t) ∧ Hushed (y t)) →
    c.matrix y → c.matrix (fun t a => (o.rig.dock.ops (.mac date)).T (Clock.osc (y t a)))

end Office

/-! ## Slice checks -/

/-- Agreement at fixed sky and angle on a region, up to a clock shift. -/
def Slice (U : Set K4) (a a' : Air) (θ θ' : K) (z : Label m) (y y' : packet m) : Prop :=
  ∀ ⦃X⦄, X ∈ U → ∀ v, y a (pack (v, θ), X) = y' a' (pack (v + z, θ'), X)

namespace Office
variable (o : Office b) (s : Show o.toJar) (τ : Season)

/-- Local mac properties, without moving the observation point.
With empty retention date this includes C and T. -/
structure Shunt : Prop where
  buzz (date) {y y'} : (o.house s τ).Has y → Hushed y → (∀ a, Clock.mean (y a) = 0) →
    (o.house s τ).Has y' → Hushed y' → (∀ a, Clock.mean (y' a) = 0) →
    ∀ {U a a' θ θ' z}, Slice U a a' θ θ' z y y' →
      Slice U a a' θ θ' z
        (fun u => (o.rig.dock.buzz (.mac date)).play (y u))
        (fun u => (o.rig.dock.buzz (.mac date)).play (y' u))
  CT {y y'} : (o.house s τ).Has y → Hushed y → (o.house s τ).Has y' → Hushed y' →
    ∀ {U a a' θ θ' z}, Slice U a a' θ θ' z y y' →
      Slice U a a' θ θ' z
        (fun u => (o.rig.dock.ops (.mac none)).C (Clock.osc (y u)))
        (fun u => (o.rig.dock.ops (.mac none)).C (Clock.osc (y' u))) ∧
      Slice U a a' θ θ' z
        (fun u => (o.rig.dock.ops (.mac none)).T (Clock.osc (y u)))
        (fun u => (o.rig.dock.ops (.mac none)).T (Clock.osc (y' u)))
  mode (k X) : CartInt k → k ≠ 0 → ∃ C T : KM →ₗ[KC] KM,
    ∀ y, (o.house s τ).Has y → ∀ a,
     Clock.mode ((o.rig.dock.ops (.mac none)).C (Clock.osc (y a))) k X =
       C (Clock.mode (y a) k X) ∧
     Clock.mode ((o.rig.dock.ops (.mac none)).T (Clock.osc (y a))) k X =
       T (Clock.mode (y a) k X)

end Office

namespace Office
variable (o : Office b) (s : Show o.toJar) (τ : Season)

/-- Bare mac fuel that keeps out G-only modes with some screen. -/
def Filtered (date : Option ℕ) (k : Fuel (Fin (G.dim b.page))) : Prop :=
  ∃ g : Gate b.page, g.Tile s .bare ∧ g.Rail s (.mac date) Set.univ ∧
    o.booth s τ g ≤ hushed b.page ∧
    (o.tent s τ g).Paid (o.rig.furnace (.mac date)) .bare k

/-- Scan compatibility and locality claims for screened solving. -/
structure Valve : Prop where
  ceremony (date) {c : Ceremony b.page} : c.Valid s → o.Angled s τ c →
    ∀ {k : K → Fuel (Fin (G.dim b.page))},
      (∀ t ∈ c.wash.set, o.Filtered s τ date (k t)) →
      c.matrix (fun t a => inert ((k t).1 a)) → c.matrix (fun t => (k t).2) →
      c.matrix (fun t => (o.rig.solve (.mac date) .bare (k t)).y) ∧
      c.matrix (fun t => (o.rig.solve (.mac date) .bare (k t)).F)
  slice {k k'} : o.Filtered s τ none k → o.Filtered s τ none k' →
    ∀ {U a a' θ θ' z}, (∀ x ∈ U, ∃ p : ℝ, disc p x ⊆ U) →
    Set.EqOn (k.1 a) (k'.1 a') U →
    Slice U a a' θ θ' z k.2 k'.2 →
    Slice U a a' θ θ' z
      (o.rig.solve (.mac none) .bare k).y (o.rig.solve (.mac none) .bare k').y ∧
    Slice U a a' θ θ' z
      (o.rig.solve (.mac none) .bare k).F (o.rig.solve (.mac none) .bare k').F

end Office

/-- Bare mac solver properties. -/
class CeremonyTheory : Prop where
  valve [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
    {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season} :
    o.Hot → o.Guarded → s.Valid → τ.Valid → o.Shunt s τ → o.Valve s τ

/-! ## Seat formulas -/

/-- Fix the sky, yaw coordinate, and slot. -/
def still (a : Air) (θ : K) (l : Label m) (y : packet m) : MF :=
  fun x => seat (fun z => y z.1 z.2) (a, θ, x) l

/-- Cooker kernels pinning down slot actions in the E sector. -/
structure Office.Pins (o : Office b) (s : Show o.toJar) (τ : Season) : Prop where
  C (r) {y} : (r = .full → s.program.stage ≠ .late) → (o.house s τ).Has y →
    ∀ a θ l, CartInt l → l.1 ≠ 0 →
      still a θ l (fun u => (o.rig.dock.ops r).C (Clock.osc (y u))) =
        let k := pack (l,0); let f := o.rig.dock.horn.C k (still a θ l y)
        f - o.rig.dock.buzz r k f
  T (r) {y} : (r = .full → s.program.stage ≠ .late) → (o.house s τ).Has y →
    ∀ a θ l, CartInt l → l.1 ≠ 0 →
      still a θ l (fun u => (o.rig.dock.ops r).T (Clock.osc (y u))) =
        let k := pack (l,0); let f := o.rig.dock.horn.T k (still a θ l y)
        f - o.rig.dock.buzz r k f
  buzz (r) {y} : (o.house s τ).Has y → ∀ a θ l, CartInt l → l.1 ≠ 0 →
    still a θ l (fun u => (o.rig.dock.buzz r).play (Clock.osc (y u))) =
      o.rig.dock.buzz r (pack (l,0)) (still a θ l y)

end

open ZoomCalc Place Aurora

/-- Suitability for axial elimination. -/
class World [Request] [Design] [Forecast] [Size] [Socket] [Charter] : Prop where
  hot [Zoom] {i z o} : Office.Honest i z o → o.Hot
  guarded [Zoom] {i z o} : Office.Honest i z o → o.Guarded
  sleet [Zoom] {i z o} : Office.Honest i z o → o.Sleet
  shunt [Zoom] {i z o} : Office.Honest i z o → ∀ {s : Show o.toJar} {τ : Season},
    s.Valid → τ.Valid → o.Shunt s τ
  valve [Zoom] {i z o} : Office.Honest i z o → ∀ {s : Show o.toJar} {τ : Season},
    s.Valid → τ.Valid → o.Valve s τ
  pins [Zoom] {i z o} : Office.Honest i z o → ∀ {s : Show o.toJar} {τ : Season},
    s.Valid → τ.Valid → o.Pins s τ
  seed_wave [Zoom] {i z o} : Office.Honest i z o → ∀ {s : Show o.toJar} {τ : Season},
    s.Valid → τ.Valid → ∀ {F}, s.Contract F →
    (s.program.stage = .idle → s.Offers
      ⟨(Book.openSet i.y i.h).blank, 0.76*i.y.nextDialPrices.W, i.y.x*c 170, True⟩ F) →
      (o.house s τ).Wave (o.seed F)

namespace Office.Honest
export World (hot guarded sleet shunt valve pins seed_wave)

end Office.Honest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
