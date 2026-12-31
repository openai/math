module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PayG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory

/-!
# Slices through the palette

Reflecting proof (ADS chapter G). We reserve a copy of every
wave for symmetry under inversion. Quadratic forces of waves are
prepaid at each dial. While furthermore we reserve waves over
all chords (encounter times up to the long period), each wave
itself uses just a single chord.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen Filter
open scoped Matrix
open scoped FastInstances

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

def apron : Set (KV 4) :=
  {x | chi x ∈ Pulse.lane Beacon.pilot.width}

/-- Paid data and waves corresponding to labels, at one launch choice. -/
structure Slices where
  f : Dial → Lab.LabTen
  ξ : Dial
  v : KV 4 → Sq 4 K
  phase : Bool → Label K → KV 4 → K
  geom : Bool → Label K → KV 4 → Sq 4 KC
  lift : Label K → KV 4 → Sq 4 K

namespace Slices

variable (a : Slices) (c : Catalyst K)

def dg (l : Label K) (i : Bool) (x : KV 4) : Sq 4 KC :=
  KC.wave (a.phase i l x) • a.geom i l x

abbrev grid := c.labels Dress.D

/-- Force represented by waves and lifts. -/
def owed (x : KV 4) : Sq 4 K :=
  ∫ᶻ l,
    let h v := WAction.d2B kZ (central a.ξ) v v x
    WAction.dB kZ (central a.ξ) (a.lift l) x +
      ∑ i : Bool, (h (Tint.re (a.dg l i)) + h (Tint.im (a.dg l i)))
  ∂(grid c)

open Classical in
def reverse (l : Label K) : Bool :=
  decide (l.slot.copyNum = 1)

def recipe (J : ℝ) (l : Label K) : Catalyst.Recipe :=
  let R := c.recipeOf J l
  bif reverse l then R.turn else R

def weight (J : ℝ) (k : ℕ) (sign : K) (l : Label K) : KC :=
  (bif reverse l then sign else 1) • c.labelWeight J k l

def jac (l : Label K) : Sq 4 K :=
  bif reverse l then Lab.mirDisk else 1

def back (l : Label K) (v : Sq 4 K) : Sq 4 K :=
  jac l * v * jac l

/-- An encounter of a label, at the chord `j`, with the folded
point in the leg chart. -/
def Visits (ξ : Dial) (l : Label K) (i : Bool) (x : KV 4)
    (j : K) (θ : Phase) (y : KV 4) : Prop :=
  let h := j + (bif i then 0 else 1)
  (∃ m, IntK m ∧ j = l.slot.chord + m * Dress.D) ∧
  θ = (h * K.pi) • Dress.speed.ν + h • Phase.deck ∧
  y = jac l *ᵥ ktx (x 0 - h * K.pi) (ksp x) ∧
  (θ,y) ∈ rect i true ξ

structure Field {A B : Type} [Prices A] [Arcs A] [Reps A B]
    (p : ℝ) (u : Label K → KV 4 → A) : Prop where
  lift : LiftsOn (Function.uncurry u) ((grid c).set ×ˢ apron)
  price : ∀ l ∈ (grid c).set, ∀ x ∈ apron, Price p (u l x)
  hol : ∀ l ∈ (grid c).set, ∀ x ∈ apron, Hol (u l) (disc (s 840) x)
  compact : ∀ l ∈ (grid c).set, CompactHol (u l)
  period : ∀ l ∈ (grid c).set, RepeatsOn (u l) apron

variable [Capsule]

structure Sample (w : Ribbon) (J : ℝ) (k : ℕ) (sign : K)
    (l : Label K) (i : Bool) (x : KV 4) : Prop where
  geom_symm : (a.geom i l x).IsSymm
  lift_symm : (a.lift l x).IsSymm
  wave : tint (fun v => WAction.dB kZ (central a.ξ) v x) (a.dg l i) = 0
  phase {j θ y} (hy : Visits a.ξ l i x j θ y) (hq : |off i true a.ξ θ y| ≤ 2) :
    a.phase i l x = w.phase i a.ξ (recipe c J l) θ y
  geom {j θ y} (hy : Visits a.ξ l i x j θ y) : a.geom i l x =
    weight c J k sign l • tint (back l) (w.geom i a.ξ (recipe c J l) θ y)
  lift {j θ y} (hy : Visits a.ξ l true x j θ y) : a.lift l x =
    c.bill J k l • back l (w.lift a.ξ (recipe c J l) θ y)
  off_geom : a.geom i l x ≠ 0 → ∃ j θ y, Visits a.ξ l i x j θ y
  off_lift : a.lift l x ≠ 0 → ∃ j θ y, Visits a.ξ l true x j θ y

structure Good (w : Ribbon) (J : ℝ) (k : ℕ) (sign : K) : Prop where
  pay : PayG (1.94 * k * J) a.f a.ξ a.v
  owes : shell6.EqOn (Lab.stamp Dress.speed.ν (a.f a.ξ) 0) (a.owed c)
  phase (i) : Field c (-1.02 * J) (a.phase i)
  geom (i) : Field c (0.985 * k * J) (a.geom i)
  lift : Field c (1.97 * k * J) a.lift
  sample (l) (hl : l ∈ (grid c).set) (i) :
    ∀ x ∈ apron, a.Sample c w J k sign l i x

class Theory : Prop where
  pay (C : ℝ) (hC : 0 < C) : ∀ᶠ k in atTop, ∀ᶠ J in atTop,
    ∀ (w : Ribbon) (c : Catalyst K) (sign : K), sign ^ 2 = 1 →
      (∃ label, w.Good J C label) →
      c.Good J → c.Balance Dress.D J →
      ∃ a : Slices, a.Good c w J k sign

end Slices

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
