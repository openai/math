module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# Working at specified tube widths in a single-cell KT system

Reflecting proof, cell mechanics (ADS hcell), interfaces.

* `Bud.Fits`: the width class at a canopy. It can allow for a dormant
  satellite (color zero, occupation zero) at larger bandwidth:
  then, for instance, the packets in a row not involving the satellite
  still satisfy a sharper bandwidth condition.
* `Stem.Perfect`: well-posedness of constrained linear systems.

We also set up rotations and versions of the tilt size, for cells on the
nearly vertical branch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open scoped Matrix

/-! ## Width -/

/-- Canopy and admissible width, enabling a KT system for an entire cell.
At a primary site we can additionally switch on extended rows. -/
structure DeckOK (C : Canopy) (primary : Bool) (p : ℝ) : Prop where
  tier : Tier p
  valid : C.Valid primary 1.1
  drop : C.drop.Fits p
  nosat : primary = true → C.flag 0 = 0

namespace Bud

structure Fits (C : Canopy) (ext : Bool) (p : ℝ) (x : Bud) : Prop where
  lam : C.Mobile p x.lam
  W : EvenZ p x.W
  X : Sheaf.Fits C ext p x.X

/-! ## Rotations -/

def act (r : KS3) (α : Word) (x : Bud) : Bud :=
  { x with
    w := KS3.rotate r *ᵥ x.w
    W := x.W ∘ KS2.rotate r⁻¹
    X := Sheaf.act r α x.X }

def turn (wind : Word) (θ : K) : Bud → Bud :=
  act (KS3.az θ) (θ • wind)

def Tilt (cost : ℝ) (s : K) (wind : Word) (x : Bud) : Prop :=
  ∀ θ, PriceTilt cost s (turn wind θ x - x)

end Bud

/-! ## Dilation and action -/

/-- Infinitesimal dilation, unitary normalization. -/
def Sheaf.rDil (x : Sheaf) : Sheaf :=
  fun w => KC.I • Pack.mATime 1 (x w)

/-- Dilation preserving energy rather than the L² norm. -/
def Sheaf.dil (a : K) (x : Sheaf) : Sheaf :=
  fun w => K.sqrt a • Pack.rdil a (x w)

/-- Compensate for dilation by adjusting the scalar level. -/
def Bud.dil (a : K) (x : Bud) : Bud :=
  { x with
    b := x.b - x.σ * K.log a
    w := a⁻¹ • x.w
    nu := a⁻¹ • x.nu
    X := Sheaf.dil a x.X }

/-- Quartic action of one cell. -/
def afAction (lam : K) (x : Sheaf) : K :=
  budPair lam (afG lam x) x / 4

/-- Stress at one cell. -/
def Bud.stress [Through] (x : Bud) : K :=
  Through.stress x.ρ x.impact

namespace Mem

/-- Largest width considered in KT-invertibility assertions. -/
abbrev auxTop : ℝ := 1 + a₁

namespace Aux

abbrev Fits (C : Canopy) (ext : Bool) (p : ℝ) (a : Aux) : Prop :=
  a.y.Fits C ext p

def act (r : KS3) (α : Word) (a : Aux) : Aux :=
  { a with y := Bud.act r α a.y }

def turn (wind : Word) (θ : K) : Aux → Aux :=
  act (KS3.az θ) (θ • wind)

/-- An additional size condition. -/
structure Tilt (cost : ℝ) (s : K) (wind : Word) (a : Aux) : Prop where
  y : a.y.Tilt cost s wind
  geo2 (i : Clr) : PriceTilt cost s (a.geo i 2)
  geo3 (i : Clr) : PriceTilt cost s (a.geo i 3)

end Aux

namespace Stem

def act (r : KS3) (α : Word) (s : Stem) : Stem :=
  ⟨Bud.act r α s.toBud, { s.can with frm := r * s.can.frm }⟩

def turn (wind : Word) (θ : K) : Stem → Stem :=
  act (KS3.az θ) (θ • wind)

/-- Data as a tuple (for estimating increments). -/
def chart (s : Stem) :=
  (s.toBud, s.can.frm.1, s.can.flag, s.can.τ, s.can.b, s.can.f)

theorem price_chart (s : Stem) (q : ℝ) : Price q s.chart ↔ Price q s := Iff.rfl

theorem arc_chart (s : K → Stem) : Arc (fun t => (s t).chart) ↔ Arc s := Iff.rfl

def number (s : Stem) (i : Clr) : K :=
  2 * (Pack.kip2 (s.wave i) (s.wave i)).re

/-! ## Good behavior of the KT system -/

/-- A controlled stem at a width `p`. It need not have zero gradient. -/
structure Ready (s : Stem) (primary : Bool) (p : ℝ) : Prop where
  deck : DeckOK s.can primary p
  fits : s.toBud.Fits s.can false p
  top : p ≤ auxTop
  /-- Even a dormant satellite fits at top width. -/
  full : s.can.Fits auxTop
  lam : s.lam = 0
  price : Price (-(c 24 : ℝ)) s
  mass_pos {i} : s.Active i → 0 < waveMass (s.wave i)
  mass {i} : s.Active i → ExactPrice 0 (waveMass (s.wave i))
  number_pos {i} : s.Active i → 0 < s.number i
  number_inv {i} : s.Active i → Price (-10) (s.number i)⁻¹
  pins : s.pins = 0
  pin_one : s.Pin 1
  nu {i} : ¬s.Active i → s.nu i = 0

structure Pole (s : Stem) (wind : Word) : Prop where
  axial (θ : K) : Bud.turn wind θ s.toBud = s.toBud
  frm : ∃ α, s.can.frm = KS3.az α
  const {i} : s.Active i → ∀ φ, s.can.f i φ = s.can.f i 0

variable [Through]

def out (s : Stem) (lock : Bool) : Aux → Aux :=
  if lock then s.lockMap else s.ktMap

/-- Selected solution when the inverse exists in the appropriate tube class.
`primary` here just switches on extended rows when selecting it. -/
def back (s : Stem) (primary lock : Bool) (b : Aux) : Aux :=
  Classical.epsilon fun a : Aux => a.Fits s.can primary auxTop ∧ s.out lock a = b

/-- Response to turning on a dormant satellite. -/
def dose (s : Stem) : Aux :=
  s.back false false { (0 : Aux) with y.lam := 1 }

/-- Perfect inverse behavior, at a single width `q`. -/
structure Kit (s : Stem) (primary ext lock : Bool) (q : ℝ) : Prop where
  back {b : Aux} : b.Fits s.can ext q → (s.back primary lock b).Fits s.can ext q
  out_back {b : Aux} : b.Fits s.can ext q → s.out lock (s.back primary lock b) = b
  back_out {a : Aux} : a.Fits s.can ext q → s.back primary lock (s.out lock a) = a
  price {b : Aux} {r} : b.Fits s.can ext q → Price r b →
    Price (r - c 29) (s.back primary lock b)

/-- A solved stem with well-posed KT systems. -/
structure Perfect (s : Stem) (primary : Bool) (p : ℝ) : Prop extends Ready s primary p where
  solved : s.G = 0
  kit {ext lock q} : ext ≤ primary → lock ≤ !primary → p ≤ q → q ≤ auxTop →
    s.Kit primary ext lock q

end Stem

end Mem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
