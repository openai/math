module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Scales

/-!
# Primary poses

Vocabulary for solving the primary by the compensated membrane
method, ADS §H (“Solving with the compensating field”).
We start with the design from `Book` and vary the times and minority
energy fractions.

A chamber consists of a majority (positive) and minority (negative)
ruling, each with a single color. These use colors 1,2 for the first
chamber, 3,4 for the second, and so on. Frequencies are locked
throughout: we even fix each carrier's integer winding. Nor do
we vary the radii or the individual chamber masses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open Wave.Mem (plume slip)

variable [Request] [Design] [Book] [Block]

/-- Times and (large log × minority energy fractions). -/
abbrev Pose := (Chamber → K) × (Chamber → K)

/-- A ruling. `true` for the minority. -/
abbrev Side := Chamber × Bool

namespace Pose

def major (i : Chamber) : Side := (i, false)

def minor (i : Chamber) : Side := (i, true)

/-- Primary positive large log. -/
def logPlume : K := -K.log plume

/-- Slight unclarity allowed in timing. -/
def haze : K := K.exp (K.log slip / 1024)

def T (p : Pose) : Chamber → K := p.1

def b (p : Pose) : Chamber → K := p.2

def R (i : Chamber) : K := K.real (book.R i)

def mass (i : Chamber) : K := K.real (book.factor * book.m i)

def energy (p : Pose) (e : Side) : K :=
  let u := p.b e.1 / logPlume
  mass e.1 * (if e.2 then u else 1 - u)

/-- Limiting b. -/
def targetB (i : Chamber) : K := K.real (book.lock i / (2 * book.m i))

/-- Signed radius. -/
def beta (e : Side) : K := if e.2 then -R e.1 else R e.1

/-- Desired frequency, rescaled by the semiclassical factor. -/
def aim (e : Side) : K :=
  if e.2 then slip^2 * K.real (book.fm e.1) else K.real (book.fp e.1)

/-- Even integer carrier winding. -/
def omega (e : Side) : K := 2 * K.floor (beta e * aim e / (2 * plume^2))

/-- Actual frequency, rescaled. -/
def f (e : Side) : K := omega e * plume^2 / beta e

structure Valid (p : Pose) : Prop where
  time (i : Chamber) : |p.T i - K.real (book.T i)| ≤ haze
  lo (i : Chamber) : 0.95 * targetB i ≤ p.b i
  hi (i : Chamber) : p.b i ≤ 1.05 * targetB i

variable [Loom]

/-- Index among colors. -/
def clr (e : Side) : Clr :=
  Fin.ofNat _ (2 * e.1.val + if e.2 then 2 else 1)

/-- Fill the primary colors with data from a table, using zero elsewhere. -/
def color (g : Side → K) : Word :=
  fun i => ∑ e, if i = clr e then g e else 0

/-- Carrier energies. -/
def ears (p : Pose) : Word := color p.energy

/-- Carrier winding. -/
def wind : Word := color omega

/-- The family of ray-tube rows. -/
def can (p : Pose) : Canopy where
  frm := 1
  flag := color fun e =>
    let a : K := ((clr (major e.1)).val : K)
    if e.2 then -a else a
  τ := color fun e => p.T e.1
  b := color fun e => R e.1
  f i _ := color (fun e => f e / plume^2) i

end Pose

/-- The design lets us use slowly infinite labels in primary
nondegeneracy tests. `cap` controls how far out. -/
class Fence where
  cap : K
  large (x : ℝ) : K.real x < cap

/-- Primary restrictions on Loom sizes. -/
class Fenced [Loom] [Fence] : Prop where
  lt : Loom.L < Fence.cap
  size : 2 * book.n < Loom.nclr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
