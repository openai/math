module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radiation and charges on past null infinity

The cuts used to prescribe AP data need not be cuts of constant Bondi time.
We use translates by ℓ ≤ 1 spherical harmonics to admit rockets. This
file gives the lapse and radiation data for this prescription, together
with the integral formulas recovering the scri trace (given initial charges)
including the Weyl components. There is also an angular scale `e` to cover
configurations infinitely zoomed in.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff

/-- Cut parameter `v` × angular spinor `u` (always used off zero). -/
abbrev Sky := ℝ × Q

/-- Spin field on null infinity; the spin weight is enforced as needed. -/
abbrev Beam := Sky → ℂ

/-- Translation coefficients. -/
abbrev Shift := ℝ × (Fin 3 → ℝ)

/-- Time-dependent shift coefficients. -/
abbrev Tilt := ℝ → Shift

/-- Function of direction coded by a translation. -/
def aim (b : Shift) (N : Fin 3 → ℝ) : ℝ :=
  b.1 + b.2 ⬝ᵥ N

def tilt (L : Tilt) (p : Sky) : ℝ :=
  aim (L p.1) (n p.2)

/-- Standard lapse. -/
def level : Tilt := fun _ => (1, 0)

/-- Spin at every time. -/
def Weight (k : ℤ) (f : Beam) : Prop :=
  ∀ v, Spin k (fun u => f (v,u))

/-- Regular radiation datum on a range of cuts; functions admit smooth
extensions locally at the cuts, and the spin symmetry is exact. `S` is
geometric shear in spin-two form: in complex angular dyad `z`, the angular
tensor is `2 Re (S z̄²)`. Equivalently it is half the metric-`w` derivative.
There is no angular scale in these conditions. -/
structure Live (L : Tilt) (S : Beam) (I : Set ℝ) : Prop where
  cdL {v} : v ∈ I → ContDiffAt ℝ ∞ L v
  pos {v} : v ∈ I → ∀ u : Q, u ≠ 0 → 0 < tilt L (v,u)
  cdS {v} : v ∈ I → ∀ u : Q, u ≠ 0 → ContDiffAt ℝ ∞ S (v,u)
  spin : Weight 2 S

def dvS {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Sky → F) (p : Sky) : F :=
  deriv (fun v => f (v,p.2)) p.1

def dz (f : Beam) (p : Sky) : ℂ :=
  eth (fun u => f (p.1,u)) p.2

def dzBar (f : Beam) (p : Sky) : ℂ :=
  ethBar (fun u => f (p.1,u)) p.2

/-- Derivative in retarded affine parameter on a generator (here advanced). -/
def dot (L : Tilt) (f : Beam) (p : Sky) : ℂ :=
  dvS f p / tilt L p

/-- Scaled angular gradient of log lapse. -/
def kick (e : ℝ) (L : Tilt) (p : Sky) : ℂ :=
  e * dyad p.2 (L p.1).2 / tilt L p

def weyl0 (L : Tilt) (S : Beam) : Beam := fun p =>
  conj (dot L (dot L S) p)

def weyl1 (e : ℝ) (L : Tilt) (S : Beam) : Beam := fun p =>
  e * conj (dz (dot L S) p)

def weyl2 (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (m : ℝ) : ℂ :=
  (e:ℂ)^2 * conj (dz (dz S) p) - S p * conj (dot L S p) + m

/-- Three charges: mass aspect corrected to pure flux form, and
Weyl components three and four. -/
abbrev Bill := ℝ × ℂ × ℂ

abbrev Bill.mass (b : Bill) : ℝ := b.1
abbrev Bill.third (b : Bill) : ℂ := b.2.1
abbrev Bill.fourth (b : Bill) : ℂ := b.2.2

/-- Admissible initial charges on a cut. -/
structure Cash (b : Q → Bill) : Prop where
  cd {u} : u ≠ 0 → ContDiffAt ℝ ∞ b u
  mass : SpinZero fun u => (b u).mass
  third : Spin 1 fun u => (b u).third
  fourth : Spin 2 fun u => (b u).fourth

/-- The RHS for the first charge. Note the absence of any angular
derivative. It is nonnegative when the lapse is positive. -/
def flux (L : Tilt) (S : Beam) (p : Sky) : ℝ :=
  tilt L p * Complex.normSq (dot L S p)

/-- The RHS for the v-derivative of Weyl component j+1 at scri.
`a` and `b` at this stage stand for components j-1 and j. -/
def source (e : ℝ) (L : Tilt) (S : Beam) (j : ℕ) (a b : Beam) (p : Sky) : ℂ :=
  tilt L p * (e * dzBar b p + (j+1:ℂ) * kick e L p * b p - j * S p * a p)

def haul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    (f₀ : Q → F) (f : Sky → F) (p : Sky) : F :=
  f₀ p.2 + ∫ v in a..p.1, f (v,p.2)

/-- The charges evolved along scri by the constraint system.
The expressions are triangular: the last input charge (which has
the weakest bounds at the old corner) appears only by addition
to the last output charge. -/
def pay (e : ℝ) (L : Tilt) (S : Beam) (a : ℝ) (b : Q → Bill) : Sky → Bill :=
  let m := haul a (fun u => (b u).mass) (flux L S)
  let two := fun p => weyl2 e L S p (m p)
  let three := haul a (fun u => (b u).third)
    (source e L S 2 (weyl1 e L S) two)
  let four := haul a (fun u => (b u).fourth)
    (source e L S 3 two three)
  fun p => (m p, three p, four p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
