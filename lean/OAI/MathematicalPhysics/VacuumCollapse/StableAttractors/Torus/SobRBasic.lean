module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Inward smoothing and universal extension: definitions

For a vector `v` and radius `r`, our low pass samples in
`x + (0,1] • closedBall v r` (a "stub" or truncated cone).
At frequency `2^n` we average against a smooth bump there at scale `2⁻ⁿ`,
extrapolating to zero shift by taking a finite combination with
the bumps at scales `2⁻ⁿ⁺¹` to `1`.
This cancels the first n positive-degree Taylor terms exactly. The coefficients
concentrate rapidly at the smallest scales. The construction
is a finite-scale variant of V A3.1.

On the torus a finite collection of these stubs and a subordinate
smooth partition of unity are used to construct a universal
extension/projection operator by the reproduction formula of V A3.1.
All domains are subsets of `X d`, using their periodic interior `cell s`
when restricting distributions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

/-- Sampling cone data (direction and aperture need not be normalized). -/
structure Stub (d : ℕ) where
  v : X d
  r : ℝ
  pos : 0 < r
  small : ‖v‖ + r ≤ 1

variable {d : ℕ}

namespace Stub

variable (a : Stub d)

def size : ℝ := ‖a.v‖ + a.r

def shifts : Set (X d) :=
  { z | ∃ t ∈ Ioc (0 : ℝ) 1, ∃ w, dist w a.v ≤ a.r ∧ z = t • w }

instance : Neg (Stub d) where
  neg b := { b with v := -b.v, small := by simpa using b.small }

/-- A fixed smooth unit-mass bump. -/
def bump (d : ℕ) : X d → ℝ :=
  Classical.epsilon fun f =>
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (1/2) ∧
    (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

/-- Unscaled averaging kernel; used for `f ↦ ∫ y, kernel y • f (x+y)`. -/
def kernel (y : X d) : ℝ :=
  (a.r ^ d)⁻¹ * bump d (a.r⁻¹ • (y - a.v))

def baseSym (ξ : X d) : ℂ :=
  ∫ y, (a.kernel y : ℂ) * wave ξ y

/-- Apply the n moment-cancelling factors `(2^j - Dilation₂) / (2^j - 1)`. -/
def cancel (f : X d → ℂ) : ℕ → X d → ℂ
  | 0 => f
  | j+1 => fun ξ =>
      (2^(j+1) * cancel f j ξ - cancel f j ((2 : ℝ) • ξ)) / (2^(j+1) - 1)

/-- Low-pass symbol, with exact mass one. -/
def sym (n : ℕ) (ξ : X d) : ℂ :=
  cancel a.baseSym n ((2^n : ℝ)⁻¹ • ξ)

/-- Low-pass operator. -/
def low (n : ℕ) (u : D d) : D d :=
  fun k => a.sym n (lat k) * u k

/-- Primitive symbol. `∑ i, 𝕚 ξᵢ primSymᵢ = 1 - sym 0`. -/
def primSym (i : Fin d) (ξ : X d) : ℂ :=
  -∫ t in Ioc (0 : ℝ) 1, ∫ y, (a.kernel y * y i : ℝ) * wave (t • ξ) y

/-- Primitive operator sampling in the same cone. -/
def prim (i : Fin d) (u : D d) : D d :=
  fun k => a.primSym i (lat k) * u k

/-! Reproducing formula. Factor differences of F(x)=3x²−2x³ as
`F(x)-F(y)=[3(x+y)-2(x²+xy+y²)](x-y)`. Each factor localizes
rapidly to a frequency annulus (or ball at n=0). -/

def prev : ℕ → X d → ℂ
  | 0 => 0
  | n+1 => a.sym n

def anaSym (n : ℕ) (ξ : X d) : ℂ :=
  a.sym n ξ - a.prev n ξ

def synthSym (n : ℕ) (ξ : X d) : ℂ :=
  let x := a.sym n ξ
  let y := a.prev n ξ
  3*(x+y)-2*(x^2+x*y+y^2)

/-- Analysis (difference of low passes). -/
def ana (n : ℕ) (u : D d) : D d :=
  fun k => a.anaSym n (lat k) * u k

/-- Synthesis. -/
def synth (n : ℕ) (u : D d) : D d :=
  fun k => a.synthSym n (lat k) * u k

/-- Reproducing term with domain indicator inserted. -/
def layer (s : Set (X d)) (n : ℕ) (u : D d) : D d :=
  a.synth n (fc ((cell s).indicator (syn (a.ana n u))))

def layers (s : Set (X d)) (u : D d) : D d :=
  fun k => ∑' n, a.layer s n u k

end Stub

/-- Smooth partition of unity with an assigned cone for each patch. -/
structure ConeCover (d : ℕ) where
  N : ℕ
  stub : Fin N → Stub d
  weight : Fin N → X d → ℝ
  per : ∀ i, Per (weight i)
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  partition : ∀ x, ∑ i, weight i x = 1

namespace ConeCover

variable (c : ConeCover d)

instance : Neg (ConeCover d) where
  neg C := { C with stub := fun i => -C.stub i }

/-- Cone condition, buffered around the support. -/
def Valid (s : Set (X d)) : Prop :=
  ∀ i z, z ∈ tsupport (c.weight i) →
  ∀ x y, dist x z ≤ 8 * (c.stub i).size → dist y z ≤ 8 * (c.stub i).size →
  x ∈ closure (cell s) → y - x ∈ (c.stub i).shifts → y ∈ cell s

/-- Multiply by the patch weight. -/
def localize (i : Fin c.N) (u : D d) : D d :=
  mulD (fc (fun x => c.weight i x)) u

/-- Universal extension of restriction. If `c.Valid s`, a bounded
projection on every H level. -/
def extend (s : Set (X d)) (u : D d) : D d :=
  ∑ i, c.localize i ((c.stub i).layers s u)

/-- Quantitative cost; controls number of patches, aperture, and weight derivatives
(with linear cost in exponent per derivative). -/
def cost (k : ℕ) : ℝ :=
  sInf {C : ℝ | 1 ≤ C ∧ (c.N : ℝ) ≤ C ∧ (∀ i, (c.stub i).r⁻¹ ≤ C) ∧
    ∀ i (w : List (Fin d)), w.length ≤ k →
      ∀ x, ‖pds w (c.weight i) x‖ ≤ C ^ (w.length + 1)}

end ConeCover

/-- Domain-dual for support or complementary extension. -/
def outside (s : Set (X d)) : Set (X d) := (cell s)ᶜ

/-- Distribution supported in the closure of the periodic interior. -/
def SuppIn (u : D d) (s : Set (X d)) : Prop := EqIn u 0 (outside s)

/-- Projection onto supported distributions. -/
def ConeCover.trim (c : ConeCover d) (s : Set (X d)) (u : D d) : D d :=
  u - (-c).extend (outside s) u

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
