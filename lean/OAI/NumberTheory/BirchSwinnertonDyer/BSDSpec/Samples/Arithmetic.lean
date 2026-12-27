module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Fees
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Regula

/-!
# Volume formula at positive samples

Arithmetic part, including the regulator-image theorem.
See also `Comparison` for the statement with potentials.

For positive shifts n:
* Elliptic input.
* Tate and circle input, n+1 even and odd respectively.
* d=2 (elliptic) or d=1 columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

open Abelian Ports Laurent
open scoped Matrix

set_option autoImplicit false

/-- Dimension one. -/
def Curve (A : Points ℚ) := A.IsAV ∧ Nonempty (A.LieBasis 1)

/-- The Tate exponent of the determinant (up to quadratic twist). -/
def weight (d n : ℕ) : ℕ := d*n + 1

/-- S includes the bad primes (primes with local degree drop). -/
def Supports (d : ℕ) (D : EulerProduct ℚ) (S : Finset Nat.Primes) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → ∀ v, q v = p.val → (D v).natDegree = d

variable (a : Atlas) {V : Profile}

/-- Archimedean volume of a family of marks. -/
def period (w : ℕ) (ms : V.ι → Mark V) : ℝ :=
  (2 * Real.pi)^w * ‖(Matrix.of fun i j => (ms j).arch i).det‖

def Integral (s : Mark V) : Prop := ∀ p g i, ‖s.z p g i‖ ≤ 1

/-- Elliptic: any admitted mark R with non-real archimedean component
generates the admitted marks modulo loops. Also generates:

* the line of semilinearly real vectors modulo the real ones,
* ordinary continuous H¹ with the local conditions.
-/
structure CommonLine (R : Mark V) : Prop where
  span (s : Mark V) : Admitted a s ↔ ∃ c : ℚ, ∃ w, V.Plus w ∧ s = c • R + loop V w
  arch (x : V.ι → ℂ) (hx : V.conjOver ℂ *ᵥ x = star x) :
    ∃! c : ℝ, star (x - (c : ℂ) • R.arch) = x - (c : ℂ) • R.arch
  padic (p : Nat.Primes) (x) (hx : Cocycle V p id x) (hl : Locally a V p x) :
    ∃! c : ℚ_[p], ∃ w, x - c • R.z p = V.cob p w

/-- At one of the positive samples.

The final field computes the imprimitive L-value, i.e. with the
factors in S deleted. We use the convention
`gap D S n =` product over S of inverse local factors at n+1.
The exponents m are characterized by `Tally`, with *any*
choice of the normalized local exponentials. -/
structure Volume (V : Profile) (d n : ℕ) (D : EulerProduct ℚ) : Prop where
  cocycles (s : Mark V) : Backed a s → ∀ p, Cocycle V p id (s.z p)
  clear (s : Mark V) : Backed a s → ∃ k : ℕ, 0 < k ∧ Integral ((k : ℚ) • s)
  smul (s : Mark V) : Backed a s → ∀ c : ℚ, Backed a (c • s)
  automatic : (d = 1 ∨ 2 ≤ n) → ∀ p q x,
    Cocycle V p (a.loc q) x → LocalCondition a V p q x
  split (w) : V.Plus w → Admitted a (loop V w)
  frame : ∃ (y : V.ι → ℤ) (ms : V.ι → Mark V),
    (∀ x : V.ι → ℤ, V.conj *ᵥ x = x ↔ ∃ k : ℤ, x = k • y) ∧
    (∃ i, ms i = loop V (fun j => y j)) ∧
    (∀ i, Integral (ms i)) ∧ (∀ i, Admitted a (ms i)) ∧
    period (weight d n) ms ≠ 0
  only : d = 1 → ∀ s : Mark V, Admitted a s → ∃ w, V.Plus w ∧ s = loop V w
  nonsplit : d = 2 → ∃ R : Mark V, Admitted a R ∧ star R.arch ≠ R.arch
  line : d = 2 → ∀ R : Mark V, Admitted a R → star R.arch ≠ R.arch → CommonLine a R
  exponentials (p : Nat.Primes) : ∃ u, Exp a V (weight d n) p u
  computes (ms : V.ι → Mark V) (hb : ∀ i, Admitted a (ms i))
      (hd : period (weight d n) ms ≠ 0) (S : Finset Nat.Primes) (hS : Supports d D S) :
    ∃ m : Nat.Primes → ℤ,
      (∀ p : Nat.Primes, ∃ δ : ℚ, 0 < δ ∧ (δ : ℂ) = drop D p n ∧
        (p ∉ S → CrisDet a V p δ) ∧
        ∀ u, Exp a V (weight d n) p u →
          ∀ i, Tally a V p S δ (fun j => (ms j).z p) u i ↔ i = m p) ∧
      (Function.support m).Finite ∧
      D.L (n+1) * gap D S n = period (weight d n) ms * ∏ᶠ p, (p.val : ℂ) ^ m p

/-- The samples for one geometric input. -/
structure Formula (d : ℕ) (parity : ℕ → Prop) (D : EulerProduct ℚ)
    (V : Profile) (W : ℕ → Profile) : Prop where
  converges : D.Converges
  supports : ∃ S, Supports d D S
  aligned : V.Aligned a
  shifted (n) : (W n).Aligned a ∧ V.Shift (W n) n
  card (n) : Fintype.card (W n).ι = d
  volume (n) : 1 ≤ n → parity (n+1) → Volume a (W n) d n D

/-! Conditions specific to the geometric input,
including pinning the lattice coordinates. -/

def EllipticData (A : Points ℚ) (V : Profile) (W : ℕ → Profile) : Prop :=
  PinsBetti V a.j A ∧ RegImage.Regula a A V W

open Classical in
def PinsCircle (V : Profile) : Prop :=
  ∃ i, a.j i = Complex.I ∧ ∃ axis, (∀ x, x = axis) ∧
    ∀ p g, V.act p g axis axis = if g i = i then cyclotwist p g else -cyclotwist p g

/-- Standalone arithmetic comparison. -/
def ArithmeticSamples : Prop :=
  ∃ a : Atlas,
    (∀ A, Curve A → EulerOk A ∧
      ∀ D, IsEuler A D → ∃ V W, Formula a 2 (fun _ => True) D V W ∧ EllipticData a A V W) ∧
    (∃ V W, Formula a 1 Even tateEuler V W ∧ PinsBetti V a.j gm) ∧
    (∃ V W, Formula a 1 Odd circleEuler V W ∧ PinsCircle a V)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples
