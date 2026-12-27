module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
open FP Set Metric Filter Polynomial

/-- A fixed closed disk, possibly degenerate. -/
structure Disk where
  center : ℂ
  radius : ℝ
  nonneg : 0 ≤ radius
  alg_center : IsAlgebraic ℚ center
  alg_radius : IsAlgebraic ℚ radius

def Disk.region (D : Disk) : Set ℂ :=
  closedBall D.center D.radius

def inside (T : Target) (D : Disk) : Set ℂ :=
  D.region ∩ T.poles

/-- True holomorphic remainder (including near pole sites). -/
def Remainder (T : Target) (D : Disk) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f D.region ∧ ∀ z ∈ D.region, ∀ᶠ w in nhds z, w ∉ T.poles →
    T.Q w = f w + ∑ᶠ a ∈ inside T D, T.m a / (w - a)

def listPoly (p : List Gauss) : ℂ[X] :=
  ∑ i ∈ Finset.range p.length, C (embed (p[i]?.getD 0)) * X ^ i

/-- Estimated rank and log-volume, and algebraic outputs encoded
by polynomials (coefficients in ascending order) and a frame.
The pole locations are specified via a polynomial's roots (leading
one omitted); the residues are read off by evaluating another polynomial there
and dividing by the derivative. -/
structure Forecast where
  rank : ℤ
  volume : ℚ
  center : Gauss
  radius : ℚ
  poles : List Gauss
  residues : List Gauss
  remainder : List Gauss

def Forecast.codec :
    Forecast ≃ (ℤ × ℚ × Gauss × ℚ × List Gauss × List Gauss × List Gauss) where
  toFun x := (x.rank, x.volume, x.center, x.radius, x.poles, x.residues, x.remainder)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Code Forecast := .copy Forecast.codec

def Forecast.poly (x : Forecast) : ℂ[X] :=
  listPoly x.poles + X ^ x.poles.length

def Forecast.res (x : Forecast) (w : ℂ) : ℂ :=
  (listPoly x.residues).eval w / (derivative x.poly).eval w

def Forecast.frame (x : Forecast) (w : ℂ) : ℂ :=
  embed x.center + x.radius * w

/-- Simultaneous error bounds. In particular: a complete list of poles,
read off as `frame` of the complex roots of `poly`. Indeed our criterion
matches the true pole set injectively to these roots; by construction
the polynomial is monic of degree the third-field count below, so these
are all the roots and simple. Residues at true poles are compared to
the estimates at their corresponding roots (take real parts for reporting).

Remainder estimate: the last polynomial evaluated in the same affine
coordinates (pole-free). -/
structure Within (T : Target) (D : Disk) (ε : ℝ) (x : Forecast) : Prop where
  rank : x.rank = T.A.rank
  volume : |(x.volume : ℝ) - Real.log T.X.B| ≤ ε
  count : x.poles.length = (inside T D).ncard
  frame : 0 < x.radius
  match_poles : ∃ W : inside T D → ℂ, Function.Injective W ∧
    ∀ a : inside T D, x.poly.eval (W a) = 0 ∧
      ‖x.frame (W a) - a‖ ≤ ε ∧
      ‖x.res (W a) - T.m a‖ ≤ ε
  remainder : ∃ f, Remainder T D f ∧ ∀ w, x.frame w ∈ D.region →
    ‖(listPoly x.remainder).eval w - f (x.frame w)‖ ≤ ε

def Target.count (T : Target) (R : ℝ) : ℝ :=
  (closedBall 0 R ∩ T.poles).ncard

def Tight (T : Target) : Prop :=
  T.count =O[atTop] fun R => R * Real.log R

/-- Adaptive rates. One sequence of forecasts achieving all these.
Exponent σ=3 always available by `Spectrum.count`. -/
structure Accurate (T : Target) (D : Disk) (f : ℕ → Forecast) : Prop where
  general (σ : ℝ) : 1 < σ → (T.count =O[atTop] fun R => R ^ σ) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      Within T D (Real.exp (-c * Real.log b ^ (1 + 1/(σ-1)))) (f b)
  special : Tight T → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b : ℕ in atTop,
    Within T D (Real.exp (- ((b : ℝ) ^ δ))) (f b)

def row (P : ℤ[X]) : List ℤ :=
  (List.range (P.natDegree + 1)).map P.coeff

/-- b in unary, local polynomial data through b (including index
zero, dummy polynomial one for nonprimes). -/
def Target.entry (T : Target) (b : ℕ) : ℕ × List (List ℤ) :=
  (b, (List.range (b+1)).map fun i => row (T.P i))

/-- Estimation theorem. See also `Founded` (coverage: every AV,
intrinsic data). -/
structure Probing : Prop where
  recover (D : Disk) :
    ∃ g : ℕ × List (List ℤ) → Forecast, F g ∧ ∀ T, Accurate T D (g ∘ T.entry)
  elliptic (T : Target) : T.g = 1 → Tight T

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
