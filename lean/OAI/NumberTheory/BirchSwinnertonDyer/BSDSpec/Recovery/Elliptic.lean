module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

open Sonar
open scoped Real

namespace Ell

/-- Dimension-one abelian variety over ℚ with level N. -/
def Curve (T : Target) (N : ℕ) : Prop :=
  T.g = 1 ∧ HasLevel T.A N

def radius (Y B : ℝ) : ℝ :=
  Real.log (Real.log (Real.log (20 + |Y|))) / π + B

/-- Fits the centered ordinates with their multiplicities. -/
def Compatible (T : Target) (Y B k β : ℝ) (obs : List (ℝ × ℝ)) : Prop :=
  Fits (fun τ : ℝ => T.m (Complex.I * τ)) (window Y (radius Y B)) k β obs

/-- Sufficient size for recovery to be forced. -/
def Promise (B k β : ℝ) (N : ℕ) : Prop :=
  10 ^ 110 * (1 + k + β) * (Real.log (2 * N)) ^ 2 ≤ B

/-- (Height, width parameter, k+β), each to absolute error ≤ 1;
list of locations and weights. -/
abbrev Input := ℚ × ℚ × ℚ × List (ℚ × ℚ)

/-- Integer (positive means success and gives a conductor bound),
trace vector (lookup at prime indices below its length). -/
abbrev Packet := ℤ × List ℤ

/-- Output guarantee without further promises on N, on any success.
Includes a criterion for identifying candidates testing only at good
primes of the candidate. -/
structure Identifies (T : Target) (N : ℕ) (q : Packet) : Prop where
  level : (N : ℤ) ≤ q.1
  traces (p : ℕ) (hp : p.Prime) (h : p < q.2.length) :
    q.2[p] = T.t p 1
  verify (U : Target) (M : ℕ) : Curve U M → (M : ℤ) ≤ q.1 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ h : p < q.2.length, q.2[p] = U.t p 1) →
      T.A.Isogenous U.A ∧ N = M

def asReal (obs : List (ℚ × ℚ)) : List (ℝ × ℝ) :=
  obs.map (fun v => (v.1, v.2))

/-- Uniform bit-function criterion. -/
def Solver (F : Input → Packet) : Prop :=
  ∀ (Y B k β : ℝ), 1 ≤ B → 0 ≤ k → 0 ≤ β →
    ∀ (y b s : ℚ), |Y - y| ≤ 1 → |B - b| ≤ 1 → |k + β - s| ≤ 1 →
      ∀ (obs : List (ℚ × ℚ)) (T : Target) (N : ℕ), Curve T N →
        Compatible T Y B k β (asReal obs) →
        let q := F (y, b, s, obs)
        (0 < q.1 → Identifies T N q) ∧ (Promise B k β N → 0 < q.1)

end Ell

open Ell in
/-- Elliptic spectral recovery (also see `Founded`). -/
structure EllipticRecovery : Prop where
  level (T : Target) : T.g = 1 →
    ∃ N : ℕ, Curve T N ∧ T.Bound N ∧ ∀ x : ℝ, HasLevel T.A x → x = N
  unique (Y B k β : ℝ) (obs : List (ℝ × ℝ)) (T U : Target) (N M : ℕ) :
    1 ≤ B → 0 ≤ k → 0 ≤ β →
    Curve T N → Curve U M → Promise B k β N →
    Compatible T Y B k β obs → Compatible U Y B k β obs →
    T.A.Isogenous U.A ∧ N = M
  bit : ∃ F, FP.F F ∧ Solver F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
