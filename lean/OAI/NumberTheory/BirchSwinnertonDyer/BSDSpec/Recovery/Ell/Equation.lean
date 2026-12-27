module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic

/-!
# Producing the equation on success

For elliptic spectral recovery. Conclusion after `EllipticRecovery`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell

namespace Equation

abbrev Coefficients := ℤ × ℤ × ℤ × ℤ × ℤ

def model (w : Coefficients) : WeierstrassCurve ℤ :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩

def curve (w : Coefficients) := (model w).baseChange ℚ

def Valid (w : Coefficients) : Prop :=
  (curve w).IsElliptic ∧ Elliptic.Minimal (curve w)

def Models (w : Coefficients) (U : Target) : Prop :=
  Valid w ∧ Nonempty (U.A.CubicChart (curve w))

/-- Candidate test. Outputs a level (0 means `Valid` fails) and a
success bit. -/
structure Test (f : Packet × Coefficients → ℕ × Prop) : Prop where
  /-- Total computation by unbounded search.
  Graph recognizable with extra budget parameter (`ℕ`, unary). -/
  search : ∃ v : ((Packet × Coefficients) × (ℕ × Prop)) × ℕ → Prop,
    FP.F v ∧ ∀ x y, f x = y ↔ ∃ t, v ((x, y), t)
  valid (q : Packet) (w : Coefficients) : 0 < (f (q, w)).1 ↔ Valid w
  level (q : Packet) (w : Coefficients) : Valid w →
    ∃ U, Models w U ∧ Curve U (f (q, w)).1
  /-- Test bit: a valid candidate within the packet's bound, agreeing
  at the comparison primes not dividing the candidate's level. -/
  criterion (q : Packet) (w : Coefficients) :
    (f (q, w)).2 ↔
      Valid w ∧ ((f (q, w)).1 : ℤ) ≤ q.1 ∧
      ∀ U, Models w U → ∀ p : ℕ, p.Prime → ¬ p ∣ (f (q, w)).1 →
        ∀ h : p < q.2.length, q.2[p] = U.t p 1
  /-- On identification, enumerating candidates will terminate with
  success and the answer is both a level and an equation. -/
  answer (q : Packet) (T : Target) (N : ℕ) : Curve T N → Identifies T N q →
    (∃ w, (f (q, w)).2) ∧
    ∀ w, (f (q, w)).2 → (f (q, w)).1 = N ∧
      ∃ U, Models w U ∧ Curve U N ∧ T.A.Isogenous U.A

end Equation

/-- Continuation through recovery of an equation. -/
structure Equations : Prop where
  test : ∃ f, Equation.Test f
  /-- In particular a bad-prime support bound also gives a suitable
  width bound by the `Promise` criterion. -/
  bound (T : Target) (N m : ℕ) : Curve T N → T.Bound m → N ≤ 2^8 * 3^5 * m^2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell
