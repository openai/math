module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane.Plane
public import Mathlib.Basic.Real.Basic

/-!
# Schur interface

Analyze a system of operators by low/high elimination.
For compact transmission, the high equations are the high-order
jet part of a larger system. A key feature is simultaneous use
of:
* an estimate calculus on the whole space;
* exact operator identities on the diagonals of jet profiles,
  by polynomials over a knob ring, in a Weyl algebra.

The implementation doesn't need an actual constructed Weyl algebra;
we use *operators* with the commutation relations and polynomial
closure.

This file gives the low-high vocabulary for the pocket minor theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-- An additive group with price subgroups. Larger numbers mean
smaller elements. In applications in this interface, use a domain
of validity itself as group type (e.g. regular on a particular
width); specify value estimates by price subgroups. -/
structure Fees (S : Type) [AddCommGroup S] where
  pays : ℝ → AddSubgroup S
  mono : Antitone pays

/-- A problem context for the minor theorem. -/
structure Model (Row Col d R : Type) [CommRing R] where
  /-- Nominal price of the perturbation parameter. -/
  t : ℝ
  /-- Minor charge for operations such as spatial differentiation.
  In applications, adjustable: small compared with `t`. -/
  q : ℝ
  t_nonneg : 0 ≤ t
  q_nonneg : 0 ≤ q
  Signal : Type
  Cmd : Type
  High : Type
  [groupS : AddCommGroup Signal]
  [groupC : AddCommGroup Cmd]
  [groupH : AddCommGroup High]
  feeS : Fees Signal
  feeC : Fees Cmd
  feeH : Fees High
  /-- Main operator, low rows. -/
  low : Row → Cmd →+ Signal
  /-- High rows. -/
  high : Cmd →+ High
  /-- Seeds for low rows. -/
  seed : Col → Signal → Cmd
  /-- Approximate right inverse on high rows. -/
  mend : High → Cmd
  /-- Weyl generators. Central coefficients, spatial coords, derivatives. -/
  coef : R →+* AddMonoid.End Signal
  x : d → AddMonoid.End Signal
  diff : d → AddMonoid.End Signal

attribute [instance] Model.groupS Model.groupC Model.groupH

variable {Row Col d R : Type} [CommRing R]

namespace Model
variable (m : Model Row Col d R)

structure Relations [DecidableEq d] : Prop where
  cx (r : R) (j : d) : Commute (m.coef r) (m.x j)
  cd (r : R) (j : d) : Commute (m.coef r) (m.diff j)
  xx (i j : d) : Commute (m.x i) (m.x j)
  dd (i j : d) : Commute (m.diff i) (m.diff j)
  dx (i j : d) : m.diff i * m.x j = m.x j * m.diff i + if i = j then 1 else 0

/-- Charge conditions. Charge `c * q` for the operations, and
allow even larger constants for arbitrary coefficients (separately).
The high inverse error gains perturbation price. -/
structure Bounds (τ : R) (c : ℝ) : Prop where
  tau (p : ℝ) (f : m.Signal) : f ∈ m.feeS.pays p →
    m.coef τ f ∈ m.feeS.pays (p + m.t - c * m.q)
  x (p : ℝ) (f : m.Signal) (j : d) : f ∈ m.feeS.pays p →
    m.x j f ∈ m.feeS.pays (p - c * m.q)
  diff (p : ℝ) (f : m.Signal) (j : d) : f ∈ m.feeS.pays p →
    m.diff j f ∈ m.feeS.pays (p - c * m.q)
  seed (p : ℝ) (f : m.Signal) (j : Col) : f ∈ m.feeS.pays p →
    m.seed j f ∈ m.feeC.pays (p - c * m.q)
  low (p : ℝ) (f : m.Cmd) (j : Row) : f ∈ m.feeC.pays p →
    m.low j f ∈ m.feeS.pays (p - c * m.q)
  high (p : ℝ) (f : m.Cmd) : f ∈ m.feeC.pays p →
    m.high f ∈ m.feeH.pays (p - c * m.q)
  mend (p : ℝ) (g : m.High) : g ∈ m.feeH.pays p →
    m.mend g ∈ m.feeC.pays (p - c * m.q)
  error (p : ℝ) (g : m.High) : g ∈ m.feeH.pays p →
    m.high (m.mend g) - g ∈ m.feeH.pays (p + m.t - c * m.q)

/-- Give price of inversion of a coefficient (the pocket minor). -/
def Opens (δ : R) (price : ℝ) : Prop :=
  ∀ p f, f ∈ m.feeS.pays p →
    ∃ v ∈ m.feeS.pays (p-price), m.coef δ v = f

/-- Result of parametrix construction. -/
def Solves (loss net : ℝ) : Prop :=
  ∀ p (f : Row → m.Signal) (g : m.High),
    (∀ r, f r ∈ m.feeS.pays p) → g ∈ m.feeH.pays p →
      ∃ u ∈ m.feeC.pays (p-loss),
        (∀ r, m.low r u - f r ∈ m.feeS.pays (p+net)) ∧
        m.high u - g ∈ m.feeH.pays (p+net)

end Model

variable {I : Type*} (M : I → Model Row Col d R)

/-- Profiles depending on an input by the same Weyl operator in all models.

The input ranges over arbitrary signals in each model. -/
inductive Coherent : (∀ i, (M i).Signal → (M i).Signal) → Prop where
  | coef (r : R) : Coherent (fun i => (M i).coef r)
  | x (j : d) : Coherent (fun i => (M i).x j)
  | diff (j : d) : Coherent (fun i => (M i).diff j)
  | add {f g} : Coherent f → Coherent g → Coherent (fun i v => f i v + g i v)
  | comp {f g} : Coherent f → Coherent g → Coherent (fun i v => f i (g i v))

variable {R₀ : Type} [CommRing R₀]
open MvPolynomial

/-- Diagonal-jet coherence conditions. Think of `Hi` as saying that
(diagonal jets of) the profile are coherent.

 * A low seed produces coherent high data; low output is the plane
   operator plus order-τ coherent correction.
 * Mending coherent high data again produces coherent high residual;
   low output is order-τ coherent.

In the plane identity, we let the callee reason with an unspecified
ring hom interpreting the plane symbol (of course unique on generators).
-/
structure Schur [DecidableEq d] (A : Matrix Row Col (MvPolynomial (Option d) R₀))
    (base : R₀ →+* R) (τ ζ : R)
    (Hi : (∀ i, (M i).Signal → (M i).High) → Prop) : Prop where
  bounds : ∃ c, ∀ i, (M i).Bounds τ c
  relations (i : I) : (M i).Relations
  cheap (r : R) : ∃ c : ℝ, ∀ i p f, f ∈ (M i).feeS.pays p →
    (M i).coef r f ∈ (M i).feeS.pays (p - c * (M i).q)
  seed_high (j : Col) : Hi fun i v => (M i).high ((M i).seed j v)
  mend_high {g} : Hi g → Hi fun i v => g i v - (M i).high ((M i).mend (g i v))
  mend_low {g} : Hi g → ∀ r, ∃ w, Coherent M w ∧ ∀ i v,
    (M i).low r ((M i).mend (g i v)) = (M i).coef τ (w i v)
  seed_low (j : Col) (r : Row) : ∃ w, Coherent M w ∧
    ∀ i (ρ : MvPolynomial (Option d) R₀ →+* AddMonoid.End (M i).Signal),
      (∀ a, ρ (C a) = (M i).coef (base a)) →
      (∀ j, ρ (X (some j)) = (M i).diff j) →
      ρ (X none) = (M i).coef ζ →
      ∀ v, (M i).low r ((M i).seed j v) = ρ (A r j) v + (M i).coef τ (w i v)

/-- Conclusion predicate. If you can open δ in any instance, you get
a parametrix gaining precision less the inversion cost. There is a
uniform extra charge. -/
def Key (δ : R) (H : ℕ) (c : ℝ) : Prop :=
  ∀ i (p : ℝ), 0 ≤ p → (M i).Opens δ p →
    (M i).Solves (p + c * (M i).q)
      (H * (M i).t - (p + c * (M i).q))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor
