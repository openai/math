module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.ZMod.Basic

/-!
# Polarization: triangular retraction interface (§5)

We use the module retraction formulation of §5.2 of the ABC manuscript and
a variant of the simultaneous linear forms lemma of §5.5. We simplify §§5.3–5.4
by working directly in presentations of the distribution algebras through
the degrees considered, as positively graded polynomial rings over the prime
field. The action is then by polynomial substitution, a triangular perturbation
of the linear action.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

/--
Data of a module retraction through degree D, respecting variable caps.

`I` indexes the channel-space generators, `J` the source-space generators.
Each `X j` acts by multiplication by the polynomial `E j`, which will always
be homogeneous of weight `wJ j`. To keep low-weight pieces easy to access in
Lean, we work in full polynomial rings, not truncated rings.
-/
structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0

/-- Source generators acting by linear forms. -/
def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i

/-- Input to the triangular retraction theorem. -/
abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)

/-- Generator weights for the Witt distribution presentation. -/
def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val

/-- Cap each generator at weighted degree qP. -/
def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)

/-- Output of the triangular retraction theorem. -/
abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)

/--
A retraction for the linear forms through degree d gives one for the
triangular system through any degree below (d+1)P.

`A` will be the encoding matrix mod p, `b` a left inverse. Homogeneity and
the linear coefficient condition ensure `E (j,h)` = the linear form at
level h plus a polynomial in the generators at levels strictly below h.
-/
def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)

end OAI.NumberTheory.ABC.Polar
