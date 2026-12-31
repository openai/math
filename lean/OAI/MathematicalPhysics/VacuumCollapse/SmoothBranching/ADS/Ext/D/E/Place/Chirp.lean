module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The chirp

Polynomial eikonal jets and interpolation of simultaneous phase payments,
as in F §D3 and §F1. See `Chirp` at the end.

Use Penrose patch coordinates U,Z,X,s. Positive order phase jet
coefficients are polynomials in X,s. The input cometric jet starts
with the flat model `−2 dU ds + dZ² + dX²`.

The eikonal equations are triangular in order, then in power of s;
free data at s=0 can be projected to an affine space to enforce
the payments. The hypothesis enabling this is a right inverse
for a velocity moment matrix.
We supply a universal polynomial recipe, with complete characterization
of its image. The degree bound and the polynomial form are useful
independently of the eikonal estimate (e.g., for determinant tests
with polynomial or rational dependence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Glass ZoomCalc
open scoped Matrix

namespace Song

open MvPolynomial

abbrev Multi := Fin 2 →₀ ℕ

abbrev Form (R : Type) [CommRing R] := ℕ → Matrix (Fin 4) (Fin 4) (XS R)

/-- Sequence of phase coefficients. Used at positive orders only. -/
abbrev Line (R : Type) [CommRing R] := ℕ → XS R

/-- Maximum phase degree in X,s at order k. -/
def cap (k : ℕ) : ℕ := 100*k + 1

/-- Recipe coefficient degree bound in all inputs. -/
def cost (k : ℕ) : ℕ := 1000 * (k+1)^2

variable {I A R : Type} [CommRing R]

/-! ## Eikonal equations, one velocity -/

def grad (p : XS R) : Fin 4 → XS R :=
  ![0, 0, pderiv 0 p, pderiv 1 p]

def cube (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let s := Finset.range (k+1)
  s ×ˢ s ×ˢ s

def triples (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (cube k).filter fun r => r.1 + r.2.1 + r.2.2 = k

section
variable [Algebra ℝ R]

/-- Plane covector for velocity (x,z), coordinates U,Z,X,s. -/
def mom (x z : R) : Fin 4 → R :=
  ![1, -z, -x, algebraMap ℝ R (1/2) * (x^2 + z^2)]

/-- Covector jet. -/
def pitch (x z : R) (P : Line R) (k : ℕ) : Fin 4 → XS R :=
  if k = 0 then C ∘ mom x z else grad (P k)

/-- Coefficient at order k of the Lorentz square. -/
def eik (g : Form R) (x z : R) (P : Line R) (k : ℕ) : XS R :=
  ∑ r ∈ triples k,
    pitch x z P r.2.1 ⬝ᵥ (g r.1 *ᵥ pitch x z P r.2.2)

end

/-- Summed phase correction polynomial. -/
def total (m : ℕ) (τ : R) (P : Line R) : XS R :=
  ∑ k ∈ Finset.Icc 1 m, τ^k • P k

def cov [Algebra ℝ R] (m : ℕ) (τ x z : R) (P : Line R) (y : Fin 2 → R) : Fin 4 → R :=
  mom x z + fun j => eval y (grad (total m τ P) j)

/-! ## Interpolation problem -/

/-- Chirp problem through a later-specified order. -/
structure Setup (I A R : Type) [CommRing R] where
  x : I → R
  z : I → R
  g : Form R
  B : Matrix A I R
  q : ℕ → A → XS R
  rig : (n : ℕ) → Matrix I (A × Fin (n+1)) R
  free : ℕ → ℕ → I → R

namespace Setup

variable (s : Setup I A R)

/-- Moment matrix for the homogeneous terms of degree n.
The last index corresponds to power of s, with the polynomial
coefficient divided by the appropriate binomial coefficient.
-/
def mat (n : ℕ) : Matrix (A × Fin (n+1)) I R :=
  Matrix.of fun r i => s.B r.1 i * (-s.x i) ^ (r.2 : ℕ)

structure Good [Fintype I] [Fintype A] (m : ℕ) : Prop where
  flat : s.g 0 = plane
  deg_g {k} (hk : k ≤ m) (u v) : (s.g k u v).totalDegree ≤ 100*k
  deg_q {k} (hk : 1 ≤ k) (hle : k ≤ m) (a) : (s.q k a).totalDegree ≤ cap k
  right {n} (hn : n ≤ cap m) (v) : s.mat n *ᵥ (s.rig n *ᵥ v) = v

/-- Definition by equations. We want to simultaneously
* find a phase jet solving the eikonal equation at each velocity;
* impose linear relations on the phase jets at every positive order;
* use the free scalar inputs to specify which solution, in each degree.

Nothing is asserted about the supplied P at orders unused (order 0,
orders > m).
-/
structure Solved [Algebra ℝ R] [Fintype I] [Fintype A] (m : ℕ) (P : I → Line R) : Prop where
  degree (i) {k} (hk : 1 ≤ k) (hle : k ≤ m) : (P i k).totalDegree ≤ cap k
  null (i) {k} (hk : k ≤ m) : eik s.g (s.x i) (s.z i) (P i) k = 0
  payment {k} (hk : 1 ≤ k) (hle : k ≤ m) (a) : ∑ i, s.B a i • P i k = s.q k a
  data {k} (hk : 1 ≤ k) (hle : k ≤ m) {n} (hn : n ≤ cap k) :
    ∃ v, ∀ i,
      (P i k).coeff (Finsupp.single 0 n) = s.free k n i + (s.rig n *ᵥ v) i

end Setup

/-! ## Inputs and score -/

inductive Knob (I A : Type)
  | x (i : I)
  | z (i : I)
  | g (k : ℕ) (u v : Fin 4) (t : Multi)
  | B (a : A) (i : I)
  | q (k : ℕ) (a : A) (t : Multi)
  | rig (n : ℕ) (i : I) (r : A × Fin (n+1))
  | free (k n : ℕ) (i : I)

def Setup.reads (s : Setup I A R) (m : ℕ) : Knob I A → R
  | .x i => s.x i
  | .z i => s.z i
  | .g k u v t => if k ≤ m then (s.g k u v).coeff t else 0
  | .B a i => s.B a i
  | .q k a t => if 1 ≤ k ∧ k ≤ m then (s.q k a).coeff t else 0
  | .rig n i r => if n ≤ cap m then s.rig n i r else 0
  | .free k n i => if 1 ≤ k ∧ k ≤ m ∧ n ≤ cap k then s.free k n i else 0

abbrev Notes (I A : Type) := MvPolynomial (Knob I A) ℝ

/-- Universal polynomial recipe. -/
structure Score (I A : Type) where
  term : I → Line (Notes I A)
  degree (i k) : (term i k).totalDegree ≤ cap k
  bound (i k t) : ((term i k).coeff t).totalDegree ≤ cost k

namespace Score

variable (f : Score I A)

def tune [Algebra ℝ R] (s : Setup I A R) (m : ℕ) (i : I) : Line R :=
  fun k => map (aeval (s.reads m)).toRingHom (f.term i k)

structure Sound [Fintype I] [Fintype A] : Prop where
  solve {R : Type} [CommRing R] [Algebra ℝ R] {s : Setup I A R} {m} :
    s.Good m → s.Solved m (f.tune s m)
  unique {R : Type} [CommRing R] [Algebra ℝ R] {s : Setup I A R} {m P} :
    s.Good m → s.Solved m P →
      ∀ i, ∀ {k}, 1 ≤ k → k ≤ m → f.tune s m i k = P i k

end Score

/-! ## On evaluation -/

section
variable [Zoom]

/-- Inputs for estimating an evaluated eikonal residual. Pointwise.
The last argument G is the actual cometric at the chosen point.
-/
structure Audible (m : ℕ) (g : Form K) (x z : K) (P : Line K)
    (d : ℝ) (τ : K) (y : Fin 2 → K) (G : KMat 4 4) : Prop where
  nonneg : 0 ≤ d
  scale : Price (d/5) τ
  at_point : Price 0 y
  null {k} (hk : k ≤ m) : eik g x z P k = 0
  x_bound : Price (-d/200) x
  z_bound : Price (-d/200) z
  bound {k} (hk : 1 ≤ k) (hle : k ≤ m) (t) : Price (-d/100) ((P k).coeff t)
  coeff_g {k} (hk : k ≤ m) (u v t) : Price (-(k+1 : ℝ)*d/100) ((g k u v).coeff t)
  error (u v) : Price ((m+1 : ℝ) * (0.19*d))
    (G u v - ∑ k ∈ Finset.range (m+1), τ^k * eval y (g k u v))

structure Accurate (m : ℕ) (x z : K) (P : Line K)
    (d : ℝ) (τ : K) (y : Fin 2 → K) (G : KMat 4 4) : Prop where
  coeff (t) : Price (0.19*d) ((total m τ P).coeff t)
  near : Price (0.19*d) (cov m τ x z P y - mom x z)
  defect : Price ((m+1 : ℝ) * (0.16*d))
    (cov m τ x z P y ⬝ᵥ (G *ᵥ cov m τ x z P y))

end
end Song
open Song

/-- Interpolation and evaluation theorems. -/
class Chirp where
  score (I A : Type) [Fintype I] [Fintype A] : Score I A
  sound (I A : Type) [Fintype I] [Fintype A] : (score I A).Sound

  price [Zoom] {I A : Type} (f : Score I A) {s : Setup I A K} {m : ℕ} {a : ℝ} :
    0 ≤ a → (∀ j, Price (-a) (s.reads m j)) →
      ∀ i k t, Price (-((cost k : ℝ)*a)) ((f.tune s m i k).coeff t)

  lifts [Zoom] {I A α β : Type} [Reps α β] (f : Score I A)
      {s : α → Setup I A K} {m : ℕ} {U : Set α} :
    (∀ j, LiftsOn (fun a => (s a).reads m j) U) →
      ∀ i k t, LiftsOn (fun a => (f.tune (s a) m i k).coeff t) U

  evaluate [Zoom] {m g x z P d τ y G} :
    Audible m g x z P d τ y G → Accurate m x z P d τ y G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
