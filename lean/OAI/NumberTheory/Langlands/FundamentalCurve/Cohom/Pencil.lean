module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Radix
public import OAI.CategoryTheory.Langlands.Arrow.Snake

/-!
# Pencil certificate by saturated graded modules

For fixed w, increment h > 0, and X : V, the module is given by the H⁰ at
widths w+nh, with coordinate operators the shifts by h along p,q. In this
format:

* Commuting shifts and saturation are `Good.rad0_comm` and `Koszul.rad0`.
* Horizontal projection comes from `Good` and the complex-level projection
  formula, directly.
* `SheafExact` certifies short exactness for the sheaves.
* `Computes` certifies that H¹ at w computes Čech cohomology at w.
* `UnitFree` certifies freeness on the unit (w=0) by recursive decomposition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V]
  {i : TFun H V} {t : CohomTape H} (c : Cohom i t)


/-- Strong criterion: exact on first two terms
and asymptotically epic in length. -/
def SheafExact [Abel V] : Prop :=
  (∀ w, (c.H0 w).LeftExact) ∧
  ∀ ⦃Y Z : V⦄ (g : Mor Y Z), g.Epic →
    Tendsto (fun w => length H ((c.H0 w).map g).range.quot) atTop (𝓝 0)


/-- High twists jointly faithful. -/
def HighFaithful : Prop :=
  ∀ ⦃X Y⦄ (f : Mor X Y), f ≠ 0 → ∀ᶠ w in atTop, (c.H0 w).map f ≠ 0

/-- Coherence criterion for actions: rigidity of comparisons.
Any endomorphism on H⁰ commuting with two coordinate shifts and
vanishing on horizontal coefficients in positive widths is zero. -/
def Pinned (p q : Nat.Primes) : Prop :=
  ∀ (η : ∀ w, AT (c.H0 w) (c.H0 w)),
    (∀ u v, u ≤ v → ∀ r ∈ ({p,q} : Set Nat.Primes), ∀ X,
      (c.rad0 r u v).app X ≫ₐ (η v).app X = (η u).app X ≫ₐ (c.rad0 r u v).app X) →
    (∀ w > 0, ∀ A, (η w).app (i A) = 0) →
    ∀ w X, (η w).app X = 0

/-- Standard Čech Koszul boundary. We use equal shifts of size u ≥ 0;
set u=n·h for the pencil. -/
def boundary {c} {p q : Nat.Primes} (h : Koszul (i := i) (t := t) c p q)
    (w : ℝ) (X) {u : ℝ} (hu : 0 ≤ u) :
    Mor (c.H0 (w+2*u) X) (c.H1 w X) :=
  δ (h (v := w+u) (w := w+u) (le_add_of_nonneg_right hu)
      (le_add_of_nonneg_right hu) (by ring) X)


/-- H¹ as the Čech limit, certified by rank. -/
structure Computes {p q} (h : c.Koszul p q) : Prop where
  natural (w) {X Y} (f : Mor X Y) {u} (hu : 0 ≤ u) :
    (c.H0 (w+2*u)).map f ≫ₐ boundary h w Y hu =
      boundary h w X hu ≫ₐ (c.H1 w).map f
  exact (w X) {u} (hu : 0 ≤ u) :
    ExactA (bip.desc ((c.rad0 q (w+u) _).app X) (-((c.rad0 p (w+u) _).app X)))
      (boundary h w X hu)
  trans (w X) {u v} (hu : 0 ≤ u) (hv : u ≤ v) :
    (c.rad0 p (w+2*u) (w+u+v)).app X ≫ₐ
      (c.rad0 q (w+u+v) (w+2*v)).app X ≫ₐ boundary h w X (hu.trans hv) =
        boundary h w X hu
  dense (w X) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ hu : 0 ≤ u,
      length H (boundary h w X hu).range.quot < ε

/-- At unit: nonpositive widths zero.
For positive widths u,v, decomposition by coordinate powers.
In particular for multiples of h the recursive decomposition u = h, v = nh
certifies a free module on H⁰(h). -/
def UnitFree (p q : Nat.Primes) : Prop :=
  (∀ w ≤ 0, IsZeroA (c.H0 w (tUnit V))) ∧
  ∀ u > 0, ∀ v > 0, (bip.desc ((c.rad0 q u (u+v)).app (tUnit V))
    ((c.rad0 p v (u+v)).app (tUnit V))).IsIso


structure PencilCertificate [Abel V] : Prop where
  good : c.Good Set.univ
  koszul {p q} (hne : p ≠ q) : c.Koszul p q
  exact : c.SheafExact
  faithful : c.HighFaithful
  pinned {p q} (hne : p ≠ q) : c.Pinned p q
  computes {p q} (hne : p ≠ q) : c.Computes (koszul hne)
  unit {p q} (hne : p ≠ q) : c.UnitFree p q

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
