module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Arena
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert

/-!
Contact algebra API, P9 TP spectral extension after Synthetic I §48.

Closed sky:
* Augmented algebra with face bands and halfspace projections on pages.
  The extra scalar summand can be regarded as lying at positive infinitesimal
  radial coordinate.
* Filtration v at tilt c giving orders of vanishing. v c h x means v_c(x) ≥ h.

The contact principle gives three such algebras: seeds, operator insertion, fees.
The principle for a given A will be proved via Tap.NoArbitrage.
Work throughout with strict slack; e.g. fee premises have strict lower order.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

open MeasureTheory NNReal

variable {ι : Type}

structure Sky (ι : Type) where
  R : Type
  [ring : CommRing R]
  [rat : Algebra ℚ R]
  bar : Key ι → ℝ → AddSubgroup R
  cut : Page ι → Dir ι → ℝ → (R →+ R)
  v : ℝ≥0 → ℝ → AddSubgroup R

  tick_mono (c) : Antitone (v c)
  tick_closed (c h x) : (∀ b < h, x ∈ v c b) → x ∈ v c h
  tick_all (c x) : ∃ h, x ∈ v c h
  tick_unit (c q) : algebraMap ℚ R q ∈ v c 0
  tick_mul {c h k x y} : x ∈ v c h → y ∈ v c k → x*y ∈ v c (h+k)
  tick_root {c h x} {n : ℕ} : 0 < n → x^n ∈ v c (n*h) → x ∈ v c h
  tick_cut {c h x} (p d b) : x ∈ v c h → cut p d b x ∈ v c h
  weaken (p) (d : Dir ι) (b) {c c' : ℝ≥0} {h h' x} :
    (∀ ξ : Mom ι, 0 < rad ξ → d.val ξ < b →
      h' - c' * rad ξ ≤ h - c * rad ξ) →
    x ∈ bar (d.key p) b → x ∈ v c h → x ∈ v c' h'

  unit (q) (k) {b} : 0 < b → algebraMap ℚ R q ∈ bar k b
  mono (p) (d : Dir ι) : Monotone (bar (d.key p))
  prod (p) (d : Dir ι) {b b' x y} :
    x ∈ bar (d.key p) b → y ∈ bar (d.key p) b' → x * y ∈ bar (d.key p) (b+b')
  empty (P : Plot ι) :
    (∀ ξ ∈ P.inside, ¬0 < rad ξ) →
    ∀ x, (∀ d b, (d,b) ∈ P.tests → x ∈ bar (d.key P.page) b) → x = 0
  cut_mem (p d b x) : cut p d b x ∈ bar (d.key p) b
  cut_gap (p d b x) : x - cut p d b x ∈ bar ((-d).key p) (-b)
  cut_keeps (p d b) (d' : Dir ι) (b' x) :
    x ∈ bar (d'.key p) b' → cut p d b x ∈ bar (d'.key p) b'

attribute [instance] Sky.ring Sky.rat

namespace Sky

variable (X : Sky ι)

def face (p : Page ι) (d : Dir ι) := X.bar (d.key p)

def has (P : Plot ι) (x : X.R) : Prop :=
  ∀ d b, (d,b) ∈ P.tests → x ∈ X.face P.page d b

def better (c : ℝ≥0) (h : ℝ) (x : X.R) : Prop :=
  ∃ h' > h, x ∈ X.v c h'

def away (x : X.R) : Prop :=
  ∃ p d b, b < 0 ∧ x ∈ X.face p d b

structure Moves {X Y : Sky ι} (f : X.R →+* Y.R) : Prop where
  value {c h x} : x ∈ X.v c h → f x ∈ Y.v c h
  face {p d b x} : x ∈ X.face p d b → f x ∈ Y.face p d b

structure Charge (a : ℝ) where
  plot : Plot ι
  low : ℝ
  high : ℝ
  x : X.R
  away : X.away x
  has : X.has plot x
  before : X.better 2 low x
  increase : low ≤ high
  capped : plot.capped a

end Sky

/-- Monomials. -/
def mon {R : Type*} [CommMonoid R] [Fintype ι] (t : Option ι → R) :
    Multiplicative (Exp ι) →* R where
  toFun x := ∏ i, t i ^ (x.toAdd i)
  map_one' := by simp
  map_mul' := by simp [pow_add, Finset.prod_mul_distrib]

def sub {R Atom : Type*} [CommRing R] [Fintype ι]
    (t : Option ι → R) (G : Atom → R) :
    Poly (Exp ι) Atom →+* R :=
  Poly.eval (mon t) (fun _ => mul_comm _) G

/-- Three-stage contact principle. Fixed seed plots; scalar signal selection;
operator insertion; finite simultaneous charges. -/
def Contact [Fintype ι] (μ : Measure (Mom ι)) (A : Type) [Ring A] : Prop :=
  ∀ (a : ℝ), 0 < a →
  ∀ (σ : Type) [Fintype σ] (plots : σ → Plot ι),
    (∀ i, (plots i).capped a) →
  ∀ (c : ℝ≥0), c ≤ 2 →
  ∃ (X : Sky ι) (seed : σ → X.R),
    (∀ i, X.has (plots i) (seed i)) ∧
    (∀ i, seed i ∈ X.v 2 0) ∧
  ∀ (t : Option ι → X.R) (h : ℝ),
    (∀ i, X.away (t i)) →
    (∀ i, X.better 0 h (t i)) →
  ∀ (Atom : Type) [Finite Atom] (g : Atom → AddMonoidAlgebra A (Exp ι))
    (pay : Atom → ℝ),
    (∀ u w, Commute (g u) (g w)) →
    (∀ u, ∀ m ∈ (g u).coeff.support, m ≠ 0 ∧ pay u ≤ (∑ i, (m i : ℝ)) * h) →
  ∃ (Y : Sky ι) (f : X.R →+* Y.R) (G : Atom → Y.R),
    Sky.Moves f ∧
    (∀ u, G u ∈ Y.v 0 (pay u)) ∧
    (∀ p, Poly.expand g p = 0 → sub (f ∘ t) G p = 0) ∧
  ∀ (τ : Type) [Fintype τ] (job : τ → Y.Charge a),
    (∑ j, (job j).plot.fee μ a ((job j).high - (job j).low)) <
      (2 - (c : ℝ)) * (∑ i, (plots i).mass μ a) →
  ∃ (Z : Sky ι) (r : Y.R →+* Z.R),
    Sky.Moves r ∧
    (∀ j, r (job j).x ∈ Z.v 1 (job j).high) ∧
    ∃ i, ¬ Z.better c 0 (r (f (seed i)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
