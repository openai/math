module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Season
public import Mathlib.Analysis.Convex.Function

/-!
# Entropy statements

Main statements supporting price:entropy:intrinsic, price:entropy:rectangle,
price:entropy:measure. For price:entropy:tails see `Season`. See also
`Provision` supporting scalar existence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I J : Type}
  {X U : C} {Y : I → C} {V : J → C}

/-- Intrinsic entropy. The reading formula bundles the definition by
scalar extension (existence), the homogeneous extension of the
definition, and independence. Nonnegative-weight domain realized as
real weights clipped below at 0. Pointwise topology by continuous
families. -/
structure Intrinsic [Finite I] (r : Rank C) (A : Rows X Y) : Prop where
  reading (z h) : Reading r A z h ↔ h = entropy r A z
  continuous {T : Type} [TopologicalSpace T] (q : T → Rank C)
      (hq : ∀ {E F : C} (f : Mor E F), Continuous (fun t => (q t).val f))
      (z : T → I → ℝ) (hz : Continuous z) :
    Continuous (fun t => entropy (q t) A (z t))
  mono {z w} {q : Rank C} (hz : z ≤ w) (hq : ∀ {E F : C} (f : Mor E F), r.val f ≤ q.val f) :
    entropy r A z ≤ entropy q A w
  homog (z) {c : ℝ} (hc : 0 ≤ c) : entropy r A (c • z) = c * entropy r A z
  convex : ConvexOn ℝ univ (entropy r A)
  submodular z w :
    entropy r A (z ⊓ w) + entropy r A (z ⊔ w) ≤ entropy r A z + entropy r A w
  natural {D : Ac.{0}} [Tensor D] (s : Rank D) (F : TFun C D) (keep : r.Keeps s F) (z) :
    entropy s (travel F A) z = entropy r A z
  exp_derivative (z v : I → ℝ) : RightD
    (fun t => entropy r A (fun i => z i * Real.exp (t * v i)))
    (change (entropy r A) z (z * v))

def rho [Finite I] (r : Rank C) (A : Rows X Y) (z x) :=
  change (entropy r A) z (z * x) / entropy r A z

/-- Rectangular independence, including entropy product at arbitrary
nonnegative product weights. -/
structure Rectangle [Fintype I] [Fintype J] (r : Rank C) (A : Rows X Y) (B : Rows U V) :
    Prop where
  product {z w} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    entropy r (joint A B) (grid z w) = entropy r A z * entropy r B w
  events {z w x y} (hz : 0 ≤ z) (hw : 0 ≤ w)
      (pa : 0 < entropy r A z) (pb : 0 < entropy r B w)
      (hx : Binary x) (hy : Binary y) :
    rho r (joint A B) (grid z w) (grid x y) = rho r A z x * rho r B w y ∧
    rho r (joint A B) (grid z w) ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) =
      rho r A z x + rho r B w y - rho r A z x * rho r B w y
  gradient {z : I → ℝ} {w : J → ℝ} (hz : ∀ i, 0 < z i) (hw : ∀ j, 0 < w j)
      {L M} (d : HasFDerivAt (entropy r A) L z) (d' : HasFDerivAt (entropy r B) M w) :
    HasFDerivAt (entropy r (joint A B)) (tensorD L M) (grid z w)

/-- Singular measures. See also `Season` for mass, mean and law on
the identity. -/
structure MeasureTheorem (r : Rank C) {Z : C} (f : Mor X Z) : Prop where
  unique μ : Singular r f μ ↔ μ = law r f
  integral {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropy r (probe f) (duo a b) = ∫ x : unitInterval, max a (b * (x : ℝ)) ∂(law r f)
  natural {D : Ac.{0}} [Tensor D] (s : Rank D) (F : TFun C D) (keep : r.Keeps s F) :
    law s (F.map f) = law r f
  scalar (z : Scalars C) (c : unitInterval) (hc : (r.val z : ℝ) = (c : ℝ)) :
    law r (byScalar z f) = (law r f).map (fun x => c * x)

/-- Row tail as a Sylvester rank at a fixed threshold. -/
structure TailRank (r : Rank C) (a : ℝ) : Prop where
  nn {E F : C} (f : Mor E F) : 0 ≤ tail r f a
  zero (E F : C) : tail r (0 : Mor E F) a = 0
  seq {E F G : C} (f : Mor E F) (g : Mor F G) :
    tail r (f ≫ₐ g) a ≤ min (tail r f a) (tail r g a)
  block {E F G H : C} (f : Mor E F) (g : Mor G H) :
    tail r (bip.map f g) a = tail r f a + tail r g a
  triangular {E F G H : C} (f : Mor E F) (g : Mor G H) (h : Mor G F) :
    tail r f a + tail r g a ≤
      tail r (bip.desc (bip.lift f (0 : Mor E H)) (bip.lift h g)) a

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
