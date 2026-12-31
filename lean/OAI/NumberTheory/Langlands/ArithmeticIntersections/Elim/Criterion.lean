module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Restrict
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
public import OAI.NumberTheory.Langlands.Slab
public import OAI.NumberTheory.Langlands.Score.ExtLevel
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Criterion for conditioning

This file states the interface to the lexicographic optimization
argument for finding a system of independent cuts and compatible
tensor degrees. We use an *exact* version of the argument. In particular
conditioning goes to actual children, rather than sequences with
vanishing errors; it may do so by using fine subdivisions and taking
a limit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open Filter

variable {C : Ac.{0}} [Tensor C]

/-- Narrow tests suffice to bound discrepancies against any subsystem.
A test is narrow if its wire has a symbol with narrow slope range.
-/
def NarrowTest {S : Symbols C} {W : WireSys C} [W.Complete] (P : Pricing S W) : Prop :=
  ∀ (U : W.Sub) {A : C} (p : W.pred A) (K : ℝ),
    (∀ h : ℝ, 0 < h →
      ∀ {B} (y : S.sym B) (a : ℝ), (P.degree y).hn.InRange a (a + h) →
        ∀ (q : W.pred B), U.mem q → W.discrepancy p q ≤ K * h * W.mass B) →
    ∀ {B} (q : W.pred B), U.mem q → W.discrepancy p q ≤ 0

/-- A trial has priced wires, some cuts marked as compatible (we include
rationality in compatibility), and some seed cuts. Every seed must have
zero discrepancy with every compatible cut, and itself be compatible.

Seeds will be retained by the optimizer, which will do its successive
optimizations only among compatible cuts. -/
structure Trial (S : Symbols C) (I : C → Type) (W : WireSys C) [W.Complete] where
  /-- Degree data. -/
  price : Pricing S W
  /-- Compatible cuts. -/
  compat : W.Sub
  rational {A : C} {p : W.pred A} : compat.mem p → price.Rational p
  /-- Seed cuts. -/
  seed {A : C} : I A → W.pred A
  seed_mem {A : C} (i : I A) : compat.mem (seed i)
  discrepancy_seed {A B} {p : W.pred A} (hp : compat.mem p) (i : I B) :
    W.discrepancy p (seed i) = 0
  /-- Optimizing prefixes are compatible. -/
  hn_mem {A : C} (x : S.sym A) (J : CutTilt (W.pred A)) (h : J.Uses compat.mem)
      (r : ℝ) : compat.mem ((price.tilt x J).hn.ge r)
  narrow : NarrowTest price

variable {S : Symbols C} {I : C → Type}

namespace Trial

/-- Minimal synchrony properties for an ultralimit trial for compactness.
We just require that certain cuts pass, not that this specify a function.

* The chosen pairs (family, limit) of cuts respect reference operations,
  seeds, rank.
* Given a degree label and a family of compatible cuts with a lower bound
  on their degrees, we can pass the cuts: we have such a chosen pair
  with this family, with a compatible limit that doesn't lose degree.
-/
structure Limit {ι : Type} {W : ι → WireSys C} [∀ j, (W j).Complete]
    {V : WireSys C} [V.Complete] (U : UFrame ι) (T : ∀ j, Trial S I (W j))
    (T' : Trial S I V) where
  /-- Chosen pairs. -/
  rel {A : C} : (∀ j, (W j).pred A) → V.pred A → Prop
  seed {A : C} (i : I A) : rel (fun j => (T j).seed i) (T'.seed i)
  pre {A B} (f : Mor A B) {p : ∀ j, (W j).pred B} {q} (h : rel p q) :
    rel (fun j => (W j).pre f (p j)) (V.pre f q)
  cyl {A : C} (B : C) {p : ∀ j, (W j).pred A} {q} (h : rel p q) :
    rel (fun j => (W j).ten.cyl B (p j)) (V.ten.cyl B q)
  inf {A : C} {p p' : ∀ j, (W j).pred A} {q q'} (h : rel p q) (h' : rel p' q') :
    rel (fun j => p j ⊓ p' j) (q ⊓ q')
  rank {A : C} {p : ∀ j, (W j).pred A} {q} (h : rel p q) :
    Tendsto (fun j => rk (p j)) U.f (nhds (rk q))
  obtain_limit {A : C} (x : S.sym A) (p : ∀ j, (W j).pred A)
      (hp : ∀ j, (T j).compat.mem (p j))
      (lower : ∃ C : ℝ, ∀ j, ↑C ≤ (T j).price.degree x (p j)) :
    ∃ q, T'.compat.mem q ∧ rel p q ∧
      limUnder U.f (fun j => (T j).price.degree x (p j)) ≤ T'.price.degree x q

variable {W V : WireSys C} [W.Complete] [V.Complete]

/-- A lift between trials. Used to cut down the situations in which
we shall need to construct children. -/
structure IsLift (T : Trial S I W) (T' : Trial S I V) (f : W.Emb V) : Prop where
  mem {A : C} {p : W.pred A} (hp : T.compat.mem p) : T'.compat.mem (f p)
  seed {A : C} (i : I A) : f (T.seed i) = T'.seed i
  degree {A : C} (x : S.sym A) {p : W.pred A} (hp : T.compat.mem p) :
    T.price.degree x p ≤ T'.price.degree x (f p)

end Trial

section Pivot

variable {W V : WireSys C} [W.Complete] [V.Complete]
variable {B A : C} {T : Trial S I W}

/-- Data to condition on. -/
structure Pivot (T : Trial S I W) (B : C) where
  label : S.sym B
  tilt : CutTilt (W.pred B)
  uses : tilt.Uses T.compat.mem
  pos : 0 < W.mass B

namespace Pivot

variable (b : Pivot T B)

/-- Tilted degree for conditioning. -/
def degree : Degree (W.pred B) := T.price.tilt b.label b.tilt

/-- Slopes. -/
def slope : Score (W.pred B) := b.degree.hn

/-- The same tilt cylindrically. -/
def cylDegree (x : S.sym A) : Degree (W.pred (B ⊗ₒ A)) :=
  T.price.tilt (S.tensor b.label x) (b.tilt.refMap (W.ten.cyl A))

/-- Intersection rank with upper levels of the pivot. -/
def tail (z : W.pred (B ⊗ₒ A)) (r : EReal) : ℝ :=
  rk (z ⊓ W.ten.cyl A (b.slope.geE r))

/-- Pairing of a cut with the cylinder of pivot slopes. -/
def pair (z : W.pred (B ⊗ₒ A)) : ℝ :=
  ∫ t : ℝ, b.tail z t - if t < 0 then rk z else 0

/-- Rank of a bin. -/
def mass (s : Slab) : ℝ :=
  s.diff fun r => rk (b.slope.geE r)

/-- Graded rank. -/
def bin (s : Slab) (z : W.pred (B ⊗ₒ A)) : ℝ :=
  s.diff (b.tail z)

/--
The grading budget for a cut. Its total should be at least

    tilted degree of the cut minus pairing with the slope.

We need to be able to pay out the budget bin-by-bin from the degree
of that cut's grades in the child trials. For zero mass bins (no child),
we just require their share to be nonpositive. A bin's share is defined
as upper cumulative budget (`reserve`) at its left endpoint minus
at its right endpoint.
-/
structure Budget where
  reserve {A : C} (x : S.sym A) (z : W.pred (B ⊗ₒ A)) (r : EReal) : ℝ
  total {A : C} (x : S.sym A) (z : W.pred (B ⊗ₒ A)) (hz : T.price.Rational z) :
    (b.cylDegree x z).toReal - b.pair z ≤ Slab.whole.diff (reserve x z)
  null {A : C} (s : Slab) (hs : b.mass s = 0) (x : S.sym A)
      (z : W.pred (B ⊗ₒ A)) (hz : T.price.Rational z) :
    s.diff (reserve x z) ≤ 0

variable {b}

/-- A child trial has an operation of grading in its bin. For rational cuts:
this is monotone, realizes the grading budget, has the prescribed ranks.
On compatible cuts, grading the cylinder (tensor with `B` on the left,
then grade) gives compatible cuts and respects the seed, preimage and cylinder
operations, for which we just need inequalities.

Only needed for positive bin mass.
-/
structure Child (d : b.Budget) (s : Slab) (T' : Trial S I V) where
  grade {A : C} : W.pred (B ⊗ₒ A) → V.pred A
  rational {A : C} (z : W.pred (B ⊗ₒ A)) (hz : T.price.Rational z) :
    T'.price.Rational (grade z)
  mono {A : C} {z z' : W.pred (B ⊗ₒ A)} (hz : T.price.Rational z)
      (hz' : T.price.Rational z') (le : z ≤ z') :
    grade z ≤ grade z'
  pay {A : C} (x : S.sym A) (z : W.pred (B ⊗ₒ A)) (hz : T.price.Rational z) :
    s.diff (d.reserve x z) ≤ b.mass s * (T'.price.degree x (grade z)).toReal
  rank {A : C} (z : W.pred (B ⊗ₒ A)) (hz : T.price.Rational z) :
    b.mass s * rk (grade z) = b.bin s z
  mem {A : C} {p : W.pred A} (hp : T.compat.mem p) :
    T'.compat.mem (grade (W.ten.lcyl B p))
  seed {A : C} (i : I A) :
    grade (W.ten.lcyl B (T.seed i)) ≤ T'.seed i
  pre {A A' : C} (f : Mor A' A) (p : W.pred A) (hp : T.compat.mem p) :
    grade (W.ten.lcyl B (W.pre f p)) ≤ V.pre f (grade (W.ten.lcyl B p))
  cyl {A : C} (A' : C) (p : W.pred A) (hp : T.compat.mem p) :
    grade (W.ten.lcyl B (W.ten.cyl A' p)) ≤ V.ten.cyl A' (grade (W.ten.lcyl B p))

end Pivot
end Pivot

variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable (T : ∀ t : Ω, Trial S I (W t))

/-- Stability of a pivot across a family of trials: its profit doesn't
change on any lift. We need conditioning only for stable pivots.
(Profit is the slope call transform.) -/
def Stable {t : Ω} {B} (b : Pivot (T t) B) : Prop :=
  ∀ t' (f : (W t).Emb (W t')), (T t).IsLift (T t') f →
    ((T t').price.tilt b.label (b.tilt.refMap f.app)).profit = b.degree.profit

/-- What the criterion requires of a family of trials. -/
structure Optimizable : Prop where
  exists_trial : Nonempty Ω
  mass_eq (t t' : Ω) (A : C) : (W t).mass A = (W t').mass A
  compact {ι : Type} (U : UFrame ι) [U.CI] (t : ι → Ω) :
    ∃ t', Nonempty (Trial.Limit U (fun j => T (t j)) (T t'))
  condition (t : Ω) {B} (b : Pivot (T t) B) (hb : Stable T b) :
    ∃ d : b.Budget, ∀ s : Slab, 0 < b.mass s → ∃ t', Nonempty (Pivot.Child d s (T t'))

/-- Successful subsystem of a trial. Its pricing is full (in particular
the subsystem has independent intersections); we also require that tilt
profits in the subsystem agree with those upstairs. -/
structure Trial.Retains {V : WireSys C} [V.Complete] (T : Trial S I V)
    (U : V.Sub) [U.sys.Complete] : Prop where
  full : (T.price.restrict U.incl).Full
  seed {A} (i : I A) : U.mem (T.seed i)
  profit_eq {A} (x : S.sym A) (J : CutTilt (U.sys.pred A)) :
    ((T.price.restrict U.incl).tilt x J).profit =
      (T.price.tilt x (J.refMap U.incl.app)).profit

/-- The conditioning criterion (statement). -/
class Criterion : Prop where
  /-- If we have an optimizable family, some trial has a complete
  subsystem with full pricing, retaining seeds and tilt profits. -/
  exists_full {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
      {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
      (T : ∀ t, Trial S I (W t)) (h : Optimizable T) :
    ∃ (t : Ω) (U : (W t).Sub) (_ : U.sys.Complete), (T t).Retains U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
