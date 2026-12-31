module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Safe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathScroll
public import Mathlib.Analysis.Convex.Function

/-!
# Clock bath calls

This API abstracts calls at the reindexed/extended arithmetic.
It does not need an actual measure, just calls and positivity rules.

At a vertical bath normalized calls converge along an observation, with scroll
(vertical singular calculus) possibly changing *even within a given clock stage*.
The vertical law at small scale, for fixed data, converges to that of one scroll,
the `base` (old evaluation, for local prices).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open MeasureTheory Filter
open scoped Ac Topology NNReal

/-- An observation, reindexing the clock and providing scrolls (e.g. at evaluations). -/
structure Observation (I : Type) (C : Ac.{0}) [Tensor C] where
  J : Type
  proj : J → I
  u : Ultrafilter J
  read : J → Scroll C
  base : Scroll C

/-- Deck of calls at the clock (for a single world). -/
structure Deck (I : Type) (C : Ac.{0}) [Tensor C] (H : Type) where
  obs : Observation I C
  call : (A B : Rack I C H) → Arr A.obj B.obj → ℝ → ℝ

variable {I : Type} {C : Ac.{0}} [Tensor C]

abbrev Observation.fl (o : Observation I C) : Filter o.J := (o.u : Filter o.J)

structure Observation.Law (o : Observation I C) (t : Timer I) (k : Kit C) : Prop where
  tendsto : Tendsto o.proj o.fl t.fl
  reads (j) : (o.read j).Law k
  base : o.base.Law k
  scan {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k) (f x) :
    Tendsto (fun j => callPayoff ((o.read j).law A B f) x) o.fl
      (𝓝 (callPayoff (o.base.law A B f) x))

namespace Deck

variable {H : Type} (p : Deck I C H)

def clean (A B : Rack I C H) (f : Arr A.obj B.obj) : Prop :=
  p.call A B f 0 = 0

def isometry (A B : Rack I C H) (f : ∀ i, IsoA (A.obj i) (B.obj i)) : Prop :=
  p.clean A B (fun i => (f i).hom) ∧ p.clean B A (fun i => (f i).inv)

structure Law [Zero H] (t : Timer I) (k : Kit C) : Prop where
  observation : p.obs.Law t k

  nonneg {A B f} (h : Safe t k A B f) (x) : 0 ≤ p.call A B f x
  anti {A B f} (h : Safe t k A B f) : Antitone (p.call A B f)
  continuous {A B f} (h : Safe t k A B f) : Continuous (p.call A B f)
  tendsto {A B f} (h : Safe t k A B f) : Tendsto (p.call A B f) atTop (𝓝 0)
  convex {A B f} (h : Safe t k A B f) : ConvexOn ℝ Set.univ (p.call A B f)

  cong {A B f g} (h : Safe t k A B f) (h' : Safe t k A B g)
      (he : ∀ᶠ i in t.fl, f i = g i) : p.call A B f = p.call A B g
  add {A B f g} (h : Safe t k A B f) (h' : Safe t k A B g) (x) :
    p.call A B (f+g) x ≤ p.call A B f x + p.call A B g x
  seq {A B D f g} (h : Safe t k A B f) (h' : Safe t k B D g) (x y) :
    p.call A D (fun i => f i ≫ₐ g i) (x+y) ≤ p.call A B f x + p.call B D g y

  zero {A B} (h : Safe t k A B 0) (x) : p.call A B 0 x = 0
  neg {A B f} (h : Safe t k A B f) : p.call A B (-f) = p.call A B f
  id {A : Rack I C H} (ha : A.Valid t k) (x) :
    p.call A A (fun _ => aid _) x = A.mass t k * max (-x) 0

  spectator {A B D : Rack I C H} {f} (h : Safe t k A B f) (hd : D.Valid t k) (x) :
    p.call (A.pair D) (B.pair D) (fun i => f i ▷ₐ D.obj i) x =
      D.mass t k * p.call A B f x
  tensor {A B D E f g} (h : Safe t k A B f) (h' : Safe t k D E g)
      {x y} (hx : 0 < p.call A B f x) (hy : 0 < p.call D E g y) :
    0 < p.call (A.pair D) (B.pair E) (fun i => f i ⊗ₐ g i) (x+y)

  assoc {A B D : Rack I C H} (ha : A.Valid t k) (hb : B.Valid t k) (hd : D.Valid t k) :
    p.isometry ((A.pair B).pair D) (A.pair (B.pair D)) (fun _ => tAssoc _ _ _)
  braid {A B : Rack I C H} (ha : A.Valid t k) (hb : B.Valid t k) :
    p.isometry (A.pair B) (B.pair A) (fun _ => tBraid _ _)
  lunit {A : Rack I C H} (ha : A.Valid t k) : p.isometry (.pair .one A) A (fun _ => tLUnit _)
  runit {A : Rack I C H} (ha : A.Valid t k) : p.isometry (A.pair .one) A (fun _ => tRUnit _)

  fuse_wire {A B : I → Box} {a b} (ha : WireSize t A a) (hb : WireSize t B b) (z) :
    p.isometry (.pair (.hor A a z) (.hor B b z)) (.hor (fun i => (A i).prod (B i)) (a+b) z)
      (fun _ => .refl _)

  /-- Passage at flat racks (vertical law). -/
  scan {A B f} (h : Safe t k A B f) (ha : A.Flat) (hb : B.Flat) (x) :
    Tendsto (fun j =>
      let i := p.obs.proj j
      Real.exp (-A.energy i) / t.N i *
        callPayoff ((p.obs.read j).law (A.dress i) (B.dress i) (f i)) (t.N i * x))
      p.obs.fl (𝓝 (p.call A B f x))

end Deck

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
