module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Batch
public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.BTBasic

/-!
# A node console

Partial strong link between array calculus and aggregate system. Links cover
sufficient bounded-tail points, operate monoidally (base `ref` sent to zero),
and give metric control also at the sample level, including rank.

This intervening interface avoids exposing row strictification, rebasing, or
tight V-limit in downstream uses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

abbrev Raw.Table (P : Raw I C) := ∀ n, Row (P.K n).cat
abbrev Raw.Data (P : Raw I C) (i) (a : P.Table) :=
  ∀ j : P.Ix i, j.src (a j.n)

/-- A row limit preserving tickets. -/
structure Printer (P : Raw I C) (L : LabelCat C P.stack) [L.Law] extends
    Row.Limit P.U.ultra (fun n => (P.K n).cat) L.cat where
  old (A) : Rep (fun n => (P.K n).inclR.row A) (L.inclR.row A)
  sensor (s) : Rep (P.sensor s) (L.sensorRow s)
  old_act {A B} (e : Row.Iso A B) :
    ∀ᶠ n in P.U.f, Mark (L.inclR.rowIso e) n ((P.K n).inclR.rowIso e)
  old_sum {A B} (h : Row.Same A B) :
    ∀ᶠ n in P.U.f, Mark (L.inclR.sumIso h) n ((P.K n).inclR.sumIso h)
  old_mul (A B) :
    ∀ᶠ n in P.U.f, Mark (L.inclR.mulIso A B) n ((P.K n).inclR.mulIso A B)
  sensor_map {s t : P.stack} (e : GA s t) {n g} (h : Stack.Shows n e g) :
    Mark (L.sensorMap e) n ((P.K n).sensorMap g)
  sensor_mul (s t : P.stack) :
    ∀ᶠ n in P.U.f, Mark (L.sensorMul s t) n ((P.K n).sensorMul (s n) (t n))

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}

/-- One-place node calculation. -/
structure Console (R : Printer P L) (i : I) where
  T : LMS L.cat
  site : P.Sample i → LMS L.cat
  [sitePure : ∀ e, (site e).Pure]
  d : T.Disintegration (P.ν i) site
  Link {a A} : R.Rep a A → P.Data i a → T A → Prop
  ref {a A} (ha : R.Rep a A) : Link ha (fun j => j.ref _) 0
  move {a A} {ha : R.Rep a A} {x z} (hx : Link ha x z) (t : ℝ) :
    Link ha (fun j => shift (x j) t) (shift z t)
  meet {a A} {ha : R.Rep a A} {x y z w} (hx : Link ha x z) (hy : Link ha y w) :
    Link ha (fun j => x j ⊓ y j) (z ⊓ w)
  act {a b A B} {ha : R.Rep a A} (hb : R.Rep b B) {x z} (hx : Link ha x z)
    (e : A.Iso B) {y : P.Data i b}
    (h : ∀ᶠ j in P.big i, ∃ f, R.Mark e j.n f ∧ j.src.act f (x j) = y j) :
    Link hb y (T.act e z)
  sum {a b A B} {ha : R.Rep a A} {hb : R.Rep b B} {x y z w}
    (hx : Link ha x z) (hy : Link hb y w) (h : A.Same B) (g : ∀ n, (a n).Same (b n)) :
    Link (R.rep_sum ha hb h g) (fun j => j.src.sum (g j.n) (x j) (y j)) (T.sum h z w)
  mul {a b A B} {ha : R.Rep a A} {hb : R.Rep b B} {x y z w}
    (hx : Link ha x z) (hy : Link hb y w) :
    Link (R.rep_mul ha hb) (fun j => j.src.mul (x j) (y j)) (T.mul z w)
  mean {a A} {ha : R.Rep a A} {x y z w} (hx : Link ha x z) (hy : Link ha y w) :
    Tendsto (avg (fun j => dist (x j) (y j) ^ 2)) P.V.f (𝓝 (dist z w ^ 2))
  sample_dist {a A} {ha : R.Rep a A} {x y z w} (hx : Link ha x z) (hy : Link ha y w) :
    ∀ᵐ e ∂P.ν i, Tendsto (fun r => dist (x (seed e r)) (y (seed e r))) P.V.f
      (𝓝 (dist (d.rep z e) (d.rep w e)))
  sample_rk {a A} {ha : R.Rep a A} {x z} (hx : Link ha x z) :
    ∀ᵐ e ∂P.ν i, Tendsto (fun r => rk (x (seed e r))) P.V.f (𝓝 (rk (d.rep z e)))
  tail {a A} {ha : R.Rep a A} {x z} (hx : Link ha x z) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
      ∀ᵐ e ∂P.ν i,
        dist (d.rep z e) (chop 0 (d.rep z e) t) ≤ ε
  scalar {a A} (ha : R.Rep a A) (x : P.Data i a) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ᶠ j in P.big i, shift (j.ref _) (-t) ≤ x j ∧ x j ≤ shift (j.ref _) t) :
    ∃ z, Link ha x z
  eligible {s} (x : P.Draft i s) (hx : P.Eligible x) : ∃ z, Link (R.sensor s) x z

attribute [instance] Console.sitePure

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
