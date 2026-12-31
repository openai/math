module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Raw
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.Jensen.Relay

/-!
# The node limit API

Paper 1, Realization F. From the hypotheses of `Node.Raw`, this supplies node
systems T with

* an old embedding;
* `take`, producing the node point on a sensor described by raw points, intended
  only for families with good second-order tails (here guaranteed by Gaussianity
  and uniform second moment bound; see `Eligible`);
* budget for all the measurements, built with `take`;
* each evaluation after realization in an ambient system admits a Browser.
  This is a **single filter** with metric witness (`Flue`) linking many raw
  calculations with their counterparts in the evaluation.

In particular, knowledge of a suitable raw family lifts through `take`, realization
and evaluation. When a lifted point becomes part of a measurement request, its lift
is consistent with the request, by definition of those requests.

API users need not know about Loeb measure, tails, tight limits, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

namespace Raw
variable (P : Raw I C)

/-- Browser index: base, stage, sample. -/
structure Ix (i : I) where
  m : ℕ
  n : ℕ
  ω : P.Ω i n

variable {P} {i : I}
abbrev Ix.src (j : P.Ix i) := P.S i j.n j.ω
abbrev Ix.ref (j : P.Ix i) := P.heat i j.n j.ω j.m

variable (P)
abbrev Draft (i : I) (s : P.stack) := ∀ j : P.Ix i, j.src (P.sensor s j.n)

def Often (p : P.Ix i → Prop) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ᶠ n in P.U.f, ∀ ω, p ⟨m,n,ω⟩

def Eligible {s} (x : P.Draft i s) : Prop :=
  ∃ D : ℝ, P.Often fun j =>
    dist (j.ref _) (x j) ^ 2 ≤ D ∧
    displacement (j.ref _) (x j) =
      gaussianReal 0 (dist (j.ref _) (x j) ^ 2).toNNReal

end Raw

/-- Core outputs: one system for each place. -/
structure World (P : Raw I C) (L : LabelCat C P.stack) [L.Law] where
  T (i : I) : LMS L.cat
  tits (i : I) : (T i).TitsSystem
  old (i) : (P.O i).Embedding ((T i).pull L.inclR)
  take (i) (s : P.stack) (x : P.Draft i s) : T i (L.sensorRow s)

namespace World
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] (W : World P L)
abbrev M i := (W.tits i).space
abbrev solar i := (W.tits i).solar

section Budget
variable [Fintype I]

/-- The Q (relative realization) payload. -/
def Budget (q : P.Menu) : Prop :=
  ∃ req : Requests L W.M,
    (∀ {s x c} (_ : q.cap s x c), ∃ X,
      req.cap s X c ∧ ∀ i (t : ℝ), 0 ≤ t →
        W.solar i (dilate t (X i)) = W.take i s (fun j => x i j.n j.ω j.m t)) ∧
    ∀ e : ∀ i, q.gen.Embedding ((W.M i).pull L.inclR),
      (∀ i {A} (x : q.gen A), W.solar i (e i x) = W.old i (q.ray i x)) →
      req.Budget e q.hn W.solar

end Budget

section Browser
variable {D : Ac.{0}} [Tensor D] [Rows D]

open Raw Jensen

/-- Browser specialised to one evaluation. Its `Flue` tends to the **evaluation**;
`rel_take` and `rel_old` certify appropriateness for the node system at i. -/
structure Browser (i : I) {F : RowFun L.cat D} {B : LMS D}
    (loc : (W.T i).Rel (B.pull F))
    {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fiber : Ω → LMS D}
    (sec : B.Sections μ fiber) (e : Ω) where
  filter : Filter (P.Ix i)
  [neBot : filter.NeBot]
  eventually {p} (h : P.Often p) : ∀ᶠ j in filter, p j
  flue : Flue.{0,0,0,0,0} (D := fun n => (P.K n).cat) filter Ix.n Ix.src (fiber e)
  ref {a A} (k : flue.Link a A) : flue.Rel k (fun j => j.ref _) 0
  dist {a A} {k : flue.Link a A} {x y u v} (hx : flue.Rel k x u) (hy : flue.Rel k y v) :
    Tendsto (fun j => dist (x j) (y j)) filter (𝓝 (dist u v))
  gap {a A} {k : flue.Link a A} {x y u v} (hx : flue.Rel k x u) (hy : flue.Rel k y v) :
    Tendsto (fun j => gap (x j) (y j)) filter (𝓝 (gap u v))
  shift {a A} {k : flue.Link a A} {x u} (hx : flue.Rel k x u) (t : ℝ) :
    flue.Rel k (fun j => shift (x j) t) (shift u t)
  inf {a A} {k : flue.Link a A} {x y u v} (hx : flue.Rel k x u) (hy : flue.Rel k y v) :
    flue.Rel k (fun j => x j ⊓ y j) (u ⊓ v)
  mul {a A b B'} (k : flue.Link a A) (k' : flue.Link b B') :
    ∃ l : flue.Link (fun n => a n * b n) (A * B'),
      ∀ ⦃x y u v⦄, flue.Rel k x u → flue.Rel k' y v →
        flue.Rel l (fun j => j.src.mul (x j) (y j)) ((fiber e).mul u v)
  act {a A B'} (k : flue.Link a A) (g : Row.Iso A B') :
    ∃ l : flue.Link a B', ∀ ⦃x u⦄, flue.Rel k x u → flue.Rel l x ((fiber e).act g u)
  congr {a A} {k : flue.Link a A} {x y u} (hx : flue.Rel k x u) (h : ∀ᶠ j in filter, x j = y j) :
    flue.Rel k y u
  old (A) : flue.Link (fun n => (P.K n).inclR.row A) (F.row (L.inclR.row A))
  sensor (s) : flue.Link (P.sensor s) (F.row (L.sensorRow s))
  rel_old {A} (x : P.O i A) (hx : IsScalarBound 0 x) {y} (hy : loc.has (W.old i x) y) :
    sec.Good y ∧
      flue.Rel (old A) (fun j => P.spread i j.n j.ω x) (sec.rep y e)
  rel_take {s} (x) (hx : P.Eligible x) {y} (hy : loc.has (W.take i s x) y) :
    sec.Good y ∧
      flue.Rel (sensor s) x (sec.rep y e)
  sensorGate {s t} {x : P.Draft i s} {y : P.Draft i t} {u}
      (g : GA s t) (hx : flue.Rel (sensor s) x u)
      (h : ∀ᶠ j in filter, ∃ g', Stack.Shows j.n g g' ∧
        j.src.act ((P.K j.n).sensorMap g') (x j) = y j) :
    flue.Rel (sensor t) y ((fiber e).act (F.rowIso (L.sensorMap g)) u)
  sensorMul {s t x y u v} (hx : flue.Rel (sensor s) x u) (hy : flue.Rel (sensor t) y v) :
    flue.Rel (sensor (s ⋄₉ t))
      (fun j => j.src.act ((P.K j.n).sensorMul _ _) (j.src.mul (x j) (y j)))
      (((fiber e).pull F).act (L.sensorMul s t) (((fiber e).pull F).mul u v))

attribute [instance] Browser.neBot
end Browser

structure Good [Fintype I] : Prop where
  budget (q : P.Menu) : q.Valid → W.Budget q
  browser (i : I)
      {D : Ac.{0}} [Tensor D] [Rows D] {F : RowFun L.cat D} {B : LMS D}
      (loc : (W.T i).Rel (B.pull F)) (h : loc.Isometric)
      {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
      [OpensMeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {fiber : Ω → LMS D}
      (hp : ∀ e, (fiber e).Pure)
      (sec : B.Sections μ fiber) (hs : sec.AllBounded) (e : Ω) :
    Nonempty (W.Browser i loc sec e)

end World

/-- Node limit existence API. -/
class NodeAPI : Prop where
  exists_world {I : Type} [Fintype I] [Nonempty I] {C : Ac.{0}} [Tensor C] [Rows C]
      (P : Raw I C) (h : P.Sound) (L : LabelCat C P.stack) [L.Law] :
    ∃ W : World P L, W.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
