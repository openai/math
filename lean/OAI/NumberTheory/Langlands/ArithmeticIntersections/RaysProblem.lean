module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS

/-!
# Q:realize — equivalence inputs

The manuscript application uses
* M = aggregate system at infinity of the given local T (`T.TitsSystem`);
* e induced by old (`QOldTits`), transporting every old flag;
* samples on M from samples on T by `HaveTitsDisintegration`.
These inputs do not require requests already sample-wise centered.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith LMS

open scoped SG

/-- Disintegration on a cone, into pure cones. -/
structure RaySamples {C : Ac.{0}} [Tensor C] [Rows C] (M : LMS C) where
  Ω : Type
  [events : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  fiber : Ω → LMS C
  [cone (ω : Ω) : (fiber ω).Cone]
  [pure (ω : Ω) : (fiber ω).Pure]
  d : M.Disintegration μ fiber

attribute [instance] RaySamples.events RaySamples.prob RaySamples.cone RaySamples.pure

variable [CompletionTheory.{0}] [HaveCanSpec]
  {R S : Arith} [Full R] [BsClosed R]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place}

variable (L v) in
/-- Scene and requests. `M` is an aggregate cone with asymptotic specialization to
the local system `T`. Can use all rays at infinity; or a subsystem. -/
structure RaysProblem where
  weight (i) : (v i).weight = 1
  coprime : Pairwise fun i j => (v i).Coprime (v j)
  T : I → LMS L.cat
  M : I → LMS L.cat
  old (i) : ((v i).system.pull R.bs.inclR).Embedding ((T i).pull L.inclR)
  e (i) : (R.generic.pull R.bs.inclR).Embedding ((M i).pull L.inclR)
  sun (i) : (M i).Solar (T i)
  agrees (i) {A} (x : (R.generic.pull R.bs.inclR) A) :
    sun i (e i x) = old i ((v i).canSun x)
  ratio (i) {A} (x y : M i A) : Tendsto
    (fun t => dist (sun i (dilate t x)) (sun i (dilate t y)) / t) atTop (𝓝 (dist x y))
  [cone (i) : (M i).Cone]
  sam (i) : RaySamples (M i)
  cap (s : G) : (∀ i, M i (L.sensorRow s)) → ℝ → Prop
  zero (s : G) : cap s 0 0
  mean {s X c} : cap s X c → ∀ i, rk (X i) = 0
  scale {s X c} (hx : cap s X c) (r : ℝ) (hr : 0 < r) :
    cap s (fun i => dilate r (X i)) (r * c)
  mul {s t X Y c d} (hx : cap s X c) (hy : cap t Y d) :
    cap (s ⋄₉ t) (fun i => (M i).act (L.sensorMul s t) ((M i).mul (X i) (Y i))) (c + d)

namespace RaysProblem
attribute [instance] cone
variable (P : RaysProblem L v)
open Requests

/-- Manuscript budget. -/
def Budget [Fintype I] : Prop :=
  ∀ {A} (f y : (R.generic.pull R.bs.inclR) A),
    (R.generic.pull R.bs.inclR).Split f → rk f = 0 →
    (R.generic.pull R.bs.inclR).Split y →
    ∀ {s X c}, P.cap s X c →
    ∀ (g : (L.cell A s).Iso (L.cell A s)) (i),
    ∀ᵐ ω ∂(P.sam i).μ,
      (∑ j, (P.sun j).J (target P.e f X j) (P.sun j (test P.e j g y))) -
        pairing ((P.sam i).d.rep (target P.e f X i) ω)
          ((P.sam i).d.rep (test P.e i g (coneAdd (R.hnFlag A) (dilate (Fintype.card I) y))) ω)
        ≤ c - pairing f (R.hnFlag A)

/-- Realization with ambient extension S.

* `F` labelled row functor, neutral sensors, compatible with old.
* `loc` local embeddings compatible with old.
* `gen` isometric correspondence between M and the new generic system,
  at least on all old and requested rays; intertwining specialization along the
  entire ray. "Isometric correspondence" uses just structural operations
  (0, shift, reframe, sum and tensor). It implies agreement of calculations
  also using e.g. meet, join, grading and closure, by determination.
* For each request a single flag at the prescribed cost or better, in the
  correspondence simultaneously for every i.
-/
structure Realization [Complete S] [Compatible S] (m : Map R S)
    (τ : ∀ i, Specialization (m.place (v i))) [∀ i, (τ i).Good] where
  F : RowFun L.cat S.B
  neutral (s : G) : (F.row (L.sensorRow s)).bdl.Neutral
  over : TI (L.inclR.seq F).toTFun (R.bs.inclR.seq m.bundleR).toTFun
  loc (i) : (P.T i).Embedding ((m.place (v i)).system.pull F)
  old (i) {A} (x : ((v i).system.pull R.bs.inclR) A) :
    loc i (P.old i x) = (m.place (v i)).system.act
      ((L.inclR.seq F).bridge _ over (RowFun.grade_unique_bdl ..) A).symm (m.loc rfl x)
  gen (i) : (P.M i).Rel (S.generic.pull F)
  isometric (i) : (gen i).Isometric
  rays (i) {A} {x : P.M i A} {y} (h : (gen i).has x y) (t : ℝ) (ht : 0 ≤ t) :
    loc i (P.sun i (dilate t x)) = (τ i).solar (dilate t y)
  gen_old (i) {A} (f : (R.generic.pull R.bs.inclR) A) :
    (gen i).has (P.e i f) (S.generic.act
      ((L.inclR.seq F).bridge _ over (RowFun.grade_unique_bdl ..) A).symm (m.generic f))
  request {s X c} (hx : P.cap s X c) :
    ∃ x : S.generic (F.row (L.sensorRow s)), S.rowCost x ≤ c ∧
      ∀ i, (gen i).has (X i) x

/-- Existence of a realization in an ambient extension, with good specializations
at measured places. No density hypothesis. Other designations/laws are immaterial
to the necessity proof. -/
def Feasible : Prop :=
  ∃ (S : Arith) (_ : Ambient S) (m : Map R S)
    (τ : ∀ i, Specialization (m.place (v i))) (_ : ∀ i, (τ i).Good),
    m.Strong ∧ Nonempty (P.Realization m τ)

/-- Existence with full trimmed extension (canonical specialization). -/
def FullFeasible : Prop :=
  ∃ (S : Arith) (_ : Full S) (m : Map R S), Trimmed S ∧
    m.Strong ∧ Nonempty (P.Realization m (fun i => (m.place (v i)).canSpec))
