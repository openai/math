module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Axis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.World
public import OAI.NumberTheory.Langlands.Tensor.Format.Symmetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.Analysis.Langlands.WithBotToEReal
public import OAI.NumberTheory.Langlands.ERealDefs

/-!
# Arithmetic directed prices

Paper 1, `measurements:D:prices` and `measurements:D:rules`.
Also companion calibration law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Analysis.Langlands

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

variable {R : Arith} {W : Set R.Place}

section Rendering

/-- Specialization at a place. -/
def atPlace (v : W) [v.val.Central] {X Y : R.boundCat W} (f : Mor X Y) :
    @Mor v.val.L X Y :=
  Rendering.showArrow v.val.atL X Y f.1

end Rendering

section Data

variable [SlopeTensor R]

/-- Prices, generic and at places in W, with sites on book N. -/
structure System (W : Set R.Place) [∀ v : W, v.val.Central] (N : Type) where
  world (v : W) : World v.val
  gen : Price (R.boundCat W) (RayStar N)
  loc (v : W) : world v → Price v.val.L (RayStar N)

end Data

/-- Times and coordinates of configuration (without scores). -/
abbrev Config.layout {P Q S L : Type} (x : Config P Q S L) :=
  (x.tin, x.tout, x.coord)

namespace Tour

variable {ι : Type} [Fintype ι] (t : Tour W ι)

/-- Degree outside the measured places after splitting off given coefficients. -/
def outside (D : R.Twist) (b : ι → ℝ) :=
  D.deg - ∑ i, t.wt i * b i

/-- Budget with measured coefficients. -/
structure Budget {X Y : R.boundCat W} (f : Mor X Y) (D : R.Twist) (b : ι → ℝ) : Prop where
  pays : Bundle.Budget X Y f.1 D
  bounded : ∃ E, 0 ≤ E ∧ D ≤ E
  split : ∀ i, D.Split (t.spot i).val (b i)

variable [SlopeTensor R] [∀ v : W, v.val.Central]

/-- Admissibility for the product formula. Layouts (in common apartments)
must match in weighted average. Scores pay adjusted outside cost in average.
No run condition needed in the bonus term when absent.
-/
structure Accepts (r : ℝ) (A B : Ports (R.boundCat W)) {S L : Type}
    (F : Format S L) (f : L → Mor A.obj B.obj)
    (z y : Config A.pos B.pos S L) (x : ι → Config A.pos B.pos S L)
    (D : L → R.Twist) (b : L → ι → ℝ) (c : ℝ) : Prop where
  source : A.Good Bundle.BoundedSlopes
  target : B.Good Bundle.BoundedSlopes
  layout : t.total • z.layout = t.bonus • y.layout + ∑ i, t.wt i • (x i).layout
  zscores : F.LocalSum z.score
  yscores : F.LocalSum y.score
  xscores (i) : F.LocalSum (x i).score
  zruns : z.Runs A B f
  yruns : 0 < t.bonus → y.Runs A B f
  xruns (i) : Config.Runs (C := (t.spot i).val.L) A B
    (fun l => atPlace (t.spot i) (f l)) (x i)
  symmetric : F.Symmetric D
  budget (l) : t.Budget (f l) (D l) (b l)
  pays (l) : t.total * z.score l + r * t.outside (D l) (b l) ≤
    t.bonus * y.score l + (∑ i, t.wt i * (x i).score l) + c

end Tour

namespace Price

variable {C : Ac.{0}} [Tensor C] {N : Type}

structure Homogeneous (p : Price C (RayStar N)) (good : C → Prop) : Prop where
  eq : ∀ {A B} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
    Allowed good A B F s f → ∀ r : ℝ≥0, 0 < r →
    p.val (A.scale r) (B.scale r) (F.map (Book.dilate r)) (fun i => r * s i) f =
      (↑(r : ℝ) : WithBot ℝ) * p.val A B F s f

structure Colorless (p : Price C (RayStar N)) (good : C → Prop) : Prop where
  eq : ∀ {A B} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
    Allowed good A B F s f →
    p.val (A.paint 0) (B.paint 0) F s f = p.val A B F s f

/-- Bounded above and lsc (using extended-real version of prices). -/
structure Regular {Ω : Type} [TopologicalSpace Ω] (p : Ω → Price C (RayStar N))
    (good : C → Prop) : Prop where
  bounded : ∀ {A B} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
    Allowed good A B F s f → ∃ c : ℝ, ∀ w, (p w).val A B F s f ≤ ↑c
  lsc : ∀ {A B} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
    Allowed good A B F s f →
    LowerSemicontinuous (fun w => wExtend ((p w).val A B F s f))

end Price

namespace System

variable [SlopeTensor R] [∀ v : W, v.val.Central] {N : Type} (p : System W N)

/-- Expectation at a measured place, with specialization. -/
def expected (v : W) (A B : Ports (R.boundCat W)) {S L : Type} [Finite L]
    (F : Format S L) (a : S → Apt N) (f : L → Mor A.obj B.obj) (x : Config A.pos B.pos S L) :
    EReal :=
  eIntegral (p.world v).law (fun w =>
    wExtend ((p.loc v w).placed A B F a (fun l => atPlace v (f l)) x))

/-- Laws at multiplier r. -/
structure Core (r : ℝ) : Prop where
  pos : 0 < r
  gen : p.gen.BookLaw Bundle.BoundedSlopes
  loc : ∀ v w, (p.loc v w).BookLaw Bundle.BoundedSlopes
  homogeneous : p.gen.Homogeneous Bundle.BoundedSlopes
  colorless : ∀ v w, (p.loc v w).Colorless Bundle.BoundedSlopes
  regular : ∀ v, Price.Regular (p.loc v) Bundle.BoundedSlopes
  width : ∀ v w, (p.loc v w).width = p.gen.width

  /-- Agreement for scalar tensors with integral entries. -/
  agree : ∀ v w {L : Type} [Finite L] {F : Format (Book N) L} {s : L → ℝ}
    (f : L → Mor (tUnit R.B) (tUnit R.B)), F.LocalSum s →
    (p.loc v w).val .one .one F s (fun i => v.val.atL.map (f i)) =
      p.gen.val .one .one F s (fun i => (R.bound W).incl.map (f i))

  /-- Domination for specialized integral entries at a place. -/
  dom : ∀ (v : W) w {A B : Ports (R.boundCat W)} {L : Type} [Finite L]
    {F : Format (Book N) L} {s f},
    Allowed (C := R.boundCat W) Bundle.BoundedSlopes A B F s f →
    (∀ l, v.val.HasBound (atPlace v (f l)) 0) →
    (p.loc v w).val A B F s (fun l => atPlace v (f l)) ≤
      p.gen.val (A.paint 0) (B.paint 0) F s f

  /-- Product formula; see Tour.Accepts for hypotheses. -/
  pf : ∀ {ι : Type} [Fintype ι] {t : Tour W ι} {A B : Ports (R.boundCat W)}
    {S L : Type} [Finite L] {F : Format S L} {f z y x D b c},
    t.Accepts r A B F f z y x D b c → ∀ a : S → Apt N,
    ↑t.total * wExtend (p.gen.placed (A.paint t.color) (B.paint t.color) F a f z) ≤
      ↑t.bonus * wExtend (p.gen.placed (A.paint 0) (B.paint 0) F a f y) +
      (∑ i, ↑(t.wt i) * p.expected (t.spot i) A B F a f (x i)) + ↑c

/-- Also some immediate calibrations. For full pair formulas see the companion file. -/
structure Law (r : ℝ) : Prop extends p.Core r where
  gen_zero : ∀ {X Y : R.boundCat W}, Bundle.BoundedSlopes X → Bundle.BoundedSlopes Y →
    ∀ f : Mor X Y, f ≠ 0 → p.gen.size 0 0 f = 0
  palette : ∀ {X : R.boundCat W} {a b : ℝ}, Bundle.SlopesIn X a b →
    ∀ c d : ℝ≥0, p.gen.size c d (aid X) ≤
      ↑(r * max (((c : ℝ) - d) * a) (((c : ℝ) - d) * b))
  size_le : ∀ (v : W) w {X Y : v.val.L}, Bundle.BoundedSlopes X → Bundle.BoundedSlopes Y →
    ∀ {f : Mor X Y} {a : ℝ}, v.val.HasBound f a →
    ∀ c d, (p.loc v w).size c d f ≤ ↑(r * a)
  wire : ∀ (v : W) w {X : v.val.L}, Bundle.BoundedSlopes X → 0 < Bundle.rank X →
    ∀ {s t : ℝ}, s ≤ t →
    ∀ c d, (p.loc v w).cost (.leaf X s c) (.leaf X t d) (aid X) =
      ↑((t-s) * Real.log (Bundle.rank X))
  seeks : ∀ (v : W) (w : p.world v) (a : Mor (tUnit v.val.L) (tUnit v.val.L))
      (f : Mor (v.val.formal R.unit) (v.val.formal R.unit)),
    v.val.bounded.map a = (bd _).map f →
    0 < ((p.world v).eval w).length.rk ((win 1).map f) →
    (p.loc v w).scalar a ≠ ⊥

end System

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
