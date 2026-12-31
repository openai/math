module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.FilmLink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Cohomology compiler: compatible choices for all adequate chart inputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith} {i : TFun H R.C} {t : CohomTape H}

structure Edition (k : Film i t) where
  c : Cohom i t
  good : c.Good Set.univ
  rr : c.RR
  koszul {p q} : p ≠ q → c.Koszul p q
  still [LengthComplete H] {w} (hw : 0 < w) {A} (S : Sb (i A)) :
    k.still hw S ≤ c.cut hw S

class Studio where
  edit {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
    {R : Arith} {i : TFun H R.C} {t : CohomTape H}
    (k : Film i t) [R.Coherent] [k.Ready] : k.Edition
  compare {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
    {R : Arith} {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    [R.Coherent] [k.Ready] [S.Coherent] [l.Ready] (a : k.Link l) :
    a.Matched → Nonempty ((edit k).c.Comparison (edit l).c a.F a.h a.G a.e a.τ Set.univ)

export Studio (edit)
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
