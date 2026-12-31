module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Samples
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Strip

/-!
# Paired sample relation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)

def width (w : Wide) : AI ((tLeft (t.T w.2)).seq a.F.toAF)
    (a.F.toAF.seq (tLeft (t'.T w.2))) where
  app := a.strip (.yes w.2)
  natural := a.strip_nat (.yes w.2)

def travels : (samples t).Hom ((samples t').pull a.F.toAF) :=
  RawPP.Hom.pi fun w =>
    ((a.width w).across a.h.exact).comp
      (RawPP.proj (fun v : Wide => (tLeft (t.T v.2)).pp.toRawPP) w)

variable [R.Coherent] [S.Coherent]

def pairedHits : i.pp.toRawPP.SpanRel (samples t) :=
  k.hits.both <| (l.hits.pull a.F.toAF).comap (a.e.across a.exact) a.travels

def paired : i.pp.Closed :=
  a.pairedHits.domain


theorem paired_def {X} (P : Sb (i X)) :
    a.paired.mem P ↔ a.Paired P := Iff.rfl
end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
