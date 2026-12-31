module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
public import OAI.NumberTheory.Langlands.RawPP.SpanRel
public import OAI.NumberTheory.Langlands.CutsPi
public import OAI.NumberTheory.Langlands.TFunAcross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit

/-!
# Sample relation as closed predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}

abbrev samples (t : CohomTape H) :=
  RawPP.pi (fun w : Wide => (tLeft (t.T w.2)).pp.toRawPP)

variable (k : Film i t) [R.Coherent]

def hits : i.pp.toRawPP.SpanRel (samples t) where
  holds S v := k.Hit S v
  top {X} := by
    simpa using! k.hit_sub (⊤ : Sb X)
  bot {X} := by
    simpa using! k.hit_sub (⊥ : Sb X)
  sup h h' := (h.lattice h').1
  inf h h' := (h.lattice h').2
  map {_ _} f {_ _} h := h.push f
  pre {_ _} f {_ _} h := h.pull f

@[instance_reducible]
def seen : i.pp.Closed := k.hits.domain

theorem ready_of_seen (h : ∀ {X} (S : Sb (i X)), k.seen.mem S) : k.Ready where
  hit S := by
    obtain ⟨_,hs⟩ := h S
    exact Hit.still hs


end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
