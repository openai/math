module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Fair.FairBits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI

/-!
# Paper 1: Evaluation and pasting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {R : Arith}

/-- The Stone assertion is phrased via clopens: they give an open basis,
and are precisely the measurable events modulo null sets.
Finite pasting is phrased as binary pasting (generates all finite pasting). -/
structure Evaluation (v : R.Place) (Λ : Cardinal) : Prop where
  clopen {e} (he : NullMeasurableSet e v.law) :
    ∃! C, IsClopen C ∧ e =ᵐ[v.law] C
  basis {i} {u : Set v.Eval} (hu : u ∈ 𝓝 i) : ∃ C, IsClopen C ∧ i ∈ C ∧ C ⊆ u
  bits : ∃ b : Λ.ord.ToType → Set v.Eval, Fair v.law b
  paste : v.sections.Paste
  actual {A} (x : v.system A) :
    (∃ a : v.Lat A.bdl, a.pt = x) ↔ IsScalarBound 0 x
  exact_paste {A : Row R.B} (x y : v.Lat A.bdl)
      {e} [DecidablePred (· ∈ e)] (he : IsClopen e) :
    ∃ z : v.Lat A.bdl, ∀ i : v.Eval,
      i.pt z = if i ∈ e then i.pt x else i.pt y
  continuous (x : v.system 1) (hx : IsScalarBound 0 x) :
    Continuous (fun i => rk (v.sections.rep x i))
  scalar (i : v.Eval) : i.system.UnitScalar
  iso : Isometry (v.sections.unitVar scalar)
  surj : Function.Surjective (v.sections.unitVar scalar)
  order (x y) : x ≤ y ↔
    ⇑(v.sections.unitVar scalar x) ≤ᵐ[v.law] v.sections.unitVar scalar y
  tensor (x y : v.system 1) :
    v.sections.unitVar scalar (v.system.act (.oneMul _) (v.system.mul x y)) =
      v.sections.unitVar scalar x + v.sections.unitVar scalar y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
