module

public import OAI.NumberTheory.Langlands.AF.ShadowSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.LineMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-! PP description of shadows of negative line expressions -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr

open scoped Ac

variable {ι : Type} {C : Ac.{0}} {R : Arith} (F : AF C R.B)
    {l : ι → R.UnitForm} {X : C}

public theorem eval_le (e : LineExpr ι X) (h : ∀ i, l i ≤ 0) :
    e.eval F l ≤ (F.bundle X).form :=
  (show e.eval F l ≤ e.eval F 0 from e.eval_mono F h).trans (e.eval_zero F).le

public theorem shadow_mem (e : LineExpr ι X)
    {J : Set R.UnitForm} (hJ : MinusClosed J) (h : ∀ i, l i ∈ J)
    (U : (F.seq R.obj).pp.Closed)
    (line : ∀ (X : C), ∀ c ∈ J,
      U.mem (X := X) ((F.bundle X).shadow (c +ᵥ (F.bundle X).form))) :
    U.mem (X := X) ((F.bundle X).shadow (e.eval F l)) := by
  have le {X : C} (d : LineExpr ι X) {c : R.UnitForm} (hc : c ∈ J) :
      c +ᵥ d.eval F l ≤ (F.bundle X).form := by
    simpa only [zero_vadd] using Form.vadd_mono (hJ.nonpos hc)
      (d.eval_le F (fun i => hJ.nonpos (h i)))
  suffices ∀ c ∈ J, U.mem (X := X) ((F.bundle X).shadow (c +ᵥ e.eval F l)) by
    simpa only [zero_vadd] using this 0 hJ.zero_mem
  induction e with
  | wire X => intro c hc; rw [eval]; exact line X c hc
  | shift i _ ih =>
    intro c hc
    rw [eval, ← add_vadd]
    exact ih _ (hJ.add_mem hc (h i))
  | bip e d he hd =>
    intro c hc
    rw [eval, AF.bipForm, ← Form.vadd_reframe, Form.vadd_bip, ← AF.bipForm,
      F.shadow_bipForm (le e hc) (le d hc)]
    exact U.inf (U.pre bip.fst (he c hc)) (U.pre bip.snd (hd c hc))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr
