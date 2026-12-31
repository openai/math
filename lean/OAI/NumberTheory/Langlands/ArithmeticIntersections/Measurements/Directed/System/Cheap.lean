module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

namespace System

variable {R : Arith} [SlopeTensor R]
  {W : Set R.Place} [∀ v : W, v.val.Central] {N : Type}
  {p : System W N} {r : ℝ}

theorem Law.genCheap (h : p.Law r) : p.gen.Cheap := by
  intro q hq
  by_cases he : aid (tUnit (R.boundCat W)) = 0
  · rw [he, smul_zero, ← he, h.gen.unit]
  rw [← h.gen.toLaw.size_scalar 0 0]
  exact h.gen_zero h.gen.good_unit h.gen.good_unit _ (smul_ne_zero hq he)

theorem Core.agreeRat (h : p.Core r) (v : W) (w : p.world v)
    {L : Type} [Finite L] {F : Format (Book N) L} {s : L → ℝ} (hs : F.LocalSum s) (a : L → ℚ) :
    (p.loc v w).quoteRat F s a = p.gen.quoteRat F s a := by
  have he := h.agree v w (fun i => a i • aid _) hs
  unfold Price.quoteRat
  refine Eq.trans ?_ (he.trans ?_) <;> congr 1 <;> funext i <;>
    erw [AF.map_qsmul, AF.map_aid] <;> rfl

theorem Law.cheap (h : p.Law r) (v : W) (w : p.world v) : (p.loc v w).Cheap := by
  intro q hq
  exact (h.toCore.agreeRat v w (F := Format.triv) (.const 0)
    (fun _ : Unit => q)).trans (h.genCheap q hq)

end System

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
