module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardPeel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PeelValid
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridTensorLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentPullTensor
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Validity of tensor boards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]
variable {β : Type} {D : Ac.{0}} [Abel D]

theorem Board.DyeInc.map {b : Board C α P V} (hb : b.DyeInc)
    (F : AF C D) (he : F.Exact) : (b.map F he).DyeInc := by
  intro k p q h
  funext l
  change _ = F.columns (b.dye k p l)
  rw [← hb k h]
  have e := (F.carries_map (b.grid.inc h)).colVia_pull he (b.lane k l q)
  rw [F.colVia_refl, F.colVia_refl] at e
  exact e.symm

variable [Module ℝ P] [Poles P]

theorem Grid.Rect.map {g : Grid C (α → P)} [Measured C] [Measured D] (hg : g.Rect)
    (F : AF C D) (hf : F.Scales 1) : (g.map F hf.exact).Rect where
  meet := hg.meet.map _ _
  length p := (hf.len_eq _).trans (hg.length p)

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable [Scalar C] [Measured C] [Tensor C] [TensorMeasured C]

namespace Panel

open CategoryTheory.Langlands

variable (s : Shape) (e : s.pos ≃ α) (m : α → Panel C P V)
  {h : V → ℝ} (hm : ∀ i, (m i).Valid h)

include hm

theorem board_rect : (board s e m).grid.Rect where
  meet := Grid.tensor_meet s e _ fun i => (hm i).meet
  length := Grid.len_tensor_obj s e _ fun i => (hm i).size

theorem board_dyeInc : (board s e m).DyeInc := by
  intro k p q hp
  have he : (fun i => (m i).ink (p i)) =
      fun i => ((m i).ink (q i)).pull ((m i).grid.inc (hp i)) :=
    funext fun i => ((hm i).inc (hp i)).symm
  change _ = pigment s e (fun i => (m i).ink (p i)) k
  rw [he, pigment_pull _ _ _ (fun i => (m i).grid.monic _)]
  rfl

variable [TensorScalar C]

theorem board_valid : (board s e m).Valid h :=
  have : Finite α := Finite.of_equiv _ e
  (board_peel s e m).valid hm (board_rect s e m hm) (board_dyeInc s e m hm)

theorem left_valid {T : C} (ht : len C T = 1) :
    ((board s e m).left T).Valid h := by
  have : Finite α := Finite.of_equiv _ e
  exact ((board_peel s e m).left T).valid hm
    ((board_rect s e m hm).map _ (ht ▸ tLeft_scales T))
    ((board_dyeInc s e m hm).map _ _)

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
