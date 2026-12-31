module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Release
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrintProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Portable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.DigitScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState

/-! # Back-lighting the joint Jensen readings in BX -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Digit Arith

variable [HaveSun] [API] [Meters.LightsAPI] [HaveGroupingKit]
    [EvalRank] [EvalExtreme] [LMS.DichotomyAPI.{0}]

theorem Edition.Valid.release {B : Base} [B.Valid]
    {T : PlaceTower} {C : GField → ℝ} {u : Basis} {P : Edition B T C u}
    (hP : P.Valid) (d : ∀ o, (P.ordinary o).Plus)
    (c : LMS.ConvolutionAPI.{0}) : P.Release := by
  have hp := hP.physical.portable
  have le : P.physical.system.marking ≤ P.jury :=
    P.physical.portable_marking_le.trans (le_sup_right.trans le_sup_left)
  refine ⟨hP,d,hp,?_,hp.printedMoves le⟩
  intro o
  have le' : (P.ordinary o).marking ≤ P.jury :=
    (le_iSup (fun o => (P.ordinary o).marking) o).trans le_sup_right
  refine (hP.ordinary o).printedMoves_aux le' ?_
  intro p S V hv D _ U hU
  obtain ⟨e⟩ : Nonempty (B.prime p).Eval := inferInstance
  have l := hp.lights (hP.joint.mono le p) e e.pure ((c _).mpr e.pure) hv
  have r := o.val.digitFiniteRate D.obj.lab
  exact ⟨Meters.LightsAPI.quiet l hv.isOpen hv.sub r hU,
    Meters.LightsAPI.still l hv.isOpen hv.sub r⟩

theorem TheoryPlus.publication (h : TheoryPlus)
    (c : LMS.ConvolutionAPI.{0}) : Publication := by
  obtain ⟨C,hC,b⟩ := h.editions
  refine ⟨C,hC,?_⟩
  intro B _ T u
  obtain ⟨P,hP,d⟩ := b B T u
  exact ⟨P,hP.release d c⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
