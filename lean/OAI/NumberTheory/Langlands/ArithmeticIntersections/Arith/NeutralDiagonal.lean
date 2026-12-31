module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral
import OAI.NumberTheory.Langlands.Transverse.Seq.EchoSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral

/-!
# Echo from neutral return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter Topology

theorem echo_of_diagNRet [LimitsAPI] [DiagonalAPI] (R : Arith)
    [Full R] [Trimmed R] [DiagNRet R] :
    Nonempty (Transverse.Echo (len R.N)) := by
  obtain ⟨S,L,s,l,_,_,_⟩ := LimitsAPI.trim UFrame.omega (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  refine Transverse.Seq.nonempty_echo l.pass.neutralT d.neutralTI (DiagNRet.ret d) ?_ ?_
  · intro X hX
    exact tendsto_nhds_unique (l.pass.tendsto_len_neutral X)
      (tendsto_const_nhds.congr fun n => (hX n).symm)
  · intro X Y f g h
    apply S.faithful_nObj
    change S.nObj.map (l.pass.neutralAF.map _) = S.nObj.map (l.pass.neutralAF.map _)
    rw [← Passage.mor_neutral, ← Passage.mor_neutral]
    exact Bridge.mor_congr _ _ (h.filter_mono UFrame.omega_le_atTop)

theorem neutralEchoAPI_of_limits [LimitsAPI] [DiagonalAPI] : NeutralEchoAPI where
  of_ret _ _ _ := ⟨fun d => (DiagRet.ret d).neutral d.strong⟩
  echo R _ _ _ := echo_of_diagNRet R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
