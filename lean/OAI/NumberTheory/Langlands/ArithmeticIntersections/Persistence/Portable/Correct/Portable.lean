module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Register
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.LampSignal
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Light from evaluated portable systems -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
open Arith Meters Digit

variable [HaveSun] [API] [EvalRank] {B : Base} [Full B.R] {T : PlaceTower}
    {P : Portable B T} {p : Nat.Primes}

theorem lights (hp : P.Correct) (hj : P.marking.JointAt p)
    (e : (B.prime p).Eval) (he : e.system.Pure)
    (hc : e.system.Convolution)
    {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
    (h : S.Domain V) : Lights S V := by
  intro r hr
  let w : PosReal := ⟨r,hr⟩
  let M := P.modelAt w e
  let X := P.states w p
  have hm : M.Valid w := (hp.digits w p).modelAt e
  let i := X.image e
  let N : PosModel p e.system :=
    ⟨fun D => P.row w D.lab,fun D U => i (M.read D U)⟩
  have hg := hj e h
  refine ⟨⟨B.R.B,e.system,he,hc,N,⟨hr.le,?_,?_,?_,?_⟩,
    _,?_,hg,?_⟩⟩
  · intro D _ U W hU hW
    rw [show N.read D = fun Y => i (M.read D Y) from rfl]
    rw [i.dist_sq,(hm.laws D).dSq hU.1 hW.1]
    exact one_mul _
  · intro D _
    exact (congrArg i.app ((hm.laws D).std)).trans (i.map_zero _)
  · intro D _ U _
    exact (LMS.centered_iff_rk ..).mp (i.centered (M.read D U))
  · intro D E _ _
    refine ⟨(P.regs.pull (PhysSG.slot w)).mulIso D.lab E.lab, fun U W hU hW => ?_⟩
    exact (congrArg i.app (hm.direct D E hU.1 hW.1)).trans (i.map_tens ..)
  · intro D _ rs hcost _
    apply hg.markOn
    have moves : MovesOn S V (PosModel.signal rs) := by
      refine ⟨(PosModel.signal_socket rs).presented,?_⟩
      obtain ⟨c,hc⟩ := hcost
      rw [funext hc]
      exact BLine.harmOn_const _
    have a := (hp.register w h moves).mem e
    simp_rw [hp.eval_read] at a
    exact a
  · intro D _ U W _ _
    rw [show N.read D = fun Y => i (M.read D Y) from rfl,i.dist_sq]
    rw [show ((1 : PosReal).val : ℝ) = 1 from rfl, one_mul]
    exact (hp.states w p).law e _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
