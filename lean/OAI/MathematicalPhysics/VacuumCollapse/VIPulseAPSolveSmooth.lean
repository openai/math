module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth

/-! # Regularity of the AP law -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

noncomputable section
namespace BlackHoleFormation.Pulse.AP

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public section
open scoped Reg

ap_rules ap_Zw [State, ℝ] : State.Zw if (fun s w => State.det s w ≠ 0) where n z := by
  intro h
  unfold State.Zw
  ap_reg
  exact h

ap_rules ap_Yw [State, ℝ, ℝ] : State.Yw if State.Good where n z := by
  intro h
  unfold State.Yw
  ap_reg
  · exact h.2.ne'
  · exact Complex.ofReal_ne_zero.mpr h.1.ne'

ap_rules ap_speed [State, ℝ, ℝ] : State.speed if State.Good where n z := by
  intro h
  unfold State.speed
  ap_reg
  · exact h
  · exact h.2.ne'

lemma State.continuousAt_speed {s : State} {w l : ℝ} (hg : s.Good w l) :
    ContinuousAt (fun x : State × ℝ × ℝ => x.1.speed x.2.1 x.2.2) (s, w, l) :=
  (ap_speed_tuple ∞ (s, w, l) hg).continuousAt

ap_rules ap_symBlock [ℝ, ℝ, ℂ] : State.symBlock where n z :=
  State.cd_symBlock.contDiffAt

ap_rules ap_conRad [State, ℝ, ℝ] : State.conRad if State.Good where n z := by
  intro h
  unfold State.conRad
  ap_reg
  · exact h
  · exact h.2.ne'

ap_rules ap_lower [State, ℝ, ℝ] : State.lower if State.Good where n z := by
  intro h
  unfold State.lower
  ap_reg
  · exact h.2.ne'
  · exact h

ap_rules ap_symbol [State, ℝ, ℝ, Row] : State.symbol
    if (fun s w l _ => State.Good s w l) where n z := by
  intro h
  unfold State.symbol
  ap_reg
  · exact h
  · exact h.2.ne'

ap_rules ap_coLeg [ℝ] (i : Fin 4) : (fun e => coLeg e i) where n z := by
  unfold coLeg covector
  ap_reg

open AP.Extensions

lemma apLaw_sound : apLaw.Sound where
  op := isOpen_iff_mem_nhds.mpr fun _ hz =>
    State.Good.eventually hz continuousAt_snd continuousAt_fst.snd.fst
      continuousAt_fst.snd.snd
  cd_A i _ hz := (contDiffAt_snd.ap_symbol contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
    (contDiffAt_fst.fst.ap_coLeg i) hz).contDiffWithinAt
  cd_F _ hz := (contDiffAt_snd.ap_lower contDiffAt_fst.snd.fst
    contDiffAt_fst.snd.snd hz).contDiffWithinAt
  energy := State.isEnergy
  sym _ _ _ := State.symBlock_sym _ _ _

end
end BlackHoleFormation.Pulse.AP

end

end OAI.MathematicalPhysics.VacuumCollapse
