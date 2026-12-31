module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI

/-!
# Principal part for the capped linear operator
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {X : Indices}

variable {paint : Paint}

theorem SoundSys.lin_lead [Later] [QTAPI] [paint.Law] {s : Hy (Sys I X)}
    (h : SoundSys paint s) (t : Hy ℝ) :
    Lead paint sharp 1 (s.lin N t)
      (fun z => lpLowSym (N ^ 2) z.2 ^ 2 • homCut (s.G t 0) z) := by
  classical
  have j := Lead.of_leading (P := paint) (Leading.lpLow (n := 3) (I := I) sharp_cap_lb)
  unfold Sys.lin
  refine ((j.comp ((h.lead t).comp j)).cong_order (by norm_num)).congr_sym ?_
  apply Ev.of_forall
  intro
  funext z
  simp only [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, pow_two]

theorem Good.sound [Later] [QTAPI] {s : Hy (Sys I X)} (h : Good s) : SoundSys .std s where
  toModes := h.modes
  tree := h.G.freeze 0
  lead t := .of_leading (h.H.leading t)

omit [Freq] in
theorem SlotGood.sound {S : Hy (Slot I J)} {m : ℝ} (h : SlotGood m S) : SoundSlot .std m S :=
  ⟨h.weak, fun t => .of_leading (h.leading t)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
