module
public import OAI.NumberTheory.HeckeWeil.EN.HNState
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProveGrade

/-!
# Assemble SysAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma sysResults : S.Results where
  arithmetic A := arithmetic S A
  hn_tensor := hn_tensor S
  hn_act := hn_act S
  val_emHN V := val_emHN S V
  hn_emit := hn_emit S
  good_mono := good_mono S
  aug_split_mono h h' := aug_split_mono S h h'

/-- SysAPI, including GradeAPI. -/
theorem sysAPI : SysAPI where
  toGradeAPI := gradeAPI
  inst := sysResults

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
