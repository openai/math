module
public import OAI.NumberTheory.HeckeWeil.EN.Determinant
public import OAI.NumberTheory.HeckeWeil.EN.ProveMap
public import OAI.NumberTheory.HeckeWeil.EN.ProveSystem

/-!
# Assemble IntegralAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma objects (G : Geo s) [EA G] (f : Value A B) : ObjResults G f where
  ind_pullObj hf := ind_pullObj hf
  gap_pullObj hf := gap_pullObj hf
  len_pullObj hf := len_pullObj hf

lemma integral [S.FullEA] (f : Value A B) : S.IntegralResults f where
  include_spec hf v X t _ := specialization S hf v X t
  determinant hf X V t ht := determinant S hf X V t ht

/-- IntegralAPI, including SysAPI and MapAPI. -/
theorem integralAPI : IntegralAPI where
  toMapAPI := mapAPI
  inst := sysResults
  obj G _ _ _ f := objects G f
  sys S _ _ _ f := integral S f

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
