module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearPull
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp

/-! Linearity and composition of strong maps. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {U W V : Coh} [U.Strict] [W.Strict] [V.Strict]
variable {K : Type*} [Field K] [U.Linear K] [W.Linear K] [V.Linear K]
variable (F : W.Strong V) (P : U.Strong W)

instance : (id W).Linear K := by rw [id_toMap]; infer_instance

instance [F.Linear K] [P.Linear K] : (F.comp P).Linear K := by
  rw [comp_toMap]
  infer_instance

theorem linear_comp_iff_left [P.Linear K] :
    (F.comp P).Linear K ↔ F.Linear K :=
  F.toMap.linear_comp_iff_left P.toMap

theorem linear_comp_iff_right [F.Linear K] :
    (F.comp P).Linear K ↔ P.Linear K :=
  F.toMap.linear_comp_iff_right P.toMap

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
