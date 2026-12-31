module

public import OAI.NumberTheory.Langlands.ArtinLocal
public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArtin
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch
import OAI.NumberTheory.Langlands.Param.Sp

public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)

private lemma dual (v : Place F) :
    (artinLocal 1 χ v).dual = (χ.localComponent v).toParam := by
  rw [artinLocal,Param.comp_one,one_mul,Param.dual_dual]

lemma artinExponent_one [LocalReciprocity] [LocalRamificationLaw] (v : FinPlace F) :
    artinExponent 1 χ v = (χ.localComponent v.toPlace).conductor := by
  rw [← artinFamily_artin, artinFamily_finite, dual, ← Param.sp_zero]
  exact LocalChar.artin_sp_zero_toParam _ (LocalRamificationLaw.classGeom_upper _)

lemma artinEuler_one' [LocalReciprocity] [LocalRamificationLaw] [ParamFamily.EulerTheory] :
    artinEuler 1 χ = χ.euler := by
  apply EulerData.ext
  · funext v
    rw [artinEuler,ParamFamily.euler_roots,HeckeChar.euler_roots,artinFamily_finite,dual,
      ← Param.sp_zero,LocalChar.eulerRoots_sp_zero_toParam]
  · funext v
    rw [artinEuler,ParamFamily.euler_arch,HeckeChar.euler_arch,
      artinFamily_infinite,dual,LocalChar.shifts_toParam]
  · rw [artinEuler_conductor, HeckeChar.euler_conductor,HeckeChar.conductorNorm,Nat.cast_finprod']
    simp [artinExponent_one]

end OAI.NumberTheory.Langlands
