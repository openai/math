module

public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
import OAI.NumberTheory.Langlands.LocalRam
import OAI.NumberTheory.Langlands.Inflate

/-!
# Euler families: projection compatibility and genuine case
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace Prolong

variable {v : FinPlace F} (P : Prolong K ι v) (A : Param (LocalWeil v.Comp × SU2))

theorem proj_eulerRoots [FullLocalBasic K] :
    (A.comp (P.proj.prodMap (.id _))).eulerRoots = A.eulerRoots :=
  A.eulerRoots_comp_of_surjective _ P.compatible_proj P.proj_surjective

theorem proj_artin [FullLocalBasic K] [FullLocalRam K] :
    (A.comp (P.proj.prodMap (.id _))).artin = A.artin :=
  A.artin_comp_of_surjective _ P.compatible_proj P.proj_surjective P.map_ram_proj

end Prolong

namespace Param

variable [FullLocalBasic K] (E : Param (ZF K ι))

/-- Comparison with any actual family pulling back to the full family. -/
theorem fullEuler_eq_of_comp [FullLocalRam K] (A : ParamFamily.Actual F)
    (hd : A.dim = E.dim)
    (hf : ∀ v, (A.finite v).comp ((Prolong.std K ι v).proj.prodMap (.id _))
      = E.fullFamily.finite v)
    (hi : ∀ v, A.infinite v = E.fullFamily.infinite v) :
    E.fullEuler = A.euler := by
  change E.fullFamily.euler = _
  refine EulerData.ext ?_ ?_ ?_
  · funext v
    rw [ParamFamily.euler_roots, ParamFamily.euler_roots, ← hf]
    exact Prolong.proj_eulerRoots ..
  · funext v
    rw [ParamFamily.euler_arch, ParamFamily.euler_arch, hi]
  · have h v : (E.fullFamily.finite v).artin = (A.finite v).artin := by
      rw [← hf]
      exact Prolong.proj_artin ..
    change Real.exp _ = Real.exp _
    simp only [ParamFamily.logConductor,h,hd]
    rfl

variable [GenuineWeil K]

theorem comp_locFamily_finite (v : FinPlace F) :
    (E.locFamily.finite v).comp ((Prolong.std K ι v).proj.prodMap (.id _))
      = E.fullFamily.finite v := by
  ext ⟨w,u⟩
  exact congrArg E.char ((Prolong.std K ι v).genuineLocFin_proj w u)

theorem fullEuler_eq_locFamily [FullLocalRam K] :
    E.fullEuler = E.locFamily.euler :=
  E.fullEuler_eq_of_comp _ rfl E.comp_locFamily_finite (fun _ => rfl)

end Param
end OAI.NumberTheory.Langlands
