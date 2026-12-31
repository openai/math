module

public import OAI.NumberTheory.Langlands.ArtinOne
public import OAI.NumberTheory.Langlands.GlobalReciprocity
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Character case of Artin
-/

public section

open NumberField
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands Langlands

variable [LocalReciprocity] [GlobalReciprocity] [LocalRamificationLaw] [ParamFamily.EulerTheory]
variable {F : Type} [Field F] [NumberField F]

open Langlands.LocalWeil Langlands.GlobalReciprocity

lemma artinEuler_ab (ψ : TopAb (AbsGal F) →ₜ* ℂˣ) (χ : HeckeChar F) :
    artinEuler (Param.lineUnit (ψ.comp (TopAb.mk _))) χ =
      HeckeChar.euler (ψ.comp (artGlobal F) * χ) := by
  let P := Param.lineUnit (ψ.comp (TopAb.mk _))
  let ξ : HeckeChar F := ψ.comp (artGlobal F)
  have e (v : Place F) : artinLocal P χ v = artinLocal 1 (ξ * χ) v := by
    ext w
    rw [artinLocal_char,artinLocal_char]
    have : ξ.localComponent v (classArith _ w) = ψ (TopAb.mk _ (v.loc.galMap (toGalois _ w))) :=
      congrArg ψ (artGlobal_single_classArith v v.loc rfl w)
    simp [P,this]
  have e' : artinFamily P χ = artinFamily 1 (ξ * χ) := by
    apply ParamFamily.ext
    · simp [artinFamily_dim,P]
    · funext v; simp only [artinFamily_finite,e]
    · funext v; simp only [artinFamily_infinite,e]
  change artinEuler P χ = HeckeChar.euler (ξ * χ)
  rw [← artinEuler_one', artinEuler, artinEuler, e']

lemma artinEuler_of_dim_one {P : Param (AbsGal F)} (hp : P.dim = 1)
    {χ : HeckeChar F} (hχ : χ.IsUnitary) :
    ∃ η : HeckeChar F, η.IsUnitary ∧ artinEuler P χ = η.euler := by
  let ψ := TopAb.lift P.detUnit
  have e : ψ.comp (TopAb.mk _) = P.detUnit :=
    DFunLike.ext _ _ fun _ ↦ TopAb.lift_mk ..
  have h := artinEuler_ab ψ χ
  rw [e, ← Param.eq_lineUnit_of_dim_eq_one hp] at h
  exact ⟨_, ContinuousMonoidHom.IsUnitary.mul (fun _ ↦ isUnitary_of_compact ψ _) hχ,h⟩

end OAI.NumberTheory.Langlands
