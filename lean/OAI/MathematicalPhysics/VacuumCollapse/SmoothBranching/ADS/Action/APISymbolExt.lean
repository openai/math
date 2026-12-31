module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolHasMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomExtOp

/-!
# Homogeneous symbols of exterior derivatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix RM.Charge

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

class MonoExt : Prop where
  mono_connDiff₀ : Mono 1 connDiff₀Op (fun _ _ ζ => Complex.I • wedge₀ (Icon.cx ζ))
  mono_connDiff : Mono 1 connDiffOp (fun _ _ ζ => Complex.I • wedge₁ (Icon.cx ζ))
  mono_connDiff₂ : Mono 1 connDiff₂Op (fun _ _ ζ => Complex.I • wedge₂ (Icon.cx ζ))
  mono_highDiff₀ : Mono 1 highDiff₀Op (fun _ _ ζ => Complex.I • wedge₀ (Icon.cx ζ))
  mono_highDiff : Mono 1 highDiffOp (fun _ _ ζ => Complex.I • wedge₁ (Icon.cx ζ))
  mono_highDiff₂ : Mono 1 highDiff₂Op (fun _ _ ζ => Complex.I • wedge₂ (Icon.cx ζ))
  mono_connGrad : Mono 1 connGradOp (fun _ _ ζ => Complex.I • wedge₀ (Icon.cx ζ))

namespace MonoExt
attribute [charge_rule]
  mono_connDiff₀
  mono_connDiff
  mono_connDiff₂
  mono_highDiff₀
  mono_highDiff
  mono_highDiff₂
  mono_connGrad
end MonoExt

namespace HasMono
variable [MonoExt]
@[charge_rule] lemma connDiff₀ : HasMono 1 connDiff₀Op := MonoExt.mono_connDiff₀.has
@[charge_rule] lemma connDiff : HasMono 1 connDiffOp := MonoExt.mono_connDiff.has
@[charge_rule] lemma connDiff₂ : HasMono 1 connDiff₂Op := MonoExt.mono_connDiff₂.has
@[charge_rule] lemma highDiff₀ : HasMono 1 highDiff₀Op := MonoExt.mono_highDiff₀.has
@[charge_rule] lemma highDiff : HasMono 1 highDiffOp := MonoExt.mono_highDiff.has
@[charge_rule] lemma highDiff₂ : HasMono 1 highDiff₂Op := MonoExt.mono_highDiff₂.has
@[charge_rule] lemma connGrad : HasMono 1 connGradOp := MonoExt.mono_connGrad.has
end HasMono

private lemma homog (I : Type) :
    FrameHomog 1 (fun _ ζ => Complex.I • wedge₀ (I := I) (Icon.cx ζ)) ∧
    FrameHomog 1 (fun _ ζ => Complex.I • wedge₁ (I := I) (Icon.cx ζ)) ∧
    FrameHomog 1 (fun _ ζ => Complex.I • wedge₂ (I := I) (Icon.cx ζ)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro _ ζ _ r hr <;>
    rw [Real.rpow_one, smul_comm r Complex.I] <;>
    ext <;>
    simp only [Matrix.smul_apply, wedge₂, wedge₁, wedge₀, of_apply, Icon.cx, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, mul_assoc, mul_sub, mul_neg]

theorem monoExtProof [MonoAPI] [ExtOpAPI] : MonoExt where
  mono_connDiff₀ :=
    Mono.of_principal first_connDiff₀.station.coherent first_connDiff₀.principal (homog _).1
  mono_connDiff :=
    Mono.of_principal first_connDiff.station.coherent first_connDiff.principal (homog _).2.1
  mono_connDiff₂ :=
    Mono.of_principal first_connDiff₂.station.coherent first_connDiff₂.principal (homog _).2.2
  mono_highDiff₀ :=
    Mono.of_principal first_highDiff₀.station.coherent first_highDiff₀.principal (homog _).1
  mono_highDiff :=
    Mono.of_principal first_highDiff.station.coherent first_highDiff.principal (homog _).2.1
  mono_highDiff₂ :=
    Mono.of_principal first_highDiff₂.station.coherent first_highDiff₂.principal (homog _).2.2
  mono_connGrad :=
    Mono.of_principal first_connGrad.station.coherent first_connGrad.principal (homog _).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.monoExtProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
