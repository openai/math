module

public import OAI.DifferentialTopology.PlaneRotations

/-! A tangent frame and orientation on the unit circle. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X E : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma TangentFrame.unique {x:X}{A:E→L[ℝ] Ambient X}
   {L M:Ambient X→L[ℝ] E}(v:TangentFrame x A L)(w:TangentFrame x A M) : L=M:=
 ContinuousLinearMap.ext fun u => by
    rw [←v.before, ←w.tangentProjection_eq, v.leftInverse]

def circleFrame (x:unitCircle): ℝ →L[ℝ] Ambient unitCircle:=differential circleParam
    (argumentLift 0 x)
def circleCoframe (x:unitCircle): Ambient unitCircle→L[ℝ] ℝ:=inverseDifferential circleParam
    (argumentLift 0 x)
lemma tangentFrame_circle (x : unitCircle) : TangentFrame x (circleFrame x) (circleCoframe x) :=
 by have p := (localDiffeoAt_circleParam (argumentLift 0 x)).emb; rw[circleParam_argumentLift] at p; exact p
@[simp] lemma circleFrame_circleParam (t : ℝ) : circleFrame (circleParam t) = differential circleParam t := ContinuousLinearMap.ext fun _ => by
 rw[circleFrame, smoothAt_circleParam.differentialRule, smoothAt_circleParam.differentialRule, circleParam_argumentLift]
@[simp] lemma circleCoframe_circleParam (t : ℝ) : circleCoframe (circleParam t) = inverseDifferential circleParam t := TangentFrame.unique
    (circleFrame_circleParam t ▸ tangentFrame_circle (circleParam t)) (localDiffeoAt_circleParam t).emb
lemma smoothAt_of_circleParam {f : unitCircle → X} (h :∀ t, SmoothAt (f ∘ circleParam) t)
    (x : unitCircle) : SmoothAt f x := by
 obtain ⟨t, rfl⟩ := circleParam_surj x
 obtain ⟨g, w⟩ := (localDiffeoAt_circleParam t).inverseGerms
 exact (w.inverseSmoothAt.thenComp (g := f ∘ circleParam) (by rw [w.leftInverse_apply]; exact h _)).congrOfEqOnNhd <|
    w.rightInverseNear.mono fun _ v => congrArg f v.symm

@[fun_prop] lemma smoothAt_circleFrame : ∀ x, SmoothAt circleFrame x :=
 smoothAt_of_circleParam <| by
   rw [comp_def]; simp_rw[circleFrame_circleParam]; exact fun t => (smoothAt_circleParam t).differential_smooth
@[fun_prop] lemma smoothAt_circleCoframe : ∀ x, SmoothAt circleCoframe x :=
 smoothAt_of_circleParam <| by
   rw [comp_def]; simp_rw[circleCoframe_circleParam]; exact fun t => (localDiffeoAt_circleParam t).smoothAt_inverseDifferential

def circleOrientation : Orientation unitCircle ℝ where
 frameSign := frameSign circleCoframe (fun _ => 1)
 transformationRule := fun a _ v => frameSign_comp (tangentFrame_circle _) _ a v
 localFrame x := ⟨_, _, (smoothAt_circleFrame x).continuousAt, (smoothAt_circleCoframe x).continuousAt,
    Eventually.of_forall fun _ => ⟨tangentFrame_circle _, by rw[frameSign_self (tangentFrame_circle _),
                                                       frameSign_self (tangentFrame_circle _)]⟩⟩

@[simp] lemma orientationSign_circleParam (x : ℝ) : orientationSign (.std _) circleOrientation circleParam x = 1 := by
 rw[orientationSign_read circleOrientation (localDiffeoAt_circleParam x), ←circleFrame_circleParam x]
 exact frameSign_self (tangentFrame_circle _) (fun _ => 1)

end DifferentialTopology

end

end

end OAI
