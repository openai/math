module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Core

/-!
# Principal energy data

Both copies of the order-zero input display the same top symbol.
But only the first, weighted one, must really have that principal part:
the coefficient into order-one output ignores the second copy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I : Type} [Fintype I] {Y : Mfd 3} [Pack Y] {X : Indices}

private lemma adjust (p : StageSetup Y I X) (t) :
    Energy.Adjust p.sys t
      (mmulOp (fun _ => repeatTwo) ∘ₗ p.base.U₀.op t) := by
  classical
  rintro ⟨_ | _, i⟩
  · left
    intro u
    rw [LinearMap.comp_apply, mmulOp_eq]
    funext k
    change pr (false,i) _ k = p.base.U₀.op t u (k,i)
    rw [pr_apply, block_apply]
    simp [diagOp_apply, pr_apply, repeatTwo]
  · right
    intro x b j
    change (p.base.c₀ t x b * pick (I := X.U₀) false) j (true,i) = 0
    simp [Matrix.mul_apply, pick]

omit [Fintype I] in
private lemma repeat_real : RealMatrix (repeatTwo (I := I)) := by
  intro i j
  rw [repeatTwo, Matrix.of_apply]
  split
  · exact map_one _
  · exact map_zero _

variable [FIO.API] [QTAPI] [DeliveryAPI]

lemma Valid.core {p : StageSetup Y I X} (hp : Valid p) :
    Energy.Core (paint Y .wide) p.sys where
  toCoat := hp.coat
  R := hp.R
  Rinv := hp.Rinv
  D := hp.D
  perturbed := ⟨1, .of_forall zero_lt_one, ⟨.refl _, .refl _⟩,
    .of_forall fun t b z _ => hp.perturbed_sys t b z⟩
  leadU₀ t := ⟨_, .of_forall (adjust p _),
    (((Layer.matrix repeat_real).comp hp.U₀.toLayer).cong_order (zero_add _)).sound.lead t⟩
  leadU₁ := hp.U₁.sound.lead
  leadV₀ := hp.V₀.sound.lead
  leadV₁ := hp.V₁.sound.lead

lemma Ready.core {s : Hy (Sys I X)} (h : Ready Y @s) :
    Energy.Core (paint Y .wide) s := by
  induction h with
  | intro p hp => exact hp.core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
