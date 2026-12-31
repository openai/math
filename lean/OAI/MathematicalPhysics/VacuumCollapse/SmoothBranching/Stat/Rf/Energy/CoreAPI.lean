module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead

/-!
# Adjusting an input feeding the principal part
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

variable {I : Type} {X : Indices}

section

variable {s : Sys I X} {t : ℝ} {U : FOp 3 I X.U₀}

lemma Adjust.mulVec (h : Adjust s t U) (x : V 3) (b : X.Low) (u : FSeq 3 I) :
    s.c₀ t x b *ᵥ vsynth (U u) x = s.c₀ t x b *ᵥ vsynth (s.U₀.op t u) x := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with e|e
  · rw [vsynth_apply, vsynth_apply, e]
  · change s.c₀ t x b j i * _ = s.c₀ t x b j i * _
    rw [e, zero_mul, zero_mul]

lemma Adjust.vmul (h : Adjust s t U) (b : V 3 → X.Low) (u : FSeq 3 I) :
    vmulOp (fun x => s.c₀ t x (b x)) (U u) =
      vmulOp (fun x => s.c₀ t x (b x)) (s.U₀.op t u) := by
  let f := vmulOp (fun x => s.c₀ t x (b x))
  have g (j) : pr j (f (U u)) = pr j (f (s.U₀.op t u)) := by
    rw [pr_eq_sum_entry, pr_eq_sum_entry]
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with e | e
    · rw [e]
    · have z : entry f j i = 0 := by
        have q : (fun x => s.c₀ t x (b x) j i) = 0 := funext fun _ => e ..
        rw [entry_vmulOp, q, map_zero]
      rw [z]
      rfl
  funext p
  exact congrFun (g _) p.1

end

variable [Fintype I]

lemma of_good {s : Hy (Sys I X)} (g : Good s) : Core .std s where
  toCoat := g.coat
  R := g.R
  Rinv := g.Rinv
  D := g.D
  perturbed := g.perturbed
  leadU₀ t :=
    ⟨_, .of_forall (fun _ => Or.inl (fun _ => rfl)), .of_leading (g.U₀.leading t)⟩
  leadU₁ t := .of_leading (g.U₁.leading t)
  leadV₀ t := .of_leading (g.V₀.leading t)
  leadV₁ t := .of_leading (g.V₁.leading t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy
