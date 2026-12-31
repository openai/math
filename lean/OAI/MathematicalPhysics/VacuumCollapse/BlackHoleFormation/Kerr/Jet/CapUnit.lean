module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.CapChange
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelGap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelScale

/-! # Multiplication by a unit preserves price caps -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

variable {z : Zone} {ι : Type*}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : ∀ [UIdx], z.Loc} {Z : ι → Jet z (V 4)}
  {k : ℕ} {b : Bool} {s : Hy ℝ} {f : Jet z E} {r : Jet z ℝ}

variable {g : Jet z F}

lemma Cap.bilin_unit (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Cap Z x k false f 1) (hg : Cap Z x k b g s) :
    Cap Z x k b (Jet.bilin B f g) s := by
  simpa only [Bool.false_or, one_mul] using hf.bilin B hg

lemma Cap.ap_unit {L : Jet z (E →L[ℝ] F)}
    (hL : Cap Z x k false L 1) (hf : Cap Z x k b f s) :
    Cap Z x k b (L.ap f) s := by
  simpa only [Bool.false_or, one_mul] using hL.ap hf

theorem Cap.pow_unit (h : Cap Z x k false r 1) (n : ℕ) :
    Cap Z x k false (r^n) 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Cap.const (Bound.const ‖(1:ℝ)‖)
  | succ n ih =>
    rw [pow_succ]
    exact ih.smul_unit h

theorem Ds_smul_principal (l : List ι) (hr : Cap Z x l.length false r 1)
    (hf : Cap Z x (l.length-1) b f s) :
    ‖Ds Z l (r • f) x - r x • Ds Z l f x‖ ≲{b} s :=
  Ds_bilin_principal (.lsmul ℝ ℝ) l fun p q _ _ ↦
    Rel.mul_unit (hr p (by omega)) (hf q (by omega))

theorem Cap.cancel_smul (hu : 1 ≲ r x) (hr : Cap Z x k false r 1)
    (hf : Cap Z x k b (r • f) s) : Cap Z x k b f s := by
  induction k with
  | zero => exact cap_zero_iff.mpr (Rel.cancel_smul hu hf.val)
  | succ k ih =>
    have low := ih (hr.mono (by omega)) (hf.mono (by omega))
    intro l hl
    exact Rel.cancel_smul hu (Rel.of_gap
      (Ds_smul_principal l (hr.mono hl) (low.mono (by omega))).gap_symm (hf l hl))

theorem cap_smul_iff (hu : 1 ≲ r x) (hr : Cap Z x k false r 1) :
    Cap Z x k b (r • f) s ↔ Cap Z x k b f s :=
  ⟨Cap.cancel_smul hu hr, hr.smul_unit⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
