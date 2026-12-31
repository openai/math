module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor

/-!
# Coefficients in the local calculus vs arc coefficients
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom] {E : Type} [Field E] [Algebra K E] [Prices E] [Arcs E]

theorem coeff_zoom (n : ℕ) (f : K → E) :
    coeff n f 0 = coeffZ f n := by
  have h : dot^[n] f = fun x => iterZ n f x (fun _ => 1) := by
    induction n with
    | zero => ext; simp
    | succ n ih =>
      funext x
      rw [Function.iterate_succ_apply', ih, dot_zoom, iterZ_succ]
  rw [coeff, coeffZ, h, Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]

variable [ArcTheory] [Cart E] {α β : Type} [Finite α] [Finite β]

theorem coeffV_zoom {f : K → α → E} (h : HolAt f 0) (n : ℕ) :
    coeffV n f 0 = coeffZ f n := by
  funext i
  exact (coeff_zoom ..).trans (h.coeffZ_linear (LinearMap.proj i) n)

theorem coeffM_zoom {f : K → Matrix α β E} (h : HolAt f 0) (n : ℕ) :
    coeffM n f 0 = coeffZ f n := by
  ext i j
  let l : Matrix α β E →ₗ[K] E := ⟨⟨(· i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (coeff_zoom ..).trans (h.coeffZ_linear l n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
