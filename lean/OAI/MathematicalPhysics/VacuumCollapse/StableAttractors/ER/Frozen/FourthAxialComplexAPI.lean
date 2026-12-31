module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest

-- internal

/-!
# Complex readings: agreement on taking real components
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen

set_option autoImplicit false

noncomputable section

open ComplexTest -- internal

public section
open scoped PolyRel.Tactic

/-- Real components commute with the constraint reading. -/
theorem linCℂ_real (s : Frozen) (g : TenF) (P : ℂ →L[ℝ] ℝ)
    {h : X 4 → Ten ℂ} {x} (hx : DifferentiableAt ℝ h x) (i) :
    P (s.linCℂ g h x i) = s.linC g (fun y a => P (h y a)) x i := /-impl-/ by
  have ofReal (x : ℝ) : (rel P).rel 0 (fun _ => x) x := rfl
  change (rel P).rel 1 (fun _ => s.linCℂ g h x i) (s.linC g (fun y => lift P (h y)) x i)
  rw [linCℂ, linC_eq_linCT, grad4_map P hx]
  unfold Raw.linCT
  polyrel <;> rfl

/-- Real components commute with the gauge operator. -/
theorem Jℂ_real (s : Frozen) (g : TenF) (P : ℂ →L[ℝ] ℝ)
    {v : X 4 → Four ℂ} {x} (hx : DifferentiableAt ℝ v x) (i) :
    P (s.Jℂ g v x i) = s.J g (fun y a => P (v y a)) x i := /-impl-/ by
  have ofReal (x : ℝ) : (rel P).rel 0 (fun _ => x) x := rfl
  change (rel P).rel 1 (fun _ => s.Jℂ g v x i) (s.J g (fun y => lift P (v y)) x i)
  rw [Jℂ, J, grad4_map P hx]
  polyrel <;> rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen
