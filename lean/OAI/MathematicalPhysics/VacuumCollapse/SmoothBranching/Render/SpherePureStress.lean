module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Physical vacuum and the gravity residual

At a nonzero point the pure gravity residual `grav` is obtained from
the Einstein tensor by raising to a density and multiplying by the
square of the cylindrical radius. Its zeros give the physical
vacuum equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false
@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [GeometryAPI] {g : Tensor} {x : V 4} {α : ℝ} {p : ℕ}

theorem grav_einstein (hx : x ≠ 0) (hd : (met g x).det ≠ 0)
    (hc : ContDiffAt ℝ 2 g x) :
    grav g x = rad x ^ 2 • (raise (g x) *ᵥ ten (Coord.einstein (met g) x)) := by
  rw [grav_physical hx, ein_einstein hc hd, zero_smul, add_zero]
  rfl

theorem grav_eq_zero_iff (hx : x ≠ 0) (hd : (met g x).det ≠ 0)
    (hc : ContDiffAt ℝ 2 g x) :
    grav g x = 0 ↔ Coord.ricci (met g) x = 0 := by
  have hr : rad x ^ 2 ≠ 0 := pow_ne_zero _ (rad_eq_zero.not.mpr hx)
  rw [grav_physical hx, smul_eq_zero, or_iff_right hr, ein_zero hc hd, zero_smul]
  rfl

theorem vac_iff (hg : Good g) (hc : IsCd 2 g) :
    Vac α g ↔ ∀ x ∈ region α, Coord.ricci (met g) x = 0 :=
  forall_congr' fun _ => forall_congr' fun hx =>
    grav_eq_zero_iff hx.1 (det_ne_of_good hg hx.1) (hc.contDiffAt hx.1)

theorem Vac.ricci (h : Vac α g) (hg : Good g) (hc : IsCd 2 g) (hx : x ∈ region α) :
    Coord.ricci (met g) x = 0 :=
  (vac_iff hg hc).mp h x hx

theorem Vac.einstein (h : Vac α g) (hg : Good g) (hc : IsCd 2 g) (hx : x ∈ region α) :
    Coord.einstein (met g) x = 0 := by
  simp [Coord.einstein, Coord.scalar, h.ricci hg hc hx]

omit [GeometryAPI] in
private theorem cd_two (h : Reg α p g) : IsCd 2 g :=
  h.cd.of_le (by
    have hc : 2 ≤ coreLevel := by rw [coreLevel_eq, baseLevel_eq]; omega
    exact_mod_cast hc)

theorem Reg.ricci (h : Reg α p g) (hx : x ∈ region α) :
    Coord.ricci (met g) x = 0 :=
  h.vac.ricci h.good (cd_two h) hx

theorem Reg.einstein (h : Reg α p g) (hx : x ∈ region α) :
    Coord.einstein (met g) x = 0 :=
  h.vac.einstein h.good (cd_two h) hx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
