module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Chamber tubes for base geometries

Combine band orientation and shell conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section

open SmoothBranching.Extensions

open Geometry _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise

theorem radialAt_iff_rising {g : Bichar.Met} {x : V 4} :
    RadialAt g x ↔ Rising (Cone.ofSlice (g x)) x (fun y => rad (sp y)) := by
  simp only [RadialAt, Cone.temporal, grad_dot, Rising]

theorem regular_back {g : Fabric} {c : Ch} {x : V 4}
    (hc : ContDiffOn ℝ 2 g X) (hs : Sliced (back c g x)) :
    Bichar.Regular (back c g) x := by
  have h := contDiff_back (by decide) hc c
  exact ⟨h.contDiffAt, (h.continuous.tendsto x).eventually_sliced hs
    (.of_forall (back_symm _ _))⟩

namespace Base

variable {g : Fabric} (h : Base g) {r R : ℝ}
include h

theorem radial_i (hr : r ∈ Icc 0.112 0.14) : Radial (gi g) r :=
  fun _ hx => radialAt_iff_rising.mpr (h.rad_i (hx.symm ▸ hr))

theorem radial_e (hr : r ∈ Icc 0.112 0.14) : Radial (ge g) r :=
  fun _ hx => radialAt_iff_rising.mpr (h.rad_e (hx.symm ▸ hr))

theorem radial_rear (hr : r ∈ Icc 0.182 0.203) : Radial (ge g) r :=
  fun _ hx => radialAt_iff_rising.mpr (h.rad_e_rear (hx.symm ▸ hr))

variable (hc : ContDiffOn ℝ 2 g X) {x : V 4}
include hc

theorem regular_i (hx : rad (sp x) ≤ 0.14) : Bichar.Regular (gi g) x :=
  regular_back hc (h.sliced_i hx)

theorem regular_e (hx : 0.112 ≤ rad (sp x)) : Bichar.Regular (ge g) x :=
  regular_back hc (h.sliced_e hx)

theorem regular_d (hx : rad (sp x) ≤ diskRadius 0.112) : Bichar.Regular (gd g) x :=
  regular_back hc (h.sliced_d hx)

theorem setup_i (hr : r ∈ Icc 0.112 0.14) : Setup (gi g) 0 r :=
  ⟨le_rfl, lt_of_lt_of_le (by norm_num) hr.1, fun _ hx => h.regular_i hc (hx.2.2.trans hr.2),
    fun hn => False.elim (hn rfl), fun x _ => h.radial_i hr x⟩

theorem setup_e (hr : r ∈ Icc 0.112 0.14) (hR : R ∈ Icc 0.182 0.203) :
    Setup (ge g) r R :=
  ⟨le_trans (by norm_num) hr.1, hr.2.trans_lt (lt_of_lt_of_le (by norm_num) hR.1),
    fun _ hx => h.regular_e hc (hr.1.trans hx.2.1),
    fun _ x _ => h.radial_e hr x, fun x _ => h.radial_rear hR x⟩

end Base

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
