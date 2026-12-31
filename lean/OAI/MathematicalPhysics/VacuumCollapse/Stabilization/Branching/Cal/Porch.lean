module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Before a header

Elementary regularity and chamber facts reusable before building the
I front (or the world tests).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl SmoothBranching.World
open scoped ContDiff Matrix.Norms.Elementwise

variable [SiteCore]

structure Porch (φ : Farm) (s : Shell) : Prop extends Coated φ s where
  farm : φ.Valid
  p_pos : 0 < s.p
  base : Base s.g
  base_f : Base s.f

variable {φ : Farm} {r : ℝ} {s : Shell}

lemma Header.porch (hs : Header φ r s) : Porch φ s :=
  ⟨hs.coated, hs.farm, hs.p_pos, hs.base, hs.base_f⟩

namespace Farm.Valid
open scoped SmoothBranching.Ultra.UPar

variable (H : φ.Valid)
include H

lemma porch_five : 5 ≤ (φ.θ.G : ℕ∞ω) := by
  exact_mod_cast (show 5 ≤ φ.θ.G by upar at H.turf.tower)

lemma porch_high : ((φ.θ.G + 5 : ℕ) : ℕ∞ω) ≤ φ.j := by
  exact_mod_cast (show φ.θ.G + 5 ≤ φ.j by upar at H.turf.tower)

lemma porch_three : 3 ≤ (φ.j : ℕ∞ω) :=
  le_trans (by norm_cast; omega) H.porch_high

lemma porch_two : 2 ≤ (φ.j : ℕ∞ω) :=
  le_trans (by decide) H.porch_three

lemma maSlack : 1.01 / φ.θ.S ≤ 1 / (φ.j + 0.5 : ℝ) := by
  upar at H.turf.tower

lemma porch_common : Frame.common φ.θ.a ≤ 0.0001 := by
  unfold Frame.common
  upar at H.turf.tower

lemma porch_strict : φ.θ.M * Frame.common φ.θ.a ≤ 0.01 := by
  unfold Frame.common
  upar at H.turf.tower

lemma porch_κ {κ : ℝ} (hp : |κ⁻¹ + 1/2 - φ.θ.Splan| < (φ.θ.S : ℝ)⁻¹) : κ ≤ 1 := by
  have hk : 1 ≤ κ⁻¹ := by upar at H.turf.tower [(abs_lt.mp hp).1]
  simpa using one_div_le_one_div_of_le (by norm_num) hk

end Farm.Valid

namespace Porch

variable (hs : Porch φ s)
include hs

lemma P_pos : 0 < s.P :=
  Cyl.shift_pos (Int.natCast_pos.mpr hs.p_pos)

lemma period_i : Bichar.shift s.P s.i = s.i := funext (hs.echo.back .i)
lemma period_fi : Bichar.shift s.P s.fi = s.fi := funext (hs.echo_f.back .i)

lemma cd : ContDiffOn ℝ φ.j s.g X := fun _ hx => (hs.isCd.contDiffAt hx).contDiffWithinAt
lemma cd_f : ContDiffOn ℝ φ.j s.f X := fun _ hx => (hs.isCd_f.contDiffAt hx).contDiffWithinAt

lemma cd₂ : ContDiffOn ℝ 2 s.g X := hs.cd.of_le hs.farm.porch_two
lemma cd₂_f : ContDiffOn ℝ 2 s.f X := hs.cd_f.of_le hs.farm.porch_two

lemma live : Live s.g := hs.base.good.live hs.cd₂
lemma live_f : Live s.f := hs.base_f.good.live hs.cd₂_f

lemma cd_i : ContDiff ℝ φ.j s.i :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top) hs.cd _
lemma cd_fi : ContDiff ℝ φ.j s.fi :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top) hs.cd_f _

lemma setup_i {R : ℝ} (hr : R ∈ Icc 0.112 0.14) :
    Setup s.i 0 R :=
  hs.base.setup_i hs.cd₂ hr

lemma setup_fi {R : ℝ} (hr : R ∈ Icc 0.112 0.14) :
    Setup s.fi 0 R :=
  hs.base_f.setup_i hs.cd₂_f hr

lemma rep {n : ℕ} (hn : 0 < n) : Porch φ (s.rep n) :=
  ⟨⟨hs.echo.of_dvd (dvd_mul_right ..), hs.echo_f.of_dvd (dvd_mul_right ..),
    hs.isCd, hs.isCd_f, hs.clean, hs.clean_rev⟩, hs.farm, mul_pos hs.p_pos hn, hs.base, hs.base_f⟩

end Porch

/-! ## The location band -/

namespace IBand

variable {h : Sheet} (hb : IBand h) {g : Met}
include hb

lemma porch_clear (hv : h.Valid g) (hs : Porch φ s) (t : ℝ) (x : V 3) :
    h.pt t x ∉ s.dirty := by
  apply Shell.notMem_of_clean hs.clean
  rw [Sheet.sp_pt, hv.rad_phase]
  exact hs.farm.rho_lt.le.trans (le_trans (by norm_num) (hb t x).1.le)

omit [SiteCore] in
lemma porch_inside {R : ℝ} (hr : 0.112 ≤ R) (t : ℝ) (x : V 3) :
    h.r t x ∈ Ioo 0 R :=
  ⟨lt_trans (by norm_num) (hb t x).1, (hb t x).2.trans_le (le_trans (by norm_num) hr)⟩

omit [SiteCore] in
lemma porch_pt (hv : h.Valid g) (t : ℝ) (x : V 3) :
    h.pt t x ∈ shell 0 Sector.R := by
  change _ ∈ Icc _ _
  rw [Sheet.sp_pt, hv.rad_phase]
  exact Ioo_subset_Icc_self (hb.porch_inside (by norm_num [Sector.R]) _ _)

end IBand

omit [SiteCore] in
lemma pole_signs {h : Sheet} {g : Met} {P : ℝ} {a : ℕ}
    {src sink : ℝ → V 3} {κ k : ℝ} {b : V 2}
    (p : h.Pole g P a src sink κ b k) (t : ℝ) :
    0 < src t 0 ∧ sink t 0 < 0 := by
  have abs_le (x : V 3) : |x 0| ≤ rad x := (norm_le_pi_norm x 0).trans (norm_le_rad x)
  have lo := (abs_lt.mp ((abs_le _).trans_lt (p.near_src t))).1
  have hi := (abs_lt.mp ((abs_le _).trans_lt (p.near_sink t))).2
  simp only [Pi.add_apply, Pi.sub_apply, Sheet.N, Pi.single_eq_same] at lo hi
  constructor <;> linarith

/-! ## Through the stage -/

namespace Header

variable (hs : Header φ r s)
include hs

open scoped Topology
open SmoothBranching.Geometry.Sector

lemma porch_range : r ∈ Icc 0.182 0.203 :=
  ⟨le_trans (by norm_num) hs.r_lo, hs.r_hi.trans (by norm_num)⟩

lemma porch_gate : Gate r s.g :=
  hs.base.gate hs.porch.live hs.porch_range

lemma porch_gate_f : Gate r s.f :=
  hs.base_f.gate hs.porch.live_f hs.porch_range

lemma porch_domI : stage r ⊆ domI := stage_domI hs.porch_gate.pos

lemma porch_rad {z : V 4} (hz : z ∈ stage r) :
    rad (sp (toI z)) ≤ 0.211 := by
  have hl : lat (ofI (toI z)) ≤ cut r := by
    rw [ofI_toI (hs.porch_domI hz)]
    exact hz.2
  have h := radiusAt_half.le.trans (le_trans (by norm_num) hs.r_lo)
  exact ((lat_ofI_le h).mp hl).trans (hs.r_hi.trans (by norm_num))

lemma porch_eq {z : V 4} (hz : z ∈ stage r) (hr : φ.rho ≤ rad (sp (toI z))) :
    s.g =ᶠ[𝓝 z] s.f :=
  (Shell.notMem_dirty_physical (hs.porch_domI hz) (hs.porch_rad hz)).mp (hs.notMem_dirty hr)

lemma porch_stage_eq : ∀ z ∈ stage r \ tube φ.rho, s.g =ᶠ[𝓝 z] s.f :=
  fun _ hz => hs.porch_eq hz.1
    (le_of_not_gt fun h => hz.2 ⟨hs.porch_domI hz.1, h.le⟩)

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
