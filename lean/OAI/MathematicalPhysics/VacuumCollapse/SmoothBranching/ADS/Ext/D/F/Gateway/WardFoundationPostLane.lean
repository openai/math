module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WardFoundationPost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Geometry of sections

ADS `demit` balances. Relative-order bounds used in measuring between the
sections. We give elementary interval API (`anc`: the ancestry interval;
`fore`: front interval), width for perturbing in cartesian and pocket
coordinates, containment in the chart and window, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay

open Ultra ZoomCalc Ward

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway) {x : K} {u : KV 4}

theorem foreshore_pos : 0 < f.foreshore :=
  half_pos (mon_pos _)

theorem foreshore_exact : ExactPrice (f.c.ω * 0.275) f.foreshore := by
  unfold foreshore Kiosk.center
  zprice []

theorem foreshore_center : f.foreshore ≤ f.center :=
  (half_lt_self (mon_pos _)).le

theorem bedTop_headland : f.c.bedTop ≤ f.headland :=
  le_mul_of_one_le_left (mon_pos _).le (by norm_num)

theorem center_le_bedTop : f.center ≤ f.c.bedTop := by
  unfold Kiosk.center Chance.bedTop
  zprice +sign [f.c.ω_pos]

theorem headland_pos : 0 < f.headland :=
  (mon_pos _).trans_le f.bedTop_headland

theorem headland_exact : ExactPrice (f.c.ω * 0.272) f.headland := by
  unfold headland Chance.bedTop
  zprice []

theorem center_headland : f.center ≤ f.headland :=
  f.center_le_bedTop.trans f.bedTop_headland

theorem foreshore_headland : f.foreshore ≤ f.headland :=
  f.foreshore_center.trans f.center_headland

theorem headland_offing : f.headland ≤ f.offing := by
  have : 2 * f.c.db < f.c.ω * 0.272 := by xpay f.c.y.pos []
  unfold offing
  zprice +sign [this, f.headland_exact, f.c.L_exact, f.c.L_pos]

theorem offing_le : f.offing ≤ 2 * f.c.d.Ldiam :=
  mul_le_mul_of_nonneg_right (by norm_num) f.c.L_pos.le

theorem offing_exact : ExactPrice (2 * f.c.db) f.offing := by
  unfold offing
  zprice [f.c.L_exact]

theorem in_anc : Set.Icc f.foreshore f.offing ⊆ f.anc :=
  fun _ h => ⟨.of_le h.1, .of_le (h.2.trans f.offing_le)⟩

theorem in_fore : Set.Icc f.foreshore f.headland ⊆ f.fore :=
  fun _ h => ⟨.of_le h.1, .of_le h.2⟩

theorem fore_anc : f.fore ⊆ f.anc :=
  fun _ h => ⟨h.1, h.2.trans_right (f.headland_offing.trans f.offing_le)⟩

theorem foreshore_fore : f.foreshore ∈ f.fore :=
  f.in_fore ⟨le_rfl, f.foreshore_headland⟩

theorem headland_fore : f.headland ∈ f.fore :=
  f.in_fore ⟨f.foreshore_headland, le_rfl⟩

theorem center_fore : f.center ∈ f.fore :=
  f.in_fore ⟨f.foreshore_center, f.center_headland⟩

theorem offing_anc : f.offing ∈ f.anc :=
  f.in_anc ⟨f.foreshore_headland.trans f.headland_offing, le_rfl⟩

theorem parts_order (i : Part) :
    f.foreshore ≤ f.shoal i ∧ f.shoal i ≤ f.deep i ∧ f.deep i ≤ f.headland := by
  rcases i with _ | (_|_)
  · exact ⟨le_rfl, f.foreshore_headland, le_rfl⟩
  · exact ⟨f.foreshore_center, f.center_headland, le_rfl⟩
  · exact ⟨le_rfl, f.foreshore_center, f.center_headland⟩

theorem part_fore (i : Part) : Set.Icc (f.shoal i) (f.deep i) ⊆ f.fore :=
  fun _ h => f.in_fore ⟨(f.parts_order i).1.trans h.1, h.2.trans (f.parts_order i).2.2⟩

theorem anc_pos (h : x ∈ f.anc) : 0 < x :=
  h.1.pos f.foreshore_pos

theorem anc_price (h : x ∈ f.anc) : Price (2 * f.c.db) x :=
  h.2.price (f.anc_pos h).le (by zprice [f.c.L_exact])

theorem anc_small (h : x ∈ f.anc) : Price 0 x :=
  (f.anc_price h).mono (mul_nonneg (by norm_num) f.c.db_pos.le)

theorem anc_low (h : x ∈ f.anc) : Low (f.c.ω * 0.275) x :=
  h.1.low f.foreshore_pos.le f.foreshore_exact.low

theorem fore_price (h : x ∈ f.fore) : Price (f.c.ω * 0.272) x :=
  h.2.price (f.anc_pos (f.fore_anc h)).le f.headland_exact.price

theorem anc_perturb (h : x ∈ f.anc) {y} (hy : High (f.c.ω * 0.275) (y - x)) :
    y ∈ f.anc :=
  ⟨h.1.perturb_right f.foreshore_exact.low hy, h.2.perturb
    (by zprice [f.c.L_exact, show 2 * f.c.db ≤ f.c.ω * 0.275 by xpay f.c.y.pos []]) hy⟩

theorem fore_perturb (h : x ∈ f.fore) {y} (hy : High (f.c.ω * 0.275) (y - x)) :
    y ∈ f.fore :=
  ⟨h.1.perturb_right f.foreshore_exact.low hy,
   h.2.perturb (by zprice [f.headland_exact, f.c.ω_pos]) hy⟩

theorem anc_wide (h : u 2 ∈ f.anc) {w : ℝ} (hw : f.c.ω * 0.275 ≤ w)
    {v} (hv : v ∈ disc w u) : v 2 ∈ f.anc :=
  f.anc_perturb h ((high_pi_iff.mp hv 2).mono hw)

theorem fore_wide (h : u 2 ∈ f.fore) {w : ℝ} (hw : f.c.ω * 0.275 ≤ w)
    {v} (hv : v ∈ disc w u) : v 2 ∈ f.fore :=
  f.fore_perturb h ((high_pi_iff.mp hv 2).mono hw)

theorem headland_not_bed : ¬ Fuzzy f.headland f.c.bedTop := by
  intro h
  have hp : 0 < f.c.bedTop := mon_pos _
  have q := h.coeff hp.le (show (1:ℝ) < 11/10 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at q
  unfold headland at q
  linarith only [hp, q]

theorem aft_perturb (h : ¬ Fuzzy x f.c.bedTop)
    {y} (hy : High (f.c.ω * 0.272) (y - x)) : ¬ Fuzzy y f.c.bedTop :=
  fun g => h (g.perturb (ExactPrice.mon _).low (by simpa using hy.neg))

theorem anc_work_iff (h : x ∈ f.anc) : f.c.emit.workX x ↔ Fuzzy x f.c.bedTop := by
  rw [Frame.workX_iff]
  have g : Fuzzy (-x) (0.3 * f.c.d.Ldiam) :=
    .of_le ((neg_nonpos.mpr (f.anc_pos h).le).trans (mul_nonneg (by norm_num) f.c.L_pos.le))
  exact ⟨(·.2), fun h => ⟨g,h⟩⟩

theorem anc_halo (h : x ∈ f.anc) : f.c.halo x :=
  f.c.db_halo₂ (f.anc_price h)

variable (v : f.c.Valid)
include v

theorem anc_level_wide (h : f.c.b.level u ∈ f.anc) {w : ℝ} (hw : f.c.ω ≤ w)
    {z} (hz : z ∈ disc w u) : f.c.b.level z ∈ f.anc :=
  f.anc_perturb h (Door.high_level v.regular (High.mono hz
    (le_trans (by xpay f.c.y.pos []) hw)))

theorem anc_band (h : u 2 ∈ f.anc) : u ∈ f.c.b.pocketBand :=
  v.halo_band (f.anc_halo h)

theorem anc_level_eq (h : u 2 ∈ f.anc) :
    f.c.b.level (f.c.b.pocketChart u) = u 2 :=
  Door.level_chart v.regular (f.anc_band v h)

theorem anc_pocket (h : u 2 ∈ f.anc) :
    f.c.b.level (f.c.b.pocketChart u) ∈ f.anc := by
  rwa [f.anc_level_eq v h]

theorem anc_tube (h : f.c.b.level u ∈ f.anc) : u ∈ f.c.b.tube :=
  v.halo_tube (f.anc_halo h)

theorem anc_branch (h : f.c.b.level u ∈ f.anc) :
    ∃ z : KV 4, z 2 ∈ f.anc ∧ f.c.b.pocketChart z = u := by
  obtain ⟨z,hz,rfl⟩ := Door.exists_pocket v.regular (f.anc_tube v h)
  rw [Door.level_chart v.regular hz] at h
  exact ⟨_,h,rfl⟩

theorem anc_window (h : u 2 ∈ f.anc) : u ∈ f.c.window := by
  refine ⟨Fuzzy.of_le (le_trans ?_ (f.anc_pos h).le), h.2⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (f.c.emit.floor_pos v _).le

theorem fore_box (h : u 2 ∈ f.fore) : u ∈ f.c.box :=
  ⟨f.anc_window v (f.fore_anc h),
   (f.fore_price h).mono (by linarith only [f.c.ω_pos])⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway
