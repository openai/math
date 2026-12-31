module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic

/-!
# The per-launch spectrum (V.D2)

The symbol `spectrum` solves scalar transport on each long-propagation
chart. Its role is both to track covariance (undamped) and to realize gas
brightness (after damping). Its frequency variable is angular frequency
divided by the large `N`.

Here we give definitions, dilation equivariance, and a partition property
at the initial slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ultra Render Micro
open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem Chart.root_scroll (c : Chart) (g : Tensor) (j k : ℤ) :
    c.root (scroll k g) j = c.root g (j+k) := by
  funext y ξ
  simp only [root, scroll_apply, ← phys_add]; rw [add_comm k]

theorem Chart.ham_scroll (c : Chart) (g : Tensor) (j k : ℤ) :
    c.ham (scroll k g) j = c.ham g (j+k) := by
  funext t z
  simp only [ham, root_scroll]

namespace D
open scoped Ultra.Grow

section
variable (c : Chart) (g : Tensor) (F : Launch)

/-- The undamped spectrum in a single propagation chart. -/
@[expose] def spectrum : Spectrum := by
  classical
  exact fun j t z =>
    if z.2 = 0 then 0 else
      (start c j F (ray (c.ham g j) t z 0))^2

open Classical in
theorem spectrum_apply (j : ℤ) (t : ℝ) (z : PS 3) :
    spectrum c g F j t z =
      if z.2 = 0 then 0 else (start c j F (ray (c.ham g j) t z 0))^2 := rfl

attribute [irreducible] spectrum

theorem spectrum_zero (j : ℤ) (z : PS 3) :
    spectrum c g F j 0 z = (start c j F z)^2 := by
  by_cases hz : z.2 = 0
  · simp [spectrum_apply, hz, start_apply]
  · simp [spectrum_apply, hz]

theorem spectrum_nonneg (j : ℤ) (t : ℝ) (z : PS 3) : 0 ≤ spectrum c g F j t z := by
  rw [spectrum_apply]
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem spectrum_scroll (j k : ℤ) :
    spectrum c (scroll k g) (scroll k F) j = spectrum c g F (j+k) := by
  funext t z
  simp only [spectrum_apply, Chart.ham_scroll, start_scroll]
end

open Chart

/-- Regularity and transport of the spectrum. -/
structure GoodSpectrum [Freq] (c : Hy Chart) (g : Hy Tensor) (F : Hy Launch) : Prop where
  per : Ev (∀ j t ξ, TPer (fun x => spectrum c g F j t (x, ξ)))
  transport : Ev (∀ j t, t ∈ interval → ∀ z, hTime (spectrum c g F j) t z +
    hamApply (c.ham g j t) (spectrum c g F j t) z = 0)
  supp (j : Hy ℤ) ⦃t : Hy ℝ⦄ ⦃z : Hy (PS 3)⦄ (ht : Ev (t ∈ interval))
    (hs : Ev ((t, z) ∈ tsupport (Function.uncurry (spectrum c g F j)))) :
    Reach c t z.1 ∧ rad z.2 ≐[age c t] 1
  good (j : Hy ℤ) ⦃t : Hy ℝ⦄ (ht : Ev (t ∈ interval)) (x ξ : Hy (V 3)) :
    TGoodAt (age c t) c.D 1 1 1 (spectrum c g F j) t x ξ

/-! ## Partition at launch -/

theorem lamp_width : Width 0 (1/10) := by constructor <;> norm_num

theorem start_partition {c : Chart} (hc : c.Works) {z : V 3} (hz : z ≠ 0) :
    ∃ part : ℤ → ℝ, ∑ j ∈ c.rowsAt (tx 0 z), part j ^ 2 = 1 ∧
      ∀ j ∈ c.rowsAt (tx 0 z), ∀ (F : Launch) (ξ : V 3),
      let y := c.coords j (tx 0 z)
      lamp c y * start c j F (sp y, ξ) =
        Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) / c.rho y * part j * F z ξ / (rad ξ)^2 := by
  let y j := c.coords j (tx 0 z)
  let u j := Cyl.dy (-j) z
  have ht j : y j 0 = 0 := by simp [y, coords]
  have hb j : c.B • sp (y j) = u j := by
    simp [y, coords, R, u, Cyl.dy, ← mul_smul]
    rw [mul_comm _ c.B⁻¹, ← mul_assoc, mul_inv_cancel₀ hc.bPos.ne', one_mul]
  have hr j : c.rho (y j) = rad (u j) := by
    rw [← hb, rad_smul, abs_of_pos hc.bPos]
    refine le_antisymm ((hc.rho_le _).trans ?_) (hc.b_rad_sp_le_rho _)
    simp [ht, tau]
  have hmem j (hne : Cyl.spotMask (u j) ≠ 0) : y j ∈ c.zone 0 := by
    have hm := Cyl.mem_spotBand.mp (Cyl.support_spotMask hne)
    exact ⟨by rw [ht]; norm_num,
      (le_trans ((div_le_iff₀ hc.bPos).mpr (by linarith [hc.bLarge])) (hm.1.trans_eq (hr j).symm)),
      (hr j).trans_le (hm.2.trans (by linarith [hc.bLarge]))⟩
  refine ⟨fun j => Cyl.spotMask (u j), Cyl.spot_sum hz (fun j hj => hc.mem_rowsAt.mpr
    (hc.zone_mono zero_le_one (hmem j hj))), ?_⟩
  intro j hj F ξ
  change lamp c (y j) * start c j F (sp (y j), ξ) =
    _ / c.rho (y j) * Cyl.spotMask (u j) * _ / _
  have hy := hc.norm_sp (hc.mem_rowsAt.mp hj)
  have he : Cyl.dy j (u j) = z := by simp [u]
  simp only [start_apply, Cyl.wrap_eq (x := sp (y j)) (hy.trans_lt (by norm_num)), hb, hr, he]
  by_cases hm : Cyl.spotMask (u j) = 0
  · simp [hm]
  · have hl : lamp c (y j) = 1 := by
      rw [lamp, hc.cut_one lamp_width (hmem j hm)]
      simp [damp, ht]
    rw [hl]
    ring

/-! ## Spectrum jets -/

theorem jet_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} (x : Hy E) : AllJetAt b 1 (fun y => y - x) x := by
  have h : AllJetAt b 1 (fun y : E => y) 0 := AllJetAt.id (by ugrow [])
  refine (AllJetAt.comp_add_left (-x) (h.congr_point ?_)).congr ?_
  · exact .of_forall (neg_add_cancel x).symm
  · exact .of_forall (.of_forall fun y => by dsimp only; rw [sub_eq_add_neg, add_comm])

theorem in_interval_small {t : Hy ℝ} (ht : Ev (t ∈ interval)) : t ≲ 1 :=
  .of_abs_le (ht.mono fun h => by rw [abs_le, abs_one]; constructor <;> linarith [h.1, h.2])

namespace GoodSpectrum

variable [Freq] {c : Hy Chart} {g : Hy Tensor} {F : Hy Launch}
  (h : GoodSpectrum c g F)
include h

/-- Estimate on a natural-time plot. Only a centered-displacement jet bound
is required of the plot. -/
theorem plot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}
    {u : Hy E} {t : Hy (E → ℝ)} {z : Hy (E → PS 3)}
    (hc : Valid c) (j : Hy ℤ) (hi : Ev (t u ∈ interval)) (hb : age c (t u) ≤ b)
    (ht : AllJetAt b 1 (fun v => c.D * (t v - t u)) u)
    (hz : AllJetAt b 1 (fun v => z v - z u) u) :
    AllJetAt b 1 (fun v => spectrum c g F j (t v) (z v)) u := by
  let f : Hy (E → ℝ × PS 3) := fun v => (c.D * (t v - t u), z v - z u)
  have he : Ev (0 = f u) := .of_forall (by intro; simp [f]; rfl)
  have hy := AllJetAt.congr_point (AllJetAt.mono_budget
    (h.good j hi (z u).1 (z u).2) hb) he
  refine (AllJetAt.comp_centered (f := f) hy ?_).congr ?_
  · refine (ht.prodMk hz).congr (he.mono fun he => .of_forall fun v => ?_)
    dsimp only
    rw [← he, sub_zero]
  · filter_upwards [hc.dPos] with i hi
    exact .of_forall fun v => by simp [f, inv_mul_cancel_left₀ hi.ne']

theorem jet [Later] (hc : Valid c) (j : Hy ℤ) {t : Hy ℝ}
    (hi : Ev (t ∈ interval)) (z : Hy (PS 3)) :
    AllJetAt subpow 1 (Function.uncurry (spectrum c g F j)) (t, z) := by
  have hb := hc.age_subpow (in_interval_small hi)
  have ha := jet_difference (b := subpow) (t, z)
  exact h.plot (t := Prod.fst) (z := Prod.snd) hc j hi hb
    ((ha.fst.const_smul hc.dSub.1).mono (by ugrow [])) ha.snd

end GoodSpectrum

end D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
