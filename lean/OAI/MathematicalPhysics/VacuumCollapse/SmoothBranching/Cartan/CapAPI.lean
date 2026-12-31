module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Local cap calculus

Regularity, locality and pullback lemmas, and the Quiet recoloring contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix
open Matrix

lemma defect_congr {g g' : V 4 → Mat 4 4} {z : V 4} (h : g =ᶠ[𝓝 z] g') (κ : ℝ) :
    defect κ g z = defect κ g' z := by
  unfold defect
  rw [Coord.riemann_congr h, h.eq_of_nhds]

namespace Cap
open SmoothBranching.Extensions
open scoped TensorRing.Gen

variable {c c' : Cap} {k k' : ℕ∞ω} {κ : ℝ} {z : V 4}

lemma Regular.of_le (hc : c.Regular k κ z) (h : k' ≤ k) : c.Regular k' κ z where
  cd_g := hc.cd_g.of_le h
  cd_Ω := hc.cd_Ω.of_le h
  cd_d := hc.cd_d.of_le h
  sliced := hc.sliced
  dense := hc.dense
  divided := hc.divided

lemma Vacuum.of_le (hc : c.Vacuum k z) (h : k' ≤ k) : c.Vacuum k' z :=
  ⟨hc.toRegular.of_le h, hc.ricci⟩

lemma Regular.eventually (hc : c.Regular k κ z) (hk : k ≠ ∞) :
    ∀ᶠ x in 𝓝 z, c.Regular k κ x := by
  filter_upwards [hc.cd_g.eventually hk, hc.cd_Ω.eventually hk, hc.cd_d.eventually hk,
    eventually_eventually_nhds.mpr hc.sliced, eventually_eventually_nhds.mpr hc.dense,
    eventually_eventually_nhds.mpr hc.divided]
  exact fun _ => Regular.mk

lemma Vacuum.eventually (hc : c.Vacuum k z) (hk : k ≠ ∞) :
    ∀ᶠ x in 𝓝 z, c.Vacuum k x := by
  filter_upwards [hc.toRegular.eventually hk, eventually_eventually_nhds.mpr hc.ricci]
  exact fun _ => Vacuum.mk

lemma physical_congr (hg : c.g =ᶠ[𝓝 z] c'.g) (ho : c.Ω =ᶠ[𝓝 z] c'.Ω) :
    c.physical =ᶠ[𝓝 z] c'.physical := by
  filter_upwards [hg, ho] with x hgx hox using by rw [physical, physical, hgx, hox]

lemma Regular.congr (hc : c.Regular k κ z)
    (hg : c'.g =ᶠ[𝓝 z] c.g) (ho : c'.Ω =ᶠ[𝓝 z] c.Ω) (hd : c'.d =ᶠ[𝓝 z] c.d) :
    c'.Regular k κ z where
  cd_g := hc.cd_g.congr_of_eventuallyEq hg
  cd_Ω := hc.cd_Ω.congr_of_eventuallyEq ho
  cd_d := hc.cd_d.congr_of_eventuallyEq hd
  sliced := by
    filter_upwards [hc.sliced, hg] with x hx e using e.symm ▸ hx
  dense := by
    filter_upwards [hc.dense, ho.eventuallyEq_nhds] with x hx e
    rw [mem_closure_iff_frequently] at hx ⊢
    exact (hx.and_eventually e).mono fun y h => by simpa [h.2] using h.1
  divided := by
    filter_upwards [hc.divided, hd, ho, (physical_congr hg ho).eventuallyEq_nhds]
      with x hx e o p
    rw [o, e, defect_congr p]
    exact hx

lemma Vacuum.congr (hc : c.Vacuum k z)
    (hg : c'.g =ᶠ[𝓝 z] c.g) (ho : c'.Ω =ᶠ[𝓝 z] c.Ω) (hd : c'.d =ᶠ[𝓝 z] c.d) :
    c'.Vacuum k z where
  toRegular := hc.toRegular.congr hg ho hd
  ricci := by
    filter_upwards [hc.ricci, ho, (physical_congr hg ho).eventuallyEq_nhds]
      with x hx e p
    rw [e, Coord.ricci_congr p]
    exact hx

lemma Regular.isMetricAt (hc : c.Regular k κ z) : Coord.IsMetricAt k c.g z :=
  ⟨hc.cd_g, hc.sliced.mono fun _ h => h.isSymm, hc.sliced.self_of_nhds.det_ne⟩

lemma Regular.physical_sliced (hc : c.Regular k κ z) (ho : c.Ω z ≠ 0) :
    Sliced (c.physical z) :=
  (sliced_smul_iff (sq_pos_of_ne_zero (inv_ne_zero ho))).mpr hc.sliced.self_of_nhds

lemma Regular.physical_isMetricAt (hc : c.Regular k κ z) (ho : c.Ω z ≠ 0) :
    Coord.IsMetricAt k c.physical z :=
  ⟨((hc.cd_Ω.inv ho).pow _).smul hc.cd_g,
    hc.sliced.mono fun _ h => h.isSymm.smul _, (hc.physical_sliced ho).det_ne⟩

variable {y : V 4 → V 4} {h : V 4 → ℝ}

lemma pull_physical (c : Cap) (y : V 4 → V 4) (hne : h z ≠ 0) :
    (c.pull y h).physical z = Coord.pullback y c.physical z := by
  simp only [physical, pull, Coord.pullback, SmoothBranching.pull, mul_inv, mul_pow, smul_smul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hne), one_mul]

lemma pull_physical_eventually (c : Cap) (y : V 4 → V 4) (hne : ∀ᶠ x in 𝓝 z, h x ≠ 0) :
    (c.pull y h).physical =ᶠ[𝓝 z] Coord.pullback y c.physical :=
  hne.mono fun _ => pull_physical c y

private lemma defect_pull [CurvatureAPI] {g : V 4 → Mat 4 4}
    (hg : Coord.IsMetricAt 2 g (y z)) (hy : ContDiffAt ℝ 3 y z) (hy' : (jacmat y z).det ≠ 0)
    (a : ℝ) :
    pull4 (a • defect κ g (y z)) (jacmat y z) =
      a • defect κ (Coord.pullback y g) z := by
  funext l k i j
  simp only [defect, hg.riemann_pullback hy hy', pull4, eval4, Pi.smul_apply,
    smul_eq_mul]
  simp only [Coord.pullback, SmoothBranching.pull, Matrix.mul_apply, transpose_apply, col_apply]
  tensor_ring

private lemma dense_pull
    (hz : y z ∈ closure {u | c.Ω u ≠ 0})
    (hy : ContDiffAt ℝ 3 y z) (hy' : (jacmat y z).det ≠ 0)
    (hne : ∀ᶠ x in 𝓝 z, h x ≠ 0) :
    z ∈ closure {u | (c.pull y h).Ω u ≠ 0} := by
  have hm : map y (𝓝 z) = 𝓝 (y z) := by
    apply (hy.hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    intro v
    change ∃ w, fderiv ℝ y z w = v
    simp_rw [← jacmat_mulVec]
    exact (mulVec_surjective_iff_isUnit.mpr <|
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy')) v
  rw [mem_closure_iff_frequently] at hz ⊢
  rw [← hm, frequently_map] at hz
  exact (hz.and_eventually hne).mono fun _ h => mul_ne_zero h.2 h.1

lemma cd_pull4 {d : V 4 → T4 4} {m : V 4 → Mat 4 4}
    (hd : ContDiffAt ℝ k d z) (hm : ContDiffAt ℝ k m z) :
    ContDiffAt ℝ k (fun x => pull4 (d x) (m x)) z := by
  simp only [pull4, eval4, contDiffAt_pi] at hd ⊢
  intro i j k l
  iterate 4 apply ContDiffAt.sum; intro _ _
  exact ((((hd _ _ _ _).mul (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)).mul
    (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)

private lemma eventually_pull (hk : 2 ≤ k)
    (hc : c.Regular k κ (y z))
    (hy : ContDiffAt ℝ (k+1) y z) (hy' : (jacmat y z).det ≠ 0)
    (hh : ContDiffAt ℝ k h z) (hne : h z ≠ 0) :
    ∀ᶠ x in 𝓝 z, c.Regular 2 κ (y x) ∧ ContDiffAt ℝ 3 y x ∧ (jacmat y x).det ≠ 0 ∧
      (∀ᶠ w in 𝓝 x, h w ≠ 0) := by
  exact (hy.continuousAt.eventually ((hc.of_le hk).eventually (by decide))).and
    (((hy.of_le (show 3 ≤ k+1 from add_le_add_left hk 1)).eventually (by decide)).and
      (((hy.jacmat le_rfl).continuousAt.matrix_det.eventually_ne hy').and
        (eventually_eventually_nhds.mpr (hh.continuousAt.eventually_ne hne))))

lemma Regular.pull [CurvatureAPI] (hc : c.Regular k κ (y z)) (hk : 2 ≤ k)
    (hy : ContDiffAt ℝ (k+1) y z) (hy' : (jacmat y z).det ≠ 0)
    (hh : ContDiffAt ℝ k h z) (hne : h z ≠ 0)
    (hs : Sliced ((c.pull y h).g z)) :
    (c.pull y h).Regular k κ z := by
  have hev := eventually_pull hk hc hy hy' hh hne
  have hyk := hy.of_le (show k ≤ k+1 from le_self_add)
  have hj := hy.jacmat le_rfl
  have hg : ContDiffAt ℝ k (c.pull y h).g z :=
    (hh.pow _).smul ((hc.cd_g.comp z hyk).pull hj)
  refine ⟨hg, hh.mul (hc.cd_Ω.comp z hyk), hh.smul (cd_pull4 (hc.cd_d.comp z hyk) hj), ?_, ?_, ?_⟩
  · filter_upwards [hev, hg.continuousAt.eventually hs.eventually_symm] with x hx hs'
    exact hs' ((hx.1.isMetricAt.isSymm.pull _).smul _)
  · filter_upwards [hev] with x hx
    exact dense_pull hx.1.dense.self_of_nhds hx.2.1 hx.2.2.1 hx.2.2.2
  · filter_upwards [hev] with x ⟨hc', hy0, hy1, hn⟩ hxo
    change h x * _ ≠ 0 at hxo
    have ho := right_ne_zero_of_mul hxo
    change h x • pull4 _ _ = (h x * _) • _
    rw [defect_congr (pull_physical_eventually c y hn), hc'.divided.self_of_nhds ho,
      defect_pull (hc'.physical_isMetricAt ho) hy0 hy1, smul_smul]

lemma Vacuum.pull [CurvatureAPI] (hc : c.Vacuum k (y z)) (hk : 2 ≤ k)
    (hy : ContDiffAt ℝ (k+1) y z) (hy' : (jacmat y z).det ≠ 0)
    (hh : ContDiffAt ℝ k h z) (hne : h z ≠ 0)
    (hs : Sliced ((c.pull y h).g z)) :
    (c.pull y h).Vacuum k z := by
  refine ⟨hc.toRegular.pull hk hy hy' hh hne hs, ?_⟩
  filter_upwards [eventually_pull hk hc.toRegular hy hy' hh hne, hy.continuousAt.eventually hc.ricci]
    with x ⟨hc', hy0, hy1, hn⟩ hr hxo
  change h x * _ ≠ 0 at hxo
  have ho := right_ne_zero_of_mul hxo
  rw [Coord.ricci_congr (pull_physical_eventually c y hn),
      (hc'.physical_isMetricAt ho).ricci_pullback hy0 hy1, Coord.pullback, hr ho,
      SmoothBranching.pull, mul_zero, zero_mul]

end Cap

/-- Collar recoloring (cf. Zc2.6). Two vacuum caps with matching conformal factor
and physical Cauchy data on the cut are equivalent on a collar, respecting that
initial identification. Neighborhood conditions allow smooth regularity `∞`.
A fixed slack of derivatives is more than needed. We give this in the direction
which recolors the first cap to match the second. -/
class RecolorAPI : Prop where
  recolor {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {B : Set (V 3)} (hB : IsCompact B) {c c' : Cap}
    (hc : ∀ x ∈ B, ∀ᶠ z in 𝓝 (tx 0 x), c.Vacuum (k+6) z)
    (hc' : ∀ x ∈ B, ∀ᶠ z in 𝓝 (tx 0 x), c'.Vacuum (k+6) z)
    (hdense : ∀ x ∈ B, ∀ᶠ b in 𝓝 x, b ∈ closure {a | c.Ω (tx 0 a) ≠ 0})
    (hscale : ∀ x ∈ B, ∀ᶠ b in 𝓝 x, c.Ω (tx 0 b) = c'.Ω (tx 0 b))
    (hmatch : ∀ x ∈ B, ∀ᶠ b in 𝓝 x, c.Ω (tx 0 b) ≠ 0 →
       Coord.sliceData c.physical 0 b = Coord.sliceData c'.physical 0 b) :
    ∃ (y : V 4 → V 4) (h : V 4 → ℝ), ∀ x ∈ B,
      (∀ᶠ b in 𝓝 x, y (tx 0 b) = tx 0 b ∧ h (tx 0 b) = 1) ∧
      ∀ᶠ z in 𝓝 (tx 0 x),
        ContDiffAt ℝ (k+1) y z ∧ 0 < jacmat y z 0 0 ∧ ContDiffAt ℝ (k+1) h z ∧
        (c.pull y h).g z = c'.g z ∧
        (c.pull y h).Ω z = c'.Ω z ∧
        (c.pull y h).d z = c'.d z

export RecolorAPI (recolor)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
