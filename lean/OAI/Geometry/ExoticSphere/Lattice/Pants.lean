import OAI.Geometry.Manifold.PuncturedBundle
import OAI.Geometry.Manifold.Surface.BoundaryDegree

/-!
The base is a sphere with three disks removed. B, C and A label the cuffs at zero, one and infinity,
respectively.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.CollarWidth

open Manifold.Surface Manifold.Gluing Set Manifold.PuncturedBundle
open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
abbrev chartRadius : ℝ := 3/2

def thickness : CollarWidth := ⟨Real.log (9/8), Real.log_pos (by norm_num)⟩

lemma breadth_eq : thickness.outerRadius = 9/8 := by
  change Real.exp (Real.log _) = _; rw [Real.exp_log (by norm_num)]

def diskWidth :=
  (⟨thickness, chartRadius, breadth_eq.trans_lt (by norm_num [chartRadius])⟩ : DiskWidth)

def round (r : ℝ) (h : 0 < r) : Pants.RoundDisk := { collarWidth := thickness, radius := chartRadius, outerRadius_lt := diskWidth.breadth_lt, scale := r, scale_pos := h }

-- Width changes to pair along collars with squaring in angular coordinates.
def half : CollarWidth := ⟨thickness.width/2, by positivity [thickness.positive]⟩

def double : CollarWidth := ⟨thickness.width*2, by positivity [thickness.positive]⟩

theorem half_lt : half.outerRadius < chartRadius :=
  (Real.exp_lt_exp.mpr (show thickness.width/2 <
        thickness.width by linarith [thickness.positive])).trans diskWidth.breadth_lt

theorem double_lt : double.outerRadius < chartRadius := by
  rw [show double.outerRadius = thickness.outerRadius*thickness.outerRadius from Eq.trans (congrArg Real.exp (show thickness.width*2 = thickness.width+thickness.width by ring)) (Real.exp_add ..), breadth_eq]; norm_num [chartRadius]

def halfRound (r : ℝ) (h : 0 < r) : Pants.RoundDisk := { collarWidth := half, radius := chartRadius, outerRadius_lt := half_lt, scale := r, scale_pos := h }

def doubleRound (r : ℝ) (h : 0 < r) : Pants.RoundDisk := { collarWidth := double, radius := chartRadius, outerRadius_lt := double_lt, scale := r, scale_pos := h }

end

end OAI.Geometry.ExoticSphere.Lattice.CollarWidth

/-! `C` is at the translated hole at x = 1. -/

namespace OAI.Geometry.ExoticSphere.Lattice.Pants

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open CollarWidth Manifold.Surface.Squaring
noncomputable section

-- Ordering flags. branch C on real line.
abbrev B : Fin 3 := 0

abbrev C : Fin 3 := 1

abbrev A : Fin 3 := 2

abbrev diskB : Pants.RoundDisk := CollarWidth.round (1/64) (by norm_num)

abbrev diskC : Pants.RoundDisk := CollarWidth.round (1/16) (by norm_num)

abbrev diskA : Pants.RoundDisk := CollarWidth.round (1/16) (by norm_num)

def pants : Manifold.Surface.DiskFamily RiemannSphere.smoothStructure (Fin 3) where
  chart := ![diskB.affineChart 0, diskC.affineChart 1, diskA.infinityChart]
  pairwise_disjoint := by
    have h := diskB.disjoint_affine diskC 0 1 (by dsimp only [diskB, CollarWidth.round, diskC, chartRadius]; norm_num)
    have k := diskB.disjoint_affine_infinity diskA 0 (by dsimp only [diskB, CollarWidth.round, diskA, chartRadius]; norm_num)
    have i := diskC.disjoint_affine_infinity diskA 1 (by dsimp only [diskC, CollarWidth.round, diskA, chartRadius]; norm_num)
    intro x y L; fin_cases x <;> fin_cases y <;> first
    | exact h | exact k | exact i | exact h.symm | exact k.symm | exact i.symm | exact (L rfl).elim

open Manifold.Surface.Holomorphic

lemma regular : Pants.HolomorphicCharts pants := by
  intro i; fin_cases i; exact diskB.holomorphic_affineChart _; exact diskC.holomorphic_affineChart _; exact diskA.holomorphic_infinityChart

theorem mem_iff (x : ℂ) :
    ofComplex x ∈ pants.complement ↔ 1/64 ≤ ‖x‖ ∧ ‖x‖ ≤ 16 ∧ 1/16 ≤ ‖x-1‖ := by
  have h : ofComplex x ∈ (pants.chart B).openImage ↔ ‖x‖ < 1/64 := (diskB.mem_affine_openImage 0 x).trans (by rw [sub_zero]; rfl)
  have k : ofComplex x ∈ (pants.chart C).openImage ↔ ‖x-1‖ < 1/16 := diskC.mem_affine_openImage 1 x
  have l : ofComplex x ∈ (pants.chart A).openImage ↔ 16 < ‖x‖ := by
    exact (show ((1 : ℝ)/16)⁻¹ = 16 by norm_num) ▸ (show _ ↔ ((1 : ℝ)/16)⁻¹ <
        ‖x‖ from diskA.mem_infinity_openImage x)
  constructor
  · intro r; have V (i) : ofComplex x ∉ (pants.chart i).openImage := fun e => r (mem_iUnion.2 ⟨_, e⟩)
    exact ⟨le_of_not_gt (V B ∘ h.mpr), le_of_not_gt (V A ∘ l.mpr), le_of_not_gt (V C ∘ k.mpr)⟩
  rintro ⟨P, D, M⟩ a; obtain ⟨i, u⟩ := mem_iUnion.mp a; fin_cases i
  · exact P.not_gt (h.mp u)
  · exact M.not_gt (k.mp u)
  exact D.not_gt (l.mp u)

lemma infinity_notMem : infty ∉ pants.complement :=
  fun h => h (mem_iUnion.2 ⟨A, diskA.infty_mem_openImage⟩)

def rootAtC (x : openDisk chartRadius) : ℂ := Complex.sqrt (1 + diskC.scale • x.val)

lemma center_re_pos (x : openDisk chartRadius) : 0 < (1 + diskC.scale • x.val).re := by
  have h := Complex.abs_re_le_norm x.val
  have k : ‖x.val‖ < 3/2 := mem_openDisk.mp x.2
  simp only [real_smul_eq_mul, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, diskC, CollarWidth.round, zero_mul, sub_zero]
  linarith [abs_lt.mp (lt_of_le_of_lt h k) |>.1]

lemma root_sq (x : openDisk chartRadius) : square (rootAtC x) = 1 + diskC.scale • x.val :=
  square_sqrt _

lemma root_re_pos (x : openDisk chartRadius) : 0 < (rootAtC x).re := sqrt_re_pos (center_re_pos x)

lemma rootAtC_local : Holomorphic.IsLocalBiholomorph rootAtC := fun x => localBiholomorphAt_comp
  (localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk chartRadius))
      (diskC.affineEquiv 1).isLocalDiffeomorph x)
  (localBiholomorphAt_sqrt (center_re_pos x))

lemma root_norm_bounds (x : openDisk chartRadius) : 3/4 < ‖rootAtC x‖ ∧ ‖rootAtC x‖ < 5/4 := by
  have k := diskC.norm_affineEquiv_sub 1 x.val
  change ‖(1 : ℂ) + (1/16 : ℝ) • x.val -1‖ = (1/16 : ℝ)*_ at k
  have l : ‖square (rootAtC x)-1‖ < 1/8 := by rw [root_sq]; change ‖(1:ℂ)+(1/16:ℝ) • x.val-1‖ < _; rw [k]; linarith [show ‖x.val‖ < 3/2 from mem_openDisk.mp x.2]
  have E : |‖square (rootAtC x)‖-1| < 1/8 := by simpa only [norm_one] using lt_of_le_of_lt (abs_norm_sub_norm_le ..) l
  rw [square, norm_pow] at E; rcases abs_lt.mp E with ⟨h, k⟩; constructor <;> nlinarith [norm_nonneg (rootAtC x)]

lemma rootAtC_injective : Injective rootAtC := fun x y e => Subtype.ext <| (diskC.affineEquiv 1).injective
  ((root_sq x).symm.trans ((congrArg square e).trans (root_sq y)))

def positiveRootChart : DiskChart smoothStructure where
  collarWidth := thickness
  radius := chartRadius
  outerRadius_lt := diskWidth.breadth_lt
  map := ofComplex ∘ rootAtC
  localDiffeomorph := fun x => isLocalDiffeomorphAt_real (localBiholomorph_comp rootAtC_local localBiholomorph_ofComplex x)
  injective := isOpenEmbedding_ofComplex.injective.comp rootAtC_injective

def negatePlane : Diffeomorph complexModel complexModel ℂ ℂ ∞ where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg

def negativeRootChart : DiskChart smoothStructure where
  collarWidth := thickness
  radius := chartRadius
  outerRadius_lt := diskWidth.breadth_lt
  map := ofComplex ∘ (negatePlane ∘ rootAtC)
  localDiffeomorph := fun x => isLocalDiffeomorphAt_real (localBiholomorph_comp (localBiholomorph_comp rootAtC_local negatePlane.isLocalDiffeomorph) localBiholomorph_ofComplex x)
  injective := isOpenEmbedding_ofComplex.injective.comp (negatePlane.injective.comp rootAtC_injective)

lemma disjoint_root_charts :
    Disjoint (range positiveRootChart.map) (range negativeRootChart.map) := by
  apply disjoint_left.mpr; rintro x ⟨t, e⟩ ⟨u, rfl⟩
  have k : (rootAtC t).re = -(rootAtC u).re :=
    (congrArg Complex.re (show rootAtC t = -rootAtC u from isOpenEmbedding_ofComplex.injective
          e)).trans (Complex.neg_re _)
  linarith [root_re_pos t, root_re_pos u]

end

end OAI.Geometry.ExoticSphere.Lattice.Pants
