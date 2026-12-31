module

public import OAI.NumberTheory.Langlands.BTEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-!
# The BT metric

Triangle inequality by strike splitting. Topological properties.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {a b : ℝ}

theorem sqGap_div (x y : X) (ha : 0 < a) :
    sqGap x y / a = 2 * ∫ t in Ioi 0, gap x (shift y (a * t)) := by
  rw [integral_comp_mul_left_Ioi (fun t => gap x (shift y t)) 0 ha,
    sqGap, mul_zero, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem int_scaled (x y : X) (ha : 0 < a) :
    IntegrableOn (fun t => gap x (shift y (a * t))) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun t => gap x (shift y t)) 0 ha).mpr
    (integrableOn_gap_shift ..)

theorem sqGap_div_triangle (x y z : X) (ha : 0 < a) (hb : 0 < b) :
    sqGap x z / (a + b) ≤ sqGap x y / a + sqGap y z / b := by
  rw [sqGap_div _ _ (add_pos ha hb), sqGap_div _ _ ha, sqGap_div _ _ hb, ← mul_add,
    ← integral_add (int_scaled _ _ ha) (int_scaled _ _ hb)]
  gcongr ?_ * ?_
  apply integral_mono (int_scaled _ _ (add_pos ha hb))
    ((int_scaled _ _ ha).add (int_scaled _ _ hb))
  intro t
  simp only [Pi.add_apply]
  rw [← gap_shift_shift y (shift z (b * t)) (a * t), add_mul, add_comm (a * t),
    ← shift_shift]
  exact gap_triangle ..

theorem d₂_sq_div_triangle (x y z : X) (ha : 0 < a) (hb : 0 < b) :
    d₂ x z ^ 2 / (a + b) ≤ d₂ x y ^ 2 / a + d₂ y z ^ 2 / b := by
  have h := sqGap_div_triangle z y x hb ha
  rw [add_comm b a] at h
  simp only [d₂_sq, add_div]
  linarith [sqGap_div_triangle x y z ha hb]

theorem BT.le_add_of_sq_div {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u v : ℝ, 0 < u → 0 < v → c ^ 2 / (u + v) ≤ a ^ 2 / u + b ^ 2 / v) :
    c ≤ a + b := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have half : 0 < ε / 2 := half_pos hε
  have aux (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / (x + ε / 2) ≤ x := by
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hx half)]
    nlinarith
  have hu := add_pos_of_nonneg_of_pos ha half
  have hv := add_pos_of_nonneg_of_pos hb half
  have h' := (div_le_iff₀ (add_pos hu hv)).mp
    ((h _ _ hu hv).trans (add_le_add (aux _ ha) (aux _ hb)))
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith

theorem d₂_triangle (x y z : X) : d₂ x z ≤ d₂ x y + d₂ y z :=
  BT.le_add_of_sq_div (d₂_nonneg ..) (d₂_nonneg ..) (fun _ _ => d₂_sq_div_triangle x y z)

theorem sqrt_sqGap_triangle (x y z : X) :
    √(sqGap x z) ≤ √(sqGap x y) + √(sqGap y z) := by
  refine BT.le_add_of_sq_div (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
  intro a b ha hb
  simp only [Real.sq_sqrt (sqGap_nonneg ..)]
  exact sqGap_div_triangle _ _ _ ha hb

variable (X) in
/-- The canonical d₂ metric on X. -/
@[instance_reducible] def BT.metricSpace : MetricSpace X where
  dist := d₂
  dist_self := d₂_self
  dist_comm := d₂_comm
  dist_triangle := d₂_triangle
  eq_of_dist_eq_zero := d₂_eq_zero.mp

instance : @BTMetric X _ _ _ (BT.metricSpace X) := by
  let := BT.metricSpace X
  exact ⟨fun _ _ => rfl⟩

namespace BTMetric
variable [m : MetricSpace X] [BTMetric X]

variable (X) in
theorem metric_eq : m = BT.metricSpace X := by
  ext x y
  exact dist_eq_d₂ ..

theorem dist_sq (x y : X) : dist x y ^ 2 = sqGap x y + sqGap y x := by
  rw [dist_eq_d₂, d₂_sq]

theorem dist_sup_right_le (x y z : X) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂]; exact d₂_sup_right_le ..

theorem dist_inf_right_le (x y z : X) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂]; exact d₂_inf_right_le ..

theorem dist_chop_le (o x y : X) (t : ℝ) :
    dist (chop o x t) (chop o y t) ≤ dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂]; exact d₂_chop_le ..

theorem dist_shift_shift (x y : X) (t : ℝ) : dist (shift x t) (shift y t) = dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂_shift_shift]

theorem dist_shift_self (x : X) (t : ℝ) : dist (shift x t) x = √(BT.mass X) * |t| := by
  rw [dist_eq_d₂, d₂_shift_self]

theorem dist_shift_shift_self (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = √(BT.mass X) * |s - t| := by
  rw [dist_eq_d₂, d₂_shift_shift_self]

theorem dist_shift_left_sq (x y : X) (t : ℝ) :
    dist (shift x t) y ^ 2 = dist x y ^ 2 + 2 * t * (rk x - rk y) + BT.mass X * t ^ 2 := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂_shift_left_sq]

theorem dist_shift_right_sq (x y : X) (t : ℝ) :
    dist x (shift y t) ^ 2 = dist x y ^ 2 + 2 * t * (rk y - rk x) + BT.mass X * t ^ 2 := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂_shift_right_sq]

theorem rdist_le_dist (x y : X) : rdist x y ≤ √(BT.mass X) * dist x y := by
  rw [dist_eq_d₂]; exact rdist_le_d₂ ..

theorem gap_le_dist (x y : X) : gap x y ≤ √(BT.mass X) * dist x y :=
  (gap_le_rdist ..).trans (rdist_le_dist ..)

theorem abs_rk_sub_le_dist (x y : X) : |rk x - rk y| ≤ √(BT.mass X) * dist x y := by
  rw [dist_eq_d₂]; exact abs_rk_sub_le_d₂ ..

theorem dist_sup_add_dist_inf (x y u v : X) :
    dist (x ⊔ y) (u ⊔ v) ^ 2 + dist (x ⊓ y) (u ⊓ v) ^ 2 ≤
      dist x u ^ 2 + dist y v ^ 2 := by
  simp only [dist_eq_d₂]
  exact d₂_sup_add_d₂_inf ..

theorem dist_sup_inf (x y : X) : dist (x ⊔ y) (x ⊓ y) = dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂_sup_inf]

theorem dist_le_of_mem_Icc {x y a b : X} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist x y ≤ dist a b := by
  rw [dist_eq_d₂, dist_eq_d₂]
  exact d₂_le_of_mem_Icc hx hy

theorem isometry_shift (t : ℝ) : Isometry (fun x : X => shift x t) :=
  Isometry.of_dist_eq (fun _ _ => dist_shift_shift ..)

theorem lipschitz_rk : LipschitzWith (√(BT.mass X)).toNNReal (rk : X → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq]
  exact abs_rk_sub_le_dist ..

theorem continuous_rk : Continuous (rk : X → ℝ) := lipschitz_rk.continuous

theorem lipschitz_shift :
    LipschitzWith (1 + (√(BT.mass X)).toNNReal) (fun p : X × ℝ => shift p.1 p.2) := by
  apply LipschitzWith.uncurry (f := shift) (fun t => (isometry_shift t).lipschitzWith)
  intro x
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq, dist_shift_shift_self]

theorem continuous_shift : Continuous (fun p : X × ℝ => shift p.1 p.2) :=
  lipschitz_shift.continuous

theorem lipschitz_sup : LipschitzWith 2 (fun p : X × X => p.1 ⊔ p.2) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry (f := (· ⊔ ·))
  · intro z
    apply LipschitzWith.of_dist_le_mul
    simpa using fun x y => dist_sup_right_le x y z
  · intro z
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [sup_comm z x, sup_comm z y, NNReal.coe_one, one_mul]
    exact dist_sup_right_le ..

theorem lipschitz_inf : LipschitzWith 2 (fun p : X × X => p.1 ⊓ p.2) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry (f := (· ⊓ ·))
  · intro z
    apply LipschitzWith.of_dist_le_mul
    simpa using fun x y => dist_inf_right_le x y z
  · intro z
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [inf_comm z x, inf_comm z y, NNReal.coe_one, one_mul]
    exact dist_inf_right_le ..

variable (X) in
theorem topologicalLattice : TopologicalLattice X where
  continuous_sup := lipschitz_sup.continuous
  continuous_inf := lipschitz_inf.continuous

theorem continuous_gap : Continuous (fun p : X × X => gap p.1 p.2) :=
  (continuous_rk.comp continuous_fst).sub (continuous_rk.comp lipschitz_inf.continuous)

variable (X) in
theorem orderClosedTopology : OrderClosedTopology X where
  isClosed_le' := by
    simpa only [gap_eq_zero] using
      (isClosed_eq (continuous_gap (X := X)) (continuous_const (y := 0)))

theorem continuous_sqGap : Continuous (fun p : X × X => sqGap p.1 p.2) := by
  simp only [← d₂_sup_sq, ← dist_eq_d₂]
  exact (lipschitz_sup.continuous.dist continuous_snd).pow _

theorem continuous_rdist : Continuous (fun p : X × X => rdist p.1 p.2) :=
  continuous_gap.add (continuous_gap.comp (continuous_snd.prodMk continuous_fst))

theorem continuous_chop : Continuous (fun p : X × X × ℝ => chop p.1 p.2.1 p.2.2) := by
  have := topologicalLattice X
  unfold chop
  apply Continuous.sup
  · exact continuous_snd.fst.inf
      (continuous_shift.comp (continuous_fst.prodMk continuous_snd.snd))
  · exact continuous_shift.comp (continuous_fst.prodMk continuous_snd.snd.neg)

end BTMetric
end OAI.NumberTheory.Langlands
