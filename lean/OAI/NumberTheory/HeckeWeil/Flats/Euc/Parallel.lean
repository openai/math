module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Cube

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Filter Topology

variable {k : ℕ} {S : Type}

/-- Two Euclidean charts, a bounded distance apart. -/
structure Strip (p : Price ℚ S) (f g : Space k → S) : Prop where
  front (x y) : p.d (f x) (f y) = dist x y
  back (x y) : p.d (g x) (g y) = dist x y
  width (x) : p.d (f x) (g x) ≤ 1

open AffineMap

lemma priced_between {p : Price ℚ S} {f : Space k → S}
    (h : ∀ x y, p.d (f x) (f y) = dist x y)
    (x y : Space k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Between p.d (f x) (f y) (f (lineMap x y t)) t := by
  constructor
  · rw [h, h, dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht.1]
  · rw [h, h, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

namespace Strip

variable [Laws] {p : Price ℚ S} {f g : Space k → S} (s : Strip p f g)
include s

/-- A half of cross-distance translation invariance: apply convexity between here and a very
distant translate (where the cross distance is still bounded). -/
lemma drift (x y z : Space k) : p.d (f (x + z)) (g (y + z)) ≤ p.d (f x) (g y) := by
  suffices h : p.d (f (x + z)) (g (y + z)) ≤
      (1 - 0) * p.d (f x) (g y) + 0 * (1 + dist x y) by simpa using h
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (((tendsto_const_nhds.sub l).mul tendsto_const_nhds).add
    (l.mul tendsto_const_nhds))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  let v := t⁻¹ • z
  have eq (a : Space k) : a + z = lineMap a (a + v) t := by
    simp [lineMap_apply, v, smul_smul, ht.1.ne', add_comm]
  have ti := Set.Ioc_subset_Icc_self ht
  rw [eq, eq]
  apply ((wl p).convex _ _ _ _ _ _ _ ti
    (priced_between s.front _ _ ti) (priced_between s.back _ _ ti)).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ti.1)
  simpa [s.back] using (d_tri p (f (x + v)) (g (x + v)) (g (y + v))).trans
    (add_le_add (s.width _) le_rfl)

lemma drift_eq (x y z : Space k) : p.d (f (x + z)) (g (y + z)) = p.d (f x) (g y) :=
  le_antisymm (s.drift ..) (by simpa using s.drift (x + z) (y + z) (-z))

lemma closest : ∃ o, ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y) := by
  have c : LipschitzWith 1 (fun x => p.d (f 0) (g x)) := by
    refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← s.back, abs_le]
    constructor <;>
      linarith [d_tri p (f 0) (g x) (g y), d_tri p (f 0) (g y) (g x), d_comm p (g x) (g y)]
  have zero : (0 : Space k) ∈ Metric.closedBall 0 2 := by simp
  obtain ⟨o, _, h⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨_, zero⟩ c.continuous.continuousOn
  refine ⟨o, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 2
  · exact h hy
  · apply (h zero).trans
    rw [Metric.mem_closedBall, ← s.back] at hy
    linarith [d_tri p (g y) (f 0) (g 0), d_comm p (f 0) (g y), s.width 0]

variable {o : Space k}

/-- Translating coordinates on the second chart by `o` we have corresponding points mutually
nearest (by translation invariance). Get at least the Euclidean diagonal length by CAT
looking at points a small way along the segment in the second chart. -/
lemma separation (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y)) (x y : Space k) :
    p.d (f 0) (g o) ^ 2 + dist x y ^ 2 ≤ p.d (f x) (g (o + y)) ^ 2 := by
  rw [← s.drift_eq x (o + y) (-x), add_neg_cancel]
  have d : dist x y = dist o (o + y + -x) := by
    rw [dist_comm, dist_eq_norm, add_assoc]; simp [sub_eq_add_neg]
  rw [d, ← s.back]
  generalize o + y + -x = a
  rw [← one_mul (p.d (g o) (g a) ^ 2), ← sub_zero (1 : ℝ)]
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto (tendsto_const_nhds.add ((tendsto_const_nhds.sub l).mul tendsto_const_nhds))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have ti := Set.Ioc_subset_Icc_self ht
  have cmp := d_cmp p ti (priced_between s.back o a ti) (f 0)
  rw [d_comm, d_comm _ _ (f 0), d_comm _ _ (f 0)] at cmp
  apply le_of_mul_le_mul_left _ ht.1
  linear_combination cmp + pow_le_pow_left₀ (d_nn ..) (h (lineMap o a t)) 2

/-- Exact Euclidean diagonal, by bounding sum of squares of both diagonals. -/
lemma cross (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y)) (x y : Space k) :
    p.d (f x) (g (o + y)) ^ 2 = p.d (f 0) (g o) ^ 2 + dist x y ^ 2 := by
  have a z : p.d (f z) (g (o + z)) = p.d (f 0) (g o) := by simpa using s.drift_eq 0 o z
  have q := d_quad p (f x) (g (o + y)) (f y) (g (o + x))
  rw [s.front, s.back, d_comm p _ (f y), a, a, dist_add_left, dist_comm y x] at q
  have yy := s.separation h y x
  rw [dist_comm] at yy
  linarith [s.separation h x y]

/-- Charts must coincide up to translation (in wire distances), else we'd have a cube in one
higher dimension. -/
lemma meet (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y))
    (short : ¬ Flat (k + 1)) :
    p.d (f 0) (g o) = 0 := by
  let d := p.d (f 0) (g o)
  by_contra! bad
  have pos : 0 < d := lt_of_le_of_ne' (d_nn ..) bad
  let w (a : Finset (Fin (k + 1))) : Space k :=
    WithLp.toLp 2 fun i => corner a i.succ
  let place (a : Finset (Fin (k + 1))) :=
    if 0 ∈ a then f (d • w a) else g (o + d • w a)
  apply short (cube ((p.pull place).scale d⁻¹ (by positivity)) _)
  intro a b
  apply (sq_eq_sq₀ (d_nn ..) dist_nonneg).mp
  rw [Price.d_scale, Price.d_pull, mul_pow, inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  have e : dist (d • w a) (d • w b) ^ 2 =
      d ^ 2 * ∑ i : Fin k, dist (corner a i.succ) (corner b i.succ) ^ 2 := by
    rw [dist_smul₀, Real.norm_of_nonneg pos.le, mul_pow, EuclideanSpace.dist_sq_eq]
  rw [mul_add, ← e]
  unfold place
  split_ifs with ha hb hb
  · rw [s.front]; simp [corner, ha, hb]
  · rw [s.cross h]
    congr 1
    norm_num [corner, ha, hb, d, Real.dist_eq]
  · rw [d_comm, s.cross h, dist_comm (d • _)]
    congr 1
    norm_num [corner, ha, hb, d, Real.dist_eq]
  · rw [s.back]; simp [corner, ha, hb]

lemma displacement (short : ¬ Flat (k + 1)) :
    ∃ o : Space k, ∀ y, p.d (f 0) (g y) = dist o y := by
  obtain ⟨o, h⟩ := s.closest
  have e := s.meet h short
  refine ⟨o, fun y => ?_⟩
  rw [← s.back]
  linarith [d_tri p (f 0) (g o) (g y), d_tri p (g o) (f 0) (g y), d_comm p (f 0) (g o)]

end Strip

/-- Signed coordinate displacement by `l` (`true` for negative direction). -/
def lamp (l : ℝ) (a : Axis k) : Space k :=
  (if a.1 then -l else l) • unit a.2

/-- Picking probe according to a largest coordinate of the displacement. -/
lemma Strip.lit [Laws] {p : Price ℚ S} {f g : Space k → S}
    (s : Strip p f g) (k0 : 1 ≤ k) (short : ¬ Flat (k + 1)) (l : ℝ) :
    ∃ a, p.d (f 0) (g 0) + k * l ≤ k * p.d (f 0) (g (lamp l a)) := by
  obtain ⟨o, h⟩ := s.displacement short
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i, _, mx⟩ := Finset.univ.exists_max_image (fun i => ‖o i‖) Finset.univ_nonempty
  have b : ‖o‖ ≤ k * |o i| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (mx j hj) 2)).trans
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast k0])
      (sq_nonneg _)
  refine ⟨(decide (0 ≤ o i), i), ?_⟩
  rw [h, h, dist_zero_right]
  apply (add_le_add b le_rfl).trans
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (PiLp.dist_apply_le _ _ i)) (by positivity)
  rw [lamp, smul_unit]
  simp only [decide_eq_true_eq, PiLp.single_eq_same, Real.dist_eq]
  clear h b mx
  split_ifs <;> grind

end OAI.NumberTheory.HeckeWeil.Flats.Euc
