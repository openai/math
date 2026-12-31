module

public import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Busemann cocycles

Convergence, two-sided bounds, convexity, Lipschitz estimates.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X]

def Q (ξ : Tits X) (o z : X) (t : ℝ) : ℝ :=
  (dist z (ξ.ray o t) ^ 2 - t ^ 2 * dist ξ 0 ^ 2) / (2 * t)

lemma exists_tendsto_dist_sub (ξ : Tits X) (o z : X) :
    ∃ a : ℝ,
      Tendsto (fun t ↦ dist z (ξ.ray o t) - t * dist ξ 0) atTop (𝓝 a) ∧
      (∀ t : ℝ, 0 ≤ t → a ≤ dist z (ξ.ray o t) - t * dist ξ 0) := by
  let f (t : ℝ) := dist z (ξ.ray o t) - t * dist ξ 0
  let S := f '' Ici 0
  have hb : BddBelow S := by
    use -dist o z
    rintro _ ⟨t, ht, rfl⟩
    have h := dist_triangle o z (ξ.ray o t)
    rw [dist_comm, dist_ray_base _ _ ht] at h
    dsimp [f]
    linarith
  have hl (t : ℝ) (ht : 0 ≤ t) : sInf S ≤ f t :=
    csInf_le hb ⟨t, ht, rfl⟩
  refine ⟨sInf S, tendsto_order.mpr ⟨?_, ?_⟩, hl⟩
  · intro b hb
    filter_upwards [eventually_ge_atTop 0] with t ht using hb.trans_le (hl t ht)
  · intro b hb
    have hS : S.Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := exists_lt_of_csInf_lt hS hb
    filter_upwards [eventually_ge_atTop s] with t ht
    have hs : 0 ≤ s := hs
    have h := dist_triangle z (ξ.ray o s) (ξ.ray o t)
    rw [dist_ray _ _ hs (hs.trans ht), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)] at h
    dsimp [f] at hs'
    linarith

variable {t : ℝ}

lemma tendsto_Q_of_dist_sub (ξ : Tits X) (o z : X) {a : ℝ}
    (h : Tendsto (fun t ↦ dist z (ξ.ray o t) - t * dist ξ 0) atTop (𝓝 a)) :
    Tendsto (ξ.Q o z) atTop (𝓝 (a * dist ξ 0)) := by
  have he : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := (h.mul_const (dist ξ 0)).add (((h.pow 2).const_mul (1/2)).mul he)
  rw [mul_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold Q
  field_simp
  ring

lemma tendsto_Q (ξ : Tits X) (o z : X) :
    Tendsto (ξ.Q o z) atTop (𝓝 (ξ.busemann o z)) := by
  obtain ⟨a, ha, _⟩ := ξ.exists_tendsto_dist_sub o z
  have h := ξ.tendsto_Q_of_dist_sub o z ha
  change Tendsto _ _ (𝓝 (limUnder atTop (ξ.Q o z)))
  rwa [h.limUnder_eq]

lemma tendsto_dist_sub (ξ : Tits X) (o z : X) :
    Tendsto (fun t ↦ (dist z (ξ.ray o t) - t * dist ξ 0) * dist ξ 0)
      atTop (𝓝 (ξ.busemann o z)) := by
  obtain ⟨a, ha, _⟩ := ξ.exists_tendsto_dist_sub o z
  rw [tendsto_nhds_unique (ξ.tendsto_Q o z) (ξ.tendsto_Q_of_dist_sub o z ha)]
  exact ha.mul_const _

lemma busemann_le_dist_sub (ξ : Tits X) (o z : X) (ht : 0 ≤ t) :
    ξ.busemann o z ≤ (dist z (ξ.ray o t) - t * dist ξ 0) * dist ξ 0 := by
  obtain ⟨a, ha, ha'⟩ := ξ.exists_tendsto_dist_sub o z
  rw [tendsto_nhds_unique (ξ.tendsto_Q o z) (ξ.tendsto_Q_of_dist_sub o z ha)]
  exact mul_le_mul_of_nonneg_right (ha' t ht) dist_nonneg

lemma busemann_le_Q (ξ : Tits X) (o z : X) (ht : 0 < t) :
    ξ.busemann o z ≤ ξ.Q o z t := by
  refine (ξ.busemann_le_dist_sub o z ht.le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith [sq_nonneg (dist z (ξ.ray o t) - t * dist ξ 0)]

lemma busemann_ray (ξ : Tits X) (x : X) (ht : 0 ≤ t) :
    ξ.busemann x (ξ.ray x t) = -t * dist ξ 0 ^ 2 := by
  refine tendsto_nhds_unique (tendsto_dist_sub ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [dist_ray _ _ ht (ht.trans hu), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

@[simp] lemma busemann_self (ξ : Tits X) (o : X) :
    ξ.busemann o o = 0 := by
  simpa using ξ.busemann_ray o (le_refl 0)

@[simp] lemma zero_busemann (o z : X) :
    (0 : Tits X).busemann o z = 0 :=
  tendsto_nhds_unique (tendsto_dist_sub ..) (by simp)

variable [CAT0 X]

lemma Q_le (ξ : Tits X) (o z : X) (ht : 0 < t) :
    ξ.Q o z t ≤ ξ.busemann o z + dist o z ^ 2 / (2 * t) := by
  apply ge_of_tendsto ((ξ.tendsto_Q o z).add_const _)
  filter_upwards [eventually_ge_atTop t] with s hts
  have hs := ht.trans_le hts
  have h := dist_interp_sq_le o (ξ.ray o s) z (div_nonneg ht.le hs.le)
    ((div_le_one hs).mpr hts)
  rw [interp_ray_div _ _ ht.le hts, dist_comm o (ξ.ray o s), dist_ray_base _ _ hs.le,
    dist_comm (ξ.ray o t), dist_comm (ξ.ray o s)] at h
  unfold Q
  field_simp at h ⊢
  linarith [mul_nonneg ht.le (sq_nonneg (dist o z))]

lemma dist_ray_sq_le (ξ : Tits X) (x z : X) (ht : 0 ≤ t) :
    dist (ξ.ray x t) z ^ 2 ≤
      dist x z ^ 2 + 2 * t * ξ.busemann x z + t ^ 2 * dist ξ 0 ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := ξ.Q_le x z ht
  unfold Q at h
  field_simp at h
  rw [dist_comm]
  linarith

lemma busemann_interp_le (ξ : Tits X) (o x y : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ξ.busemann o (interp x y t) ≤ (1-t) * ξ.busemann o x + t * ξ.busemann o y := by
  refine le_of_tendsto_of_tendsto (tendsto_dist_sub ..)
    (((ξ.tendsto_dist_sub o x).const_mul _).add ((ξ.tendsto_dist_sub o y).const_mul _)) ?_
  filter_upwards with s
  linarith [mul_le_mul_of_nonneg_right (dist_interp_le x y (ξ.ray o s) ht ht')
    (show 0 ≤ dist ξ 0 from dist_nonneg)]

lemma busemann_quadrilateral (ξ η : Tits X) (o p x y : X) :
    ξ.busemann o x - ξ.busemann o y - (η.busemann p x - η.busemann p y) ≤
      dist x y * dist ξ η := by
  refine le_of_tendsto_of_tendsto
    (((ξ.tendsto_Q o x).sub (ξ.tendsto_Q o y)).sub
      ((η.tendsto_Q p x).sub (η.tendsto_Q p y)))
    ((ξ.tendsto_ratio η o p).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold Q
  field_simp
  have h := CAT0.quadrilateral x y (η.ray p t) (ξ.ray o t)
  rw [dist_comm (η.ray p t)] at h
  linarith

lemma busemann_sub (ξ : Tits X) (o x y : X) :
    ξ.busemann o y - ξ.busemann o x = ξ.busemann x y := by
  have h := ξ.busemann_quadrilateral ξ o x y x
  have h' := ξ.busemann_quadrilateral ξ x o y x
  rw [busemann_self, dist_self] at h h'
  linarith

lemma busemann_add (ξ : Tits X) (o x y : X) :
    ξ.busemann o x + ξ.busemann x y = ξ.busemann o y := by
  rw [← ξ.busemann_sub o x y]
  ring

lemma busemann_comm (ξ : Tits X) (x y : X) :
    ξ.busemann x y = -ξ.busemann y x := by
  rw [eq_neg_iff_add_eq_zero, busemann_add, busemann_self]

lemma busemann_ray' (ξ : Tits X) (o x : X) (ht : 0 ≤ t) :
    ξ.busemann o (ξ.ray x t) = ξ.busemann o x - t * dist ξ 0 ^ 2 := by
  rw [← ξ.busemann_add o x, busemann_ray _ _ ht]
  ring

lemma abs_busemann_sub (ξ η : Tits X) (x y : X) :
    |ξ.busemann x y - η.busemann x y| ≤ dist x y * dist ξ η := by
  have h := ξ.busemann_quadrilateral η x x y x
  have h' := ξ.busemann_quadrilateral η x x x y
  rw [dist_comm y] at h
  rw [busemann_self, busemann_self] at h h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_busemann (ξ : Tits X) (x y : X) :
    |ξ.busemann x y| ≤ dist x y * dist ξ 0 := by
  simpa using ξ.abs_busemann_sub 0 x y

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.busemann {ι : Type*} {l : Filter ι}
    {ξ : ι → Tits X} {ξ₀ : Tits X} {x y : ι → X} {x₀ y₀ : X}
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ (ξ i).busemann (x i) (y i)) l (𝓝 (ξ₀.busemann x₀ y₀)) := by
  have h := ((hx.dist hy).mul (hξ.dist tendsto_const_nhds (b := ξ₀))).add
    (((hx.dist tendsto_const_nhds (b := x₀)).add
      ((tendsto_const_nhds (x := y₀)).dist hy)).mul_const (dist ξ₀ 0))
  simp only [dist_self, add_zero, zero_mul, mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) h
  refine (dist_triangle _ (ξ₀.busemann (x i) (y i)) _).trans
    (add_le_add (abs_busemann_sub ..) ?_)
  rw [Real.dist_eq, ← busemann_add ξ₀ (x i) x₀, add_sub_assoc,
    busemann_sub, add_mul]
  exact (abs_add_le ..).trans (add_le_add (abs_busemann ..) (abs_busemann ..))

lemma eq_ray (ξ : Tits X) (x y : X) (ht : 0 ≤ t)
    (h : dist x y ≤ t * dist ξ 0) (hb : ξ.busemann x y ≤ -t * dist ξ 0 ^ 2) :
    y = ξ.ray x t := by
  rw [eq_comm, ← dist_le_zero]
  apply le_of_sq_le_sq _ le_rfl
  linarith [ξ.dist_ray_sq_le x y ht, pow_le_pow_left₀ dist_nonneg h 2,
    mul_le_mul_of_nonneg_left hb ht]

/-- Firm ray contraction. -/
lemma dist_ray_ray_sq_le (ξ : Tits X) (x y : X) {s : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (ξ.ray x s) (ξ.ray y t) ^ 2 ≤
      dist x y ^ 2 + 2 * (s-t) * ξ.busemann x y + (s-t) ^ 2 * dist ξ 0 ^ 2 := by
  have h := ξ.dist_ray_sq_le x (ξ.ray y t) hs
  rw [dist_comm x, busemann_ray' _ _ _ ht] at h
  have h' := ξ.dist_ray_sq_le y x ht
  rw [dist_comm y, busemann_comm ξ y x] at h'
  linarith

end OAI.NumberTheory.Langlands.Tits
