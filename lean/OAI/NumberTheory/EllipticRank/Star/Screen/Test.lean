module

public import OAI.NumberTheory.EllipticRank.Star.Screen.Margin
public import OAI.NumberTheory.EllipticRank.Star.Screen.Cube
import OAI.NumberTheory.RankCircuits.Bose.Assembly

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Screen
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor WireGeometry Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.RankCircuits
attribute [local instance] loftDec
open scoped RealInnerProductSpace
variable {S ι I : Type} [Fintype ι] [Fintype I] {W : Finset S → ℝ} {p : Rate W}

/-- For Euclidean E, pseudometric d and positive a: a full flat through a
screen and an orthogonal point of height a.
Final parameter normalized to 1 at that point. -/
def Pillar {E : Type} [NormedAddCommGroup E] (d : S → S → ℝ)
    (f : E → S) (w : S) (a : ℝ) : Prop :=
  ∃ g : E → ℝ → S, (∀ x, g x 0 = f x) ∧ g 0 1 = w ∧
    ∀ x t y u, d (g x t) (g y u) ^ 2 = dist x y ^ 2 + (t-u)^2 * a^2

private lemma Pillar.money {f : Box ι → S} {w : S} {a : ℝ}
    (h : Pillar p.d f w a) (ha : 0 < a)
    (s : Finset (Box ι)) (hs : s.Nonempty) :
    W (s.image f) = gwidth (floor s) ∧
    W (insert w (s.image f)) = gwidth (tent s a) := by
  obtain ⟨g,g0,g1,gd⟩ := h
  let σ (x : Loft ι) := g (base x) (x none / a)
  have iso (x y : Loft ι) : p.d (σ x) (σ y) = dist x y := by
    apply (sq_eq_sq₀ (p.d_nonneg ..) dist_nonneg).mp
    rw [gd, loft_dist, ←sub_div, div_pow, div_mul_cancel₀ _ (by positivity)]
  have e : (floor s).image σ = s.image f := by
    simp [floor, Finset.image_image, Function.comp_def, σ, g0]
  constructor
  · rw [←e]
    exact Bose.width_formula p σ iso _ (hs.image _)
  · rw [←Bose.width_formula p σ iso _ (show (tent s a).Nonempty from Finset.insert_nonempty ..),
      tent, Finset.image_insert, e, show σ (pair a 0) = w by simp [σ,ha.ne',g1]]

private lemma pair_dist (x y : Box ι) (a b : ℝ) :
    dist (pair a x) (pair b y)^2 = dist x y ^ 2 + (a-b)^2 :=
  loft_dist ..

omit [Fintype ι] in
private lemma pair_zero : pair (ι:=ι) 0 0 = 0 := by
  ext (_|_) <;> rfl

private lemma pair_norm (x : Box ι) (a : ℝ) :
    ‖pair a x‖^2 = ‖x‖^2 + a^2 := by
  simpa [pair_zero] using pair_dist x 0 a 0

private lemma Pillar.offset {f : Loft ι → S} {w : S} {a : ℝ}
    (h : Pillar p.d f w a) (L : Loft ι ≃ₗᵢ[ℝ] Loft ι) (r : ℝ) :
    Pillar p.d (fun x => f (L (pair r x))) w (Real.sqrt (r^2 + a^2)) := by
  obtain ⟨g,g0,g1,gd⟩ := h
  refine ⟨fun x t => g (L (pair (r-t*r) x)) t, by simp [g0], by simp [g1,pair_zero], ?_⟩
  intro x t y u
  rw [gd, L.dist_map, pair_dist, Real.sq_sqrt (by positivity)]
  ring

private lemma maximize {f : Loft ι → S}
    (hf : ∀ x y, p.d (f x) (f y) = dist x y) (z : S) {K : ℝ} (hK : 1 < K) :
    ∃ L : Loft ι ≃ₗᵢ[ℝ] Loft ι, ∃ r : ℝ, ∀ x : Loft ι,
      p.d (f x) z ^ 2 - K*‖x‖^2 ≤ p.d (f (L (pair r 0))) z ^ 2 - K*r^2 := by
  let d := p.d (f 0) z
  let g (x : Loft ι) := p.d (f x) z ^ 2 - K*‖x‖^2
  have gc : Continuous g := by
    have hl : LipschitzWith 1 (fun x => p.d (f x) z) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← hf, abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add.mpr (p.d_triangle ..),
        by rw [p.d_comm (f x) (f y)]; exact sub_le_iff_le_add.mpr (p.d_triangle ..)⟩
    exact (hl.continuous.pow 2).sub (continuous_const.mul (continuous_norm.pow 2))
  have hd : 0 ≤ d := p.d_nonneg ..
  have kp := sub_pos.mpr hK
  let B := 2*d / (K-1)
  have ho : (0 : Loft ι) ∈ Metric.closedBall 0 B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨y, -, my⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,ho⟩ gc.continuousOn
  have e : ‖pair (ι:=ι) ‖y‖ 0‖ = ‖y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [pair_norm])
  refine ⟨(ℝ ∙ ((pair ‖y‖ 0) - y))ᗮ.reflection, ‖y‖, ?_⟩
  intro x
  rw [Submodule.reflection_sub e]
  change g x ≤ g y
  rcases le_total ‖x‖ B with hx | hx
  · exact my (by simpa)
  · refine le_trans ?_ (my ho)
    have h : p.d (f x) z ≤ ‖x‖ + d := by simpa [hf] using p.d_triangle (f x) (f 0) z
    dsimp [g]
    rw [norm_zero]
    change _ ≤ d^2 - K*0^2
    linear_combination pow_le_pow_left₀ (p.d_nonneg ..) h 2 +
      ‖x‖ * (div_le_iff₀ kp).mp hx

variable [Price.Geometry]

private lemma still {f : Box ι → S} (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    {z : S} {K : ℝ} (h : ∀ x, p.d (f x) z ^ 2 - p.d (f 0) z ^ 2 ≤ K * ‖x‖ ^ 2) :
    Stationary p f z := by
  have lo (x : Box ι) :
      -(K * ‖x‖ ^ 2) ≤ p.d (f x) z ^ 2 - p.d (f 0) z ^ 2 := by
    have b : Between p.d (f x) (f (-x)) (f 0) (1/2) := by
      simp only [Between, hf, dist_eq_norm, sub_neg_eq_add, sub_zero, zero_add,
        ←two_smul ℝ, norm_smul]
      norm_num; ring
    have hh := Price.Geometry.cat p ⟨by norm_num, by norm_num⟩ b z
    have hn := h (-x)
    rw [norm_neg] at hn
    linarith only [hh, hn, sq_nonneg (p.d (f x) (f (-x)))]
  refine ⟨hf, fun x => ?_⟩
  have t : Tendsto (fun t => K * ‖t • x‖ ^ 2 / t) sliver (𝓝 0) := by
    have : Tendsto (fun t => K * ‖x‖ ^ 2 * t) sliver (𝓝 0) := by
      have id0 : Tendsto (fun t => t) sliver (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using id0.const_mul (K * ‖x‖ ^ 2)
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (neg_zero (G := ℝ) ▸ t.neg) t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (lo _) (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_le_div_of_nonneg_right (h _) (le_of_lt ht)

variable [Nonempty I]

private lemma detect {f : Box ι → S} {z : S} (hf : Stationary p f z) {w : I → S}
    (free : W (insert z (Finset.univ.image w)) ≤ W (Finset.univ.image w))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (hp : ∀ i, Pillar p.d f (w i) (a i))
    (hd : 0 < p.d (f 0) z) :
    p.d (f 0) z ^ (Fintype.card ι + 1) ≤ ∑ i, a i ^ (Fintype.card ι + 1) := by
  apply Cube.amplification _ hd a ha
  intro r
  let s := Cube.corners ι r
  have hs : s.Nonempty := Cube.corners_ne ..
  let i₀ : I := Classical.arbitrary _
  have money (i) := (hp i).money (ha i) s hs
  unfold Cube.gain
  rw [←(money i₀).1]
  refine le_trans (sub_le_sub_right (hf.width hd rfl s) _) ?_
  refine (free_shadow p (hs.image _) Finset.univ_nonempty w z free).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (· - _) (money i).2

/-- The free hull cantilevers by factor at most the card root, close to
one for fixed cardinality with
high-dimensional orthogonal directions. -/
theorem test {ρ : ℝ} (hρ : 1 < ρ)
    (hn : Fintype.card I ≤ ρ ^ (Fintype.card ι + 1))
    {z : S} {w : I → S}
    (free : W (insert z (Finset.univ.image w)) ≤ W (Finset.univ.image w))
    (f : Loft ι → S) (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i, ∃ a ∈ Set.Ioc (0:ℝ) A, Pillar p.d f (w i) a) :
    p.d (f 0) z ≤ ρ * A := by
  choose a ha hp using hp
  obtain ⟨L,r,m⟩ := maximize hf z (show 1 < ρ^2 from one_lt_pow₀ hρ (by decide))
  let g (x : Box ι) := f (L (pair r x))
  have flat (x y) : p.d (g x) (g y) = dist x y := by
    apply (sq_eq_sq₀ (p.d_nonneg ..) dist_nonneg).mp
    simp [g, hf, pair_dist]
  have stat : Stationary p g z := by
    apply still (K := ρ^2) flat
    intro x
    dsimp [g]
    have h := m (L (pair r x))
    rw [L.norm_map, pair_norm] at h
    linarith only [h]
  let B := Real.sqrt (r^2 + A^2)
  let b (i : I) := Real.sqrt (r^2 + a i^2)
  have hb (i) : 0 < b i := by have := (ha i).1; dsimp [b]; positivity
  have ups (i) : b i ≤ B :=
    Real.sqrt_le_sqrt (by gcongr; exact (ha i).1.le; exact (ha i).2)
  have hρ0 := zero_lt_one.trans hρ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have detect' : p.d (g 0) z ≤ ρ * B := by
    rcases (p.d_nonneg (g 0) z).eq_or_lt with e | dpos
    · rw [← e]
      positivity
    apply le_of_pow_le_pow_left₀ (n := Fintype.card ι + 1) (by simp) (by positivity)
    refine (detect stat free b hb (fun i => (hp i).offset L r) dpos).trans ?_
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb i).le (ups i) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
    gcongr
  have d2 := pow_le_pow_left₀ (p.d_nonneg ..) detect' 2
  rw [mul_pow, show B^2 = _ from Real.sq_sqrt (by positivity)] at d2
  have m0 := m 0
  rw [norm_zero] at m0
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  dsimp [g] at d2
  rw [mul_pow]
  linarith only [m0,d2]
