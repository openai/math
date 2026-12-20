module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Interface

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Screen
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor WireGeometry Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis

abbrev Rate {S : Type} (W : Finset S → ℝ) := Price W (trivAV ℚ)
abbrev sliver : Filter ℝ := 𝓝[>] 0

variable [Price.Geometry]
variable {S E : Type} {W : Finset S → ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma quad (r : Rate W) (A p B q : S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    r.d A q ^ 2 + r.d B p ^ 2 - r.d p q ^ 2 -
        (b/a * r.d p A ^ 2 + a/b * r.d q B ^ 2) ≤
      r.d A B ^ 2 := by
  let t := b / (a+b)
  have ht : 0 < t := by unfold t; positivity
  have hlt : t < 1 := (div_lt_one (by positivity : 0 < a+b)).mpr (by linarith)
  obtain ⟨_, s, hs, hm⟩ := Price.Geometry.insert_many r
    (fun _ : Unit => q) (fun _ => A) (fun _ => t) fun _ => ⟨ht.le, hlt.le⟩
  let m := Sum.inr (α := S) ()
  have h (z : S) :
      s.d m (.inl z) ^ 2 ≤ (1-t)*r.d q z ^ 2 + t*r.d A z ^ 2 -
        t*(1-t)*r.d A q ^ 2 := by
    rw [r.d_comm A q]
    simpa only [hs.d] using Price.Geometry.cat s ⟨ht.le, hlt.le⟩ (hm ()) (.inl z)
  have tr : r.d B p ≤ s.d m (.inl B) + s.d m (.inl p) := by
    rw [←hs.d, s.d_comm m (.inl B)]
    exact s.d_triangle ..
  rw [r.d_comm p A, r.d_comm p q]
  have h' := sub_pos.mpr hlt
  have w₁ : t*(1-t)*(b/a) = t^2 := by unfold t; field_simp; ring
  have w₂ : t*(1-t)*(a/b) = (1-t)^2 := by unfold t; field_simp; ring
  apply le_of_mul_le_mul_left _ (mul_pos ht h')
  linear_combination
    (1-t) * h B + t * h p +
    (t*(1-t)) * pow_le_pow_left₀ (r.d_nonneg ..) tr 2 +
    sq_nonneg ((1-t)*s.d m (.inl B) - t*s.d m (.inl p)) -
    (r.d A p ^ 2) * w₁ - (r.d q B ^ 2) * w₂

structure Stationary (r : Rate W) (f : E → S) (z : S) : Prop where
  flat (x y) : r.d (f x) (f y) = dist x y
  still (x : E) : Tendsto
    (fun t : ℝ => (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2) / t)
    sliver (𝓝 0)

def Ray (r : Rate W) (f : E → S) (z : S) (x : E) (a : ℝ) (A : ℝ → S) : Prop :=
  ∀ᶠ t in sliver, Between r.d (f (t • x)) z (A t) (t*a)

omit [Price.Geometry] in
lemma ev_unit {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ t in sliver, t*a ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id) |>.mul_const a)).eventually
      (gt_mem_nhds (show (0:ℝ)*a < 1 by simp))] with t ht ht'
  exact ⟨mul_nonneg (le_of_lt ht) ha, le_of_lt ht'⟩

namespace Stationary

variable {r : Rate W} {f : E → S} {z : S} {x y : E} {a b : ℝ} {A B : ℝ → S}
  (h : Stationary r f z)

omit [Price.Geometry] in
private lemma tid : Tendsto (fun t => t) sliver (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

include h

omit [Price.Geometry] in
private lemma value (x : E) :
    Tendsto (fun t : ℝ => r.d (f (t • x)) z ^ 2) sliver (𝓝 (r.d (f 0) z ^ 2)) := by
  convert! (tid.mul (h.still x)).add_const (r.d (f 0) z ^ 2) |>.congr' _ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    field_simp
    ring

private lemma to_base (ha : 0 ≤ a) (hA : Ray r f z x a A) (y : E) :
    Tendsto (fun t => r.d (A t) (f (t • y)) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
  let U (y : E) (t : ℝ) :=
    (1-t*a)*dist x y ^ 2 +
    a*((r.d (f (t • y)) z ^ 2 - r.d (f 0) z ^ 2)/t -
       (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2)/t) +
    a^2 * r.d (f (t • x)) z ^ 2
  have limit (y : E) : Tendsto (U y) sliver
      (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
    convert! ((((tid.mul_const a).const_sub 1).mul_const (dist x y ^ 2)).add
      (((h.still y).sub (h.still x)).const_mul a)).add
        ((h.value x).const_mul (a^2)) using 2
    ring
  have upper (y : E) :
      ∀ᶠ t in sliver, r.d (A t) (f (t • y)) ^ 2 / t ^ 2 ≤ U y t := by
    filter_upwards [hA, self_mem_nhdsWithin, ev_unit ha] with t ht ht0 ht1
    change 0 < t at ht0
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Price.Geometry.cat r ht1 ht _).trans_eq ?_
    rw [r.d_comm z, h.flat, dist_smul₀, Real.norm_of_nonneg ht0.le]
    dsimp [U]; field_simp; ring
  let y' := x - (y - x)
  have e : dist x y' = dist x y := by
    rw [dist_comm x y]
    simp [y', dist_eq_norm]
  have e' : dist y y' = 2 * dist x y := by
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm, show y - y' = (2:ℝ) • (y-x) by
      dsimp [y']; rw [two_smul]; abel, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have lower :
      Tendsto (fun t => 2 * (dist x y ^ 2 + a ^ 2 * r.d (f (t • x)) z ^ 2) - U y' t)
        sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
    convert! ((((h.value x).const_mul (a^2)).const_add (dist x y ^ 2)).const_mul 2).sub
      (limit y') using 2
    rw [e]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (limit y) _ (upper y)
  filter_upwards [upper y', hA, self_mem_nhdsWithin] with t hU ht ht0
  change 0 < t at ht0
  have bet : Between r.d (f (t • y)) (f (t • y')) (f (t • x)) (1/2) := by
    simp only [Between, h.flat, dist_smul₀, e, e', dist_comm y x]
    constructor <;> ring
  have mid := Price.Geometry.cat r ⟨by norm_num, by norm_num⟩ bet (A t)
  rw [ht.1, h.flat (t • y), dist_smul₀, e', Real.norm_of_nonneg ht0.le,
    r.d_comm (f (t • y)), r.d_comm (f (t • y'))] at mid
  apply (le_div_iff₀ (by positivity)).mpr
  linear_combination 2 * mid + (div_le_iff₀ (by positivity)).mp hU

private lemma dists_pos (ha : 0 < a) (hb : 0 < b)
    (hA : Ray r f z x a A) (hB : Ray r f z y b B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  let L := dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2
  have lower : Tendsto (fun t =>
      r.d (A t) (f (t • y)) ^ 2 / t ^ 2 +
      r.d (B t) (f (t • x)) ^ 2 / t ^ 2 - dist x y ^ 2 -
      a*b * (r.d (f (t • x)) z ^ 2 + r.d (f (t • y)) z ^ 2)) sliver (𝓝 L) := by
    convert! (((h.to_base ha.le hA y).add (h.to_base hb.le hB x)).sub_const
      (dist x y ^ 2)).sub (((h.value x).add (h.value y)).const_mul (a*b)) using 2
    rw [dist_comm y x]
    dsimp [L]; ring
  have upper : Tendsto (fun t =>
      (1-t*a)*(r.d (B t) (f (t • x)) ^ 2 / t ^ 2) +
      a * (((t*b - 2)*b * r.d (f (t • y)) z ^ 2 +
        (r.d (f (t • y)) z ^ 2 - r.d (f 0) z ^ 2) / t) +
        (a * r.d (f (t • x)) z ^ 2 - (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2) / t)))
      sliver (𝓝 L) := by
    convert! (((tid.mul_const a).const_sub 1).mul (h.to_base hb.le hB x)).add
      (((((((tid.mul_const b).sub_const 2).mul_const b).mul (h.value y)).add
        (h.still y)).add (((h.value x).const_mul a).sub (h.still x))).const_mul a) using 2
    rw [dist_comm y x]
    dsimp [L]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [hA, hB, self_mem_nhdsWithin] with t ht hu ht0
    change 0 < t at ht0
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans (le_of_eq ?_) (quad r (A t) (f (t • x)) (B t) (f (t • y)) ha hb)
    rw [h.flat, dist_smul₀, Real.norm_of_nonneg ht0.le, ht.1, hu.1]
    field_simp
  · filter_upwards [hA, hB, self_mem_nhdsWithin, ev_unit ha.le] with t ht hu ht0 ht1
    change 0 < t at ht0
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Price.Geometry.cat r ht1 ht (B t)).trans_eq ?_
    rw [r.d_comm z, hu.2, r.d_comm _ (B t)]
    field_simp; ring

private lemma dists_zero (ha : 0 ≤ a)
    (hA : Ray r f z x a A) (hB : Ray r f z y 0 B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
  apply (h.to_base ha hA y).congr'
  filter_upwards [hB] with t ht
  suffices r.d (A t) (f (t • y)) = r.d (A t) (B t) by rw [this]
  have h0 : r.d (f (t • y)) (B t) = 0 := by simp [ht.1]
  exact le_antisymm (by simpa [r.d_comm (B t),h0] using r.d_triangle (A t) (B t) (f (t • y)))
    (by simpa [h0] using r.d_triangle (A t) (f (t • y)) (B t))

lemma dists (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Ray r f z x a A) (hB : Ray r f z y b B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simpa using h.dists_zero ha hA hB
  rcases ha.eq_or_lt with rfl | ha'
  · simp_rw [r.d_comm (A _), dist_comm x, zero_sub, neg_sq]
    exact h.dists_zero hb hB hA
  exact h.dists_pos ha' hb' hA hB
