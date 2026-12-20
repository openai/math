module
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Gaussian
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly

/-!
# Tangent half-space metric

Nonstationary version of EllipticRank/Star/Screen/Chart.
Directly adapting that implementation.

Given a price with a flat `f` and site `z`, at a differentiability
point of `d(f(·),z)` (taken to be 0), consider the geodesics from
flat points toward z in a small neighborhood. In a tangent limit
as t↓0, the point at fraction ta from f(tx) to z has coordinates
`x + a v` (a ≥ 0), with v a vector of length d = d(f(0),z); see
`chart`. This uses CAT several times to get lower as well as upper
bounds. For the squared distance to the point with label (y,b), if
D is the derivative of squared distance-to-z, the cross term in
the limiting expression is

  (a-b) (D y - D x) = 2 (a-b) ⟪v,x-y⟫

with v constructed from the gradient of distance-to-z, adding one
extra dimension to give v the required length.

Zoom limits of prices here are for a single fixed ultrafilter
`focus` (over t↓0), to glue different sites. See `shoots` for
procuring the geodesics via price extension and `tangent` for the
tangent price.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity
open Filter Topology Transcendence.Tensor ExtendedRiemannHypothesis WireGeometry

attribute [local instance] RankCircuits.Geo.geometry

public abbrev Rate {S : Type} (W : Finset S → ℝ) := Price W (trivAV ℚ)
public abbrev sliver := 𝓝[>] (0:ℝ)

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

structure Smooth (r : Rate W) (f : E → S) (z : S) (D : E →ₗ[ℝ] ℝ) : Prop where
  flat (x y) : r.d (f x) (f y) = dist x y
  still (x : E) : Tendsto
    (fun t : ℝ => (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2) / t)
    sliver (𝓝 (D x))

def Ray (r : Rate W) (f : E → S) (z : S) (x : E) (a : ℝ) (A : ℝ → S) : Prop :=
  ∀ᶠ t in sliver, Between r.d (f (t • x)) z (A t) (t*a)

public lemma ev_unit {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ t in sliver, t*a ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id) |>.mul_const a)).eventually
      (gt_mem_nhds (show (0:ℝ)*a < 1 by simp))] with t ht ht'
  exact ⟨mul_nonneg (le_of_lt ht) ha, le_of_lt ht'⟩

namespace Smooth

variable {r : Rate W} {f : E → S} {z : S} {x y : E} {a b : ℝ} {A B : ℝ → S}
  {D : E →ₗ[ℝ] ℝ} (h : Smooth r f z D)

private lemma tid : Tendsto (fun t => t) sliver (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

include h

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
      sliver (𝓝 (dist x y ^ 2 + a * (D y - D x) + a ^ 2 * r.d (f 0) z ^ 2)) := by
  let U (y : E) (t : ℝ) :=
    (1-t*a)*dist x y ^ 2 +
    a*((r.d (f (t • y)) z ^ 2 - r.d (f 0) z ^ 2)/t -
       (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2)/t) +
    a^2 * r.d (f (t • x)) z ^ 2
  have limit (y : E) : Tendsto (U y) sliver
      (𝓝 (dist x y ^ 2 + a * (D y - D x) + a ^ 2 * r.d (f 0) z ^ 2)) := by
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
        sliver (𝓝 (dist x y ^ 2 + a * (D y - D x) + a ^ 2 * r.d (f 0) z ^ 2)) := by
    convert! ((((h.value x).const_mul (a^2)).const_add (dist x y ^ 2)).const_mul 2).sub
      (limit y') using 2
    rw [e]
    simp only [y', map_sub]
    ring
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
      sliver (𝓝 (dist x y ^ 2 + (a-b) * (D y - D x) + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  let L := dist x y ^ 2 + (a-b) * (D y - D x) + (a-b) ^ 2 * r.d (f 0) z ^ 2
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
      sliver (𝓝 (dist x y ^ 2 + a * (D y - D x) + a ^ 2 * r.d (f 0) z ^ 2)) := by
  apply (h.to_base ha hA y).congr'
  filter_upwards [hB] with t ht
  suffices r.d (A t) (f (t • y)) = r.d (A t) (B t) by rw [this]
  have h0 : r.d (f (t • y)) (B t) = 0 := by simp [ht.1]
  exact le_antisymm (by simpa [r.d_comm (B t),h0] using r.d_triangle (A t) (B t) (f (t • y)))
    (by simpa [h0] using r.d_triangle (A t) (f (t • y)) (B t))

lemma dists (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Ray r f z x a A) (hB : Ray r f z y b B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + (a-b) * (D y - D x) + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simpa using h.dists_zero ha hA hB
  rcases ha.eq_or_lt with rfl | ha'
  · simp_rw [r.d_comm (A _), dist_comm x, zero_sub, neg_sq,
      show (-b)*(D y - D x) = b*(D x - D y) by ring]
    exact h.dists_zero hb hB hA
  exact h.dists_pos ha' hb' hA hB


end Smooth

section
open scoped RealInnerProductSpace

variable {n : ℕ}

public abbrev Label (n : ℕ) := Space n × ℝ

@[expose] public def view (v : Room n) : Label n →ₗ[ℝ] Room n where
  toFun x := floorMap n x.1 + x.2 • v
  map_add' x y := by simp [add_smul, add_add_add_comm]
  map_smul' c x := by simp [smul_add, mul_smul]

lemma pair_norm_sq (x : Space n) (a) :
    ‖pair x a‖ ^ 2 = a ^ 2 + ‖x‖ ^ 2 := by
  simp [pair, EuclideanSpace.norm_sq_eq, Fintype.sum_option]

lemma pair_inner (x : Space n) (a) (y) :
    ⟪pair x a, floorMap n y⟫ = ⟪x, y⟫ := by
  simp [pair, floorMap, PiLp.inner_apply, Fintype.sum_option]

lemma vector (L : Space n →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (d : ℝ) (hd : 0 ≤ d) :
    ∃ v : Room n, ‖v‖ = d ∧ ∀ y, ⟪v, floorMap n y⟫ = -d * L y := by
  let x := -d • (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hx : ‖x‖ ≤ d := by
    rw [show x = _ from rfl, norm_smul]
    simpa [abs_of_nonneg hd] using mul_le_mul_of_nonneg_left hL hd
  refine ⟨pair x (Real.sqrt (d^2 - ‖x‖^2)), ?_, fun y => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hd, pair_norm_sq,
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx _)), sub_add_cancel]
  · rw [pair_inner, show x = _ from rfl, real_inner_smul_left,
      InnerProductSpace.toDual_symm_apply]

variable {r : Rate W} {f : Space n → S}

public lemma lipschitz (flat : ∀ x y, r.d (f x) (f y) = dist x y) (z : S) :
    LipschitzWith 1 (fun x => r.d (f x) z) := by
  refine .of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, ← flat, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (r.d_triangle ..),
    by rw [r.d_comm (f x) (f y)]; exact sub_le_iff_le_add.mpr (r.d_triangle ..)⟩

lemma chart {z : S} (flat : ∀ x y, r.d (f x) (f y) = dist x y)
    (diff : DifferentiableAt ℝ (fun x => r.d (f x) z) 0) :
    ∃ v : Room n, ‖v‖ = r.d (f 0) z ∧
      ∀ {x y : Label n} {A B : ℝ → S}, 0 ≤ x.2 → 0 ≤ y.2 →
      Ray r f z x.1 x.2 A → Ray r f z y.1 y.2 B →
      Tendsto (fun t => r.d (A t) (B t) / t) sliver (𝓝 (dist (view v x) (view v y))) := by
  let d := r.d (f 0) z
  obtain ⟨L, hL⟩ := diff
  obtain ⟨v, hv, proj⟩ := vector L (hL.le_of_lipschitz (lipschitz flat z)) d (r.d_nonneg ..)
  let D := (2*d) • L.toLinearMap
  have smooth : Smooth r f z D := by
    refine ⟨flat, fun x => ?_⟩
    have h := ((hL.comp_hasDerivAt_of_eq _ ((hasDerivAt_id' (0:ℝ)).smul_const x)
      (by simp)).pow 2).tendsto_slope_zero
    change Tendsto _ _ (𝓝 (2*d * L x))
    simpa [div_eq_inv_mul] using h.mono_left (nhdsGT_le_nhdsNE _)
  refine ⟨v, hv, ?_⟩
  intro x y A B hx hy hA hB
  have eq :
      dist (view v x) (view v y)^2 =
      dist x.1 y.1 ^ 2 + (x.2-y.2) * (D y.1 - D x.1) + (x.2-y.2)^2 * d^2 := by
    rw [dist_eq_norm, ← map_sub]
    change ‖floorMap n (x.1-y.1) + (x.2-y.2) • v‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_comm, real_inner_smul_left, proj, map_sub L,
      norm_smul, hv, mul_pow, Real.norm_eq_abs, sq_abs, dist_eq_norm]
    simp only [floorMap, LinearMap.coe_mk, AddHom.coe_mk, D, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, pair_norm_sq]
    ring
  rw [← Real.sqrt_sq dist_nonneg, eq]
  apply (smooth.dists hx hy hA hB).sqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← div_pow, Real.sqrt_sq (div_nonneg (r.d_nonneg ..) (le_of_lt ht))]

end

public abbrev focus := Ultrafilter.of sliver

open scoped Classical

@[expose] public def cloud {I : Type} [Fintype I] (_r : Rate W) (x : I → S) : ℝ :=
  W (Finset.univ.image x)

@[expose] public def margin {I : Type} [Fintype I] (r : Rate W) (x : S) (y : I → S) :=
  cloud r (plus x y) - cloud r y

section

variable {T : Type}

public structure Zoom (r : Rate W) (g : ℝ → T → S)
    {V : Finset T → ℝ} (q : Rate V) : Prop where
  cloud_limit {I : Type} [Fintype I] [Nonempty I] (x : I → T) :
    Tendsto (fun t => cloud r (g t ∘ x) / t) focus (𝓝 (cloud q x))

public lemma Zoom.limit {r : Rate W} {g : ℝ → T → S}
    {V : Finset T → ℝ} {q : Rate V} (h : Zoom r g q)
    {I : Type} [Fintype I] [Nonempty I] (x : T) (y : I → T) :
    Tendsto (fun t => margin r (g t x) (g t ∘ y) / t) focus (𝓝 (margin q x y)) := by
  apply ((h.cloud_limit (plus x y)).sub (h.cloud_limit y)).congr
  intro t
  rw [margin, sub_div,
    show g t ∘ plus x y = plus (g t x) (g t ∘ y) by funext i; cases i <;> rfl]

public lemma zoom (r : Rate W) (g : ℝ → T → S) (d : T → T → ℝ)
    (h : ∀ x y, Tendsto (fun t => r.d (g t x) (g t y) / t) sliver (𝓝 (d x y))) :
    ∃ V : Finset T → ℝ, ∃ q : Rate V, (∀ x y, q.d x y = d x y) ∧ Zoom r g q := by
  let s (t : ℝ) := if 0 < t then t⁻¹ else 1
  have pos (t) : 0 < s t := by unfold s; split <;> positivity
  let P (t : ℝ) := (r.pull (g t)).scale_triv (pos t)
  have tend (x y) :
      Tendsto (fun t => (P t).d x y) focus (𝓝 (d x y)) := by
    refine Tendsto.mono_left ((h x y).congr' ?_) (Ultrafilter.of_le _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [P, s, (show 0 < t from ht), div_eq_inv_mul]
  obtain ⟨V, q, -, qd, qw⟩ := Price.compact focus P fun x y =>
    ⟨_, (tend x y).eventually (ge_mem_nhds (lt_add_one (d x y)))⟩
  refine ⟨V, q, fun x y => tendsto_nhds_unique (qd x y) (tend x y), ⟨?_⟩⟩
  intro _ _ _ x
  apply (qw _ (Finset.univ_nonempty.image x)).congr'
  apply Ultrafilter.of_le
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [s, (show 0 < t from ht), Finset.image_image, cloud, div_eq_inv_mul]

end

section
variable {n : ℕ}

public structure Shots (r : Rate W) (f : Space n → S) (z : S) where
  atTime : Space n → ℝ → S
  start (x) : atTime x 0 = f x
  between (x) {t} : t ∈ Set.Icc 0 1 → Between r.d (f x) z (atTime x t) t

public lemma shoots (r : Rate W) {I : Type} (f : I → Space n → S) (z : I → S) :
    ∃ T : Type, ∃ V : Finset T → ℝ, ∃ q : Rate V, ∃ j : S → T,
      q.Extends j r ∧ ∀ i, Nonempty (Shots q (j ∘ f i) (j (z i))) := by
  let K := I × Space n × Set.Icc (0:ℝ) 1
  let j : S → S ⊕ K := Sum.inl
  obtain ⟨_, q, ext, m⟩ := Price.Geometry.insert_many r
    (fun p : K => f p.1 p.2.1) (fun p => z p.1) (fun p => p.2.2.1) (fun p => p.2.2.2)
  refine ⟨_, _, q, j, ext, fun i => ?_⟩
  let g (x : Space n) (t : ℝ) := if ht : t ≠ 0 ∧ t ∈ Set.Icc (0:ℝ) 1
    then Sum.inr ((i,x,⟨t,ht.2⟩) : K) else j (f i x)
  refine ⟨⟨g, by simp [g], ?_⟩⟩
  intro x t ht
  by_cases e : t = 0
  · subst t
    simp [Between, g]
  · unfold g
    rw [dite_eq_left ⟨e,ht⟩]
    exact m (i,x,⟨t,ht⟩)

variable {r : Rate W} {f : Space n → S} {z : S}

@[expose] public def Shots.scan (g : Shots r f z) (t : ℝ) (x : Label n) :=
  g.atTime (t • x.1) (t * max x.2 0)

public structure Half {V : Finset (Label n) → ℝ} (q : Rate V) (v : Room n) : Prop where
  dist_eq {x y} : 0 ≤ x.2 → 0 ≤ y.2 → q.d x y = dist (view v x) (view v y)

public lemma tangent (g : Shots r f z)
    (flat : ∀ x y, r.d (f x) (f y) = dist x y)
    (diff : DifferentiableAt ℝ (fun x => r.d (f x) z) 0) :
    ∃ v : Room n, ∃ V : Finset (Label n) → ℝ, ∃ q : Rate V,
      ‖v‖ = r.d (f 0) z ∧ Half q v ∧ Zoom r g.scan q := by
  obtain ⟨v, hv, limit⟩ := chart flat diff
  let k (x : Label n) := (x.1, max x.2 0)
  have clear (x : Label n) : 0 ≤ (k x).2 := le_max_right ..
  have ray (x : Label n) : Ray r f z (k x).1 (k x).2 (fun t => g.scan t x) :=
    (ev_unit (clear x)).mono fun _ => g.between _
  obtain ⟨V, q, eq, ok⟩ := zoom r g.scan
    (fun x y => dist (view v (k x)) (view v (k y)))
    (fun x y => limit (clear x) (clear y) (ray x) (ray y))
  refine ⟨v, V, q, hv, ⟨?_⟩, ok⟩
  intro x y hx hy
  simp [eq, k, hx, hy]

end

end OAI.NumberTheory.BSD.C02.Rot.Capacity
