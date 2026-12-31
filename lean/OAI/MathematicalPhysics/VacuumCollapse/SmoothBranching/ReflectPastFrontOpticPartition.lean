module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# A quantitative square partition of unity

We'll test optical energy in bins of the launch-angle sphere. To get
bins and also smooth cutoffs of controlled thickness and derivative cost,
we use a square partition with bounded overlap. This auxiliary file
proves a general such lemma, `ribbon`.

* `Ribbon s r I b C` specifies a partition suitable to cover the set `s`,
  at scale `r`, indexed by centers `I` lying in `s`.
* Entries `b i` are smooth bumps, with squares summing to ≤1 everywhere and
  to 1 within `r/4` of `s`. Any weighted sum of squares with coefficients
  ≤1 in absolute value, as well as each entry itself, has controlled jets.
* `ribbon`: uniform `C` and existence for any bounded `s` and positive `r`.
* `Ribbon.card`, `Ribbon.le_one`, `Ribbon.cutoff` are corollaries.

Construction: maximal separated subset, pack balls, place fixed smooth
bumps rescaled and normalize by a smooth function of the original sum of
squares. No delicate dimension/order dependence needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Metric Set Filter Bornology Module
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth square partition; properties pertain to entries indexed by `I`. -/
public structure Ribbon (s : Set E) (r : ℝ) (I : Finset E)
    (b : E → E → ℝ) (C : ℕ → ℝ) : Prop where
  pos : 0 < r
  centers : (I : Set E) ⊆ s
  sep : (I : Set E).Pairwise (fun x y => r / 4 < dist x y)
  smooth : ∀ i ∈ I, ContDiff ℝ ∞ (b i)
  nonneg : ∀ i ∈ I, ∀ x, 0 ≤ b i x
  support : ∀ i ∈ I, ∀ x, b i x ≠ 0 → dist x i < r
  sum_le_one (x : E) : ∑ i ∈ I, b i x ^ 2 ≤ 1
  sum_eq_one {x y : E} : y ∈ s → dist x y ≤ r / 4 → ∑ i ∈ I, b i x ^ 2 = 1
  jet : ∀ i ∈ I, ∀ x k, ‖iteratedFDeriv ℝ k (b i) x‖ ≤ C k / r ^ k
  weighted (a : E → ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => ∑ i ∈ I, a i * b i y ^ 2) x‖ ≤ C k / r ^ k

namespace Ribbon

/-! ## Packing -/

section Packing
variable [FiniteDimensional ℝ E]
open MeasureTheory

/-- A volume packing bound (also used to choose the centers). -/
public lemma packing {δ R : ℝ} {x : E} {J : Finset E}
    (hδ : 0 < δ)
    (hsep : (J : Set E).Pairwise (fun i j => δ < dist i j))
    (hR : 0 ≤ R) (hb : ∀ i ∈ J, dist i x ≤ R) :
    (J.card : ℝ) ≤ (1 + 2 * R / δ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < δ / 2 := half_pos hδ
  have hd : (J : Set E).PairwiseDisjoint (fun i => closedBall i (δ / 2)) := by
    intro i hi j hj hij
    exact closedBall_disjoint_closedBall (by rw [add_halves]; exact hsep hi hj hij)
  have hs : (⋃ i ∈ J, closedBall i (δ / 2)) ⊆ closedBall x (δ / 2 + R) :=
    iUnion₂_subset fun i hi y hy => mem_closedBall.mpr <|
      (dist_triangle y i x).trans (add_le_add (mem_closedBall.mp hy) (hb i hi))
  have h := measureReal_mono (μ := μ) hs measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne),
    μ.addHaar_real_closedBall' x (add_nonneg hp.le hR)] at h
  simp_rw [fun i => μ.addHaar_real_closedBall' i hp.le] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hm : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have he : 1 + 2 * R / δ = (δ / 2 + R) / (δ / 2) := by
    rw [add_div, div_self hp.ne', div_div_eq_mul_div, mul_comm R]
  rw [he, div_pow, le_div_iff₀ (pow_pos hp _)]
  exact (mul_le_mul_iff_of_pos_right hm).mp h

public lemma net {s : Set E} {δ : ℝ} (hs : IsBounded s) (hδ : 0 < δ) :
    ∃ I : Finset E, (I : Set E) ⊆ s ∧
      (I : Set E).Pairwise (fun i j => δ < dist i j) ∧
      ∀ x ∈ s, ∃ i ∈ I, dist x i ≤ δ := by
  classical
  let sizes := {k : ℕ | ∃ I : Finset E, (I : Set E) ⊆ s ∧
    (I : Set E).Pairwise (fun i j => δ < dist i j) ∧ I.card = k}
  have hne : sizes.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hb : BddAbove sizes := by
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * max 0 R / δ) ^ finrank ℝ E)
    refine ⟨n, ?_⟩
    rintro _ ⟨J, hJ, sep, rfl⟩
    exact Nat.cast_le.mp ((packing (x := 0) hδ sep (le_max_left _ _)
      (fun _ hi => (mem_closedBall.mp (hR (hJ hi))).trans (le_max_right _ _))).trans hn.le)
  obtain ⟨I, hsI, sep, max⟩ := Nat.sSup_mem hne hb
  refine ⟨I, hsI, sep, ?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ I := fun h' =>
    lt_irrefl _ ((h x h').trans ((dist_self x).trans_lt hδ))
  have hm : I.card + 1 ∈ sizes := by
    refine ⟨insert x I, ?_, ?_, Finset.card_insert_of_notMem hn⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx hsI
    · rw [Finset.coe_insert, pairwise_insert]
      exact ⟨sep, fun i hi _ => ⟨h i hi, by rw [dist_comm]; exact h i hi⟩⟩
  exact (Nat.lt_succ_self _).not_ge ((le_csSup hb hm).trans_eq max.symm)

lemma packing' {r R : ℝ} {x : E} {J : Finset E} (hr : 0 < r)
    (hsep : (J : Set E).Pairwise (fun i j => r / 4 < dist i j))
    (hR : 0 ≤ R) (hb : ∀ i ∈ J, dist i x ≤ R) :
    (J.card : ℝ) ≤ (1 + 8 * R / r) ^ finrank ℝ E := by
  rw [show 8 * R / r = 2 * R / (r / 4) by rw [div_div_eq_mul_div]; ring]
  exact packing (by positivity) hsep hR hb

public lemma card {s : Set E} {r : ℝ} {I J : Finset E} {b C} (h : Ribbon s r I b C)
    (hJ : J ⊆ I) {R : ℝ} {x : E} (hR : 0 ≤ R) (hb : ∀ i ∈ J, dist i x ≤ R) :
    (J.card : ℝ) ≤ (1 + 8 * R / r) ^ finrank ℝ E :=
  packing' h.pos (h.sep.mono hJ) hR hb

end Packing

/-! ## Derivative bookkeeping

Elementary rescaling, product, composition, and bounded overlap estimates.
-/

structure Budget (f : E → ℝ) (r : ℝ) (C : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ x k, ‖iteratedFDeriv ℝ k f x‖ ≤ C k / r ^ k

section
variable {f g : E → ℝ} {C D : ℕ → ℝ} {r : ℝ}

lemma top_order {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Budget.scale (hf : Budget f r C) (a : ℝ) (ha : |a| ≤ 1) :
    Budget (fun x => a * f x) r C := by
  refine ⟨contDiff_const.mul hf.smooth, fun x k => ?_⟩
  rw [show (fun x => a * f x) = (fun x => a • f x) from rfl,
    iteratedFDeriv_const_smul_apply' (hf.smooth.of_le top_order).contDiffAt,
    norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hf.bound x k)

def costMul (C D : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * C i * D (k-i)

lemma Budget.mul (hf : Budget f r C) (hg : Budget g r D) :
    Budget (fun x => f x * g x) r (costMul C D) := by
  refine ⟨hf.smooth.mul hg.smooth, fun x k => ?_⟩
  apply (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x top_order).trans
  rw [costMul, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [show r ^ k = r ^ i * r ^ (k-i) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))],
      ← div_mul_div_comm, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound x i) (Nat.cast_nonneg _)) (hg.bound x _)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hf.bound x i)))

lemma comp (C : ℕ → ℝ) (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) :
    ∃ D, ∀ {r : ℝ}, 0 < r → ∀ {f : E → ℝ}, Budget f r C → Budget (G ∘ f) r D := by
  have hh (i : ℕ) := (isCompact_closedBall (0 : ℝ) (C 0)).exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (top_order (k := i))).continuousOn
  choose A hA using hh
  let big (d : ℕ → ℝ) (k : ℕ) := 1 + ∑ i ∈ Finset.range (k+1), |d i|
  have hb (d : ℕ → ℝ) k : 1 ≤ big d k :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hd (d : ℕ → ℝ) {i k : ℕ} (h : i ≤ k) : d i ≤ big d k :=
    (le_abs_self _).trans <| (Finset.single_le_sum (f := fun i => |d i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun k => k.factorial * big A k * big C k ^ k,
    fun {r} hr {f} hf => ⟨hG.comp hf.smooth, fun x k => ?_⟩⟩
  have hx : f x ∈ closedBall (0 : ℝ) (C 0) := by
    rw [mem_closedBall, dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using hf.bound x 0
  rw [mul_div_assoc, ← div_pow]
  refine norm_iteratedFDeriv_comp_le hG hf.smooth top_order x
    (fun i hi => (hA i _ hx).trans (hd _ hi)) ?_
  intro i hi hik
  rw [div_pow]
  exact (hf.bound x i).trans <| div_le_div_of_nonneg_right
    ((hd _ hik).trans (le_self_pow₀ (hb _ _) (by omega))) (pow_nonneg hr.le i)

def costSum (n : ℕ) (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  9 ^ n * |C k|

lemma localSum [FiniteDimensional ℝ E] {I : Finset E} (hr : 0 < r)
    (hsep : (I : Set E).Pairwise (fun i j => r / 4 < dist i j))
    {b : E → E → ℝ}
    (hb : ∀ i ∈ I, Budget (b i) r C)
    (hs : ∀ i ∈ I, ∀ x, b i x ≠ 0 → dist x i < r) :
    Budget (fun x => ∑ i ∈ I, b i x) r (costSum (finrank ℝ E) C) := by
  classical
  refine ⟨ContDiff.sum (fun i hi => (hb i hi).smooth), fun x k => ?_⟩
  let J := I.filter (fun i => dist i x ≤ r)
  have sub : J ⊆ I := Finset.filter_subset _ _
  have hcard := packing' hr (hsep.mono sub) hr.le (x := x)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [mul_div_cancel_right₀ _ hr.ne', show (1:ℝ)+8 = 9 by norm_num] at hcard
  have zero : ∀ i ∈ I, i ∉ J → iteratedFDeriv ℝ k (b i) x = 0 := by
    intro i hi hij
    have hx : r < dist x i :=
      lt_of_not_ge fun h => hij (Finset.mem_filter.mpr ⟨hi, (dist_comm _ _).trans_le h⟩)
    have he : b i =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuousAt_const.eventually_lt
        (continuousAt_id.dist continuousAt_const) hx] with y hy
      exact not_ne_iff.mp fun h => (hs i hi y h).not_ge hy.le
    rw [(he.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_zero]
    rfl
  rw [iteratedFDeriv_sum (fun i hi => (hb i hi).smooth.of_le top_order),
    Finset.sum_apply, ← Finset.sum_subset sub zero]
  calc
    _ ≤ ∑ _i ∈ J, |C k| / r ^ k := norm_sum_le_of_le _ fun i hi =>
      ((hb i (sub hi)).bound x k).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg hr.le k))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, costSum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

def sqCost (n : ℕ) (C : ℕ → ℝ) := costSum n (costMul C C)

lemma localSq [FiniteDimensional ℝ E] {I : Finset E} (hr : 0 < r)
    (hsep : (I : Set E).Pairwise (fun i j => r / 4 < dist i j))
    {b : E → E → ℝ}
    (hb : ∀ i ∈ I, Budget (b i) r C)
    (hs : ∀ i ∈ I, ∀ x, b i x ≠ 0 → dist x i < r)
    (a : E → ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1) :
    Budget (fun x => ∑ i ∈ I, a i * b i x ^ 2) r (sqCost (finrank ℝ E) C) := by
  simp only [sq]
  refine localSum hr hsep (fun i hi =>
    ((hb i hi).mul (hb i hi)).scale (a i) (ha i hi)) ?_
  exact fun i hi x hx => hs i hi x (left_ne_zero_of_mul (right_ne_zero_of_mul hx))

end

/-! ## Building the partition -/

lemma bumps [FiniteDimensional ℝ E] :
    ∃ C : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∃ b : E → E → ℝ,
      (∀ i, Budget (b i) r C) ∧
      (∀ i x, 0 ≤ b i x) ∧
      (∀ i x, b i x ≠ 0 → dist x i < r) ∧
      (∀ i x, dist x i ≤ r / 2 → b i x = 1) := by
  let B : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have cd : ContDiff ℝ ∞ B := B.contDiff
  choose C hC using fun k => (B.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
    (cd.continuous_iteratedFDeriv top_order)
  refine ⟨C, fun {r} hr => ⟨fun i x => B (r⁻¹ • (x - i)), ?_, fun _ _ => B.nonneg, ?_, ?_⟩⟩
  · intro i
    refine ⟨cd.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)), fun x k => ?_⟩
    simp only [sub_eq_add_neg]
    rw [iteratedFDeriv_comp_add_right (f := fun y => B (r⁻¹ • y)),
      iteratedFDeriv_comp_const_smul _ (cd.of_le top_order),
      norm_smul, inv_pow, Real.norm_of_nonneg (by positivity : 0 ≤ (r^k)⁻¹),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC k _) (by positivity)
  · intro i x hx
    have : r⁻¹ • (x-i) ∈ Function.support B := hx
    rw [B.support_eq, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at this
    rw [← dist_eq_norm, inv_mul_lt_iff₀ hr, show B.rOut = 1 from rfl, mul_one] at this
    exact this
  · intro i x hx
    apply B.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← dist_eq_norm, inv_mul_le_iff₀ hr, show B.rIn = 1/2 from rfl, mul_one_div]
    exact hx

lemma normalizer :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ x, G x ^ 2 * x ≤ 1) ∧
      ∀ x, 1 ≤ x → G x ^ 2 * x = 1 := by
  let H (x : ℝ) := x + Real.smoothTransition (1 - x) * (1 - x)
  have hi {x : ℝ} (h : 1 ≤ x) : H x = x := by
    dsimp only [H]
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, add_zero]
  have hl (x : ℝ) : x ≤ H x := by
    rcases le_total 1 x with h | h
    · exact (hi h).ge
    · exact le_add_of_nonneg_right (mul_nonneg
        (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))
  have hp (x : ℝ) : 0 < H x := by
    rcases lt_or_ge 0 x with h | h
    · exact h.trans_le (hl _)
    · dsimp only [H]
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 1 - x by linarith only [h]),
        one_mul, add_sub_cancel]
      exact zero_lt_one
  have cd : ContDiff ℝ ∞ H := contDiff_id.add
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.sub contDiff_id))
  let G (x : ℝ) := (Real.sqrt (H x))⁻¹
  have g (x : ℝ) : G x ^ 2 * H x = 1 := by
    dsimp only [G]
    rw [inv_pow, Real.sq_sqrt (hp x).le, inv_mul_cancel₀ (hp x).ne']
  refine ⟨G, (cd.sqrt fun x => (hp x).ne').inv
    (fun x => (Real.sqrt_pos.2 (hp x)).ne'), ?_, ?_, ?_⟩
  · exact fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact fun x => (mul_le_mul_of_nonneg_left (hl x) (sq_nonneg _)).trans_eq (g x)
  · intro x hx; simpa only [hi hx] using g x

end Ribbon

open Ribbon in
/-- Existence with all derivative constants uniform in both set and scale. -/
public theorem ribbon (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℕ → ℝ, ∀ {s : Set E} {r : ℝ}, IsBounded s → 0 < r →
      ∃ I b, Ribbon s r I b C := by
  obtain ⟨G, cd, pos, lo, hi⟩ := normalizer
  obtain ⟨C, hb⟩ := bumps (E := E)
  obtain ⟨D, hc⟩ := comp (E := E) (sqCost (finrank ℝ E) C) G cd
  let cost := costMul D C
  refine ⟨fun k => max (cost k) (sqCost (finrank ℝ E) cost k),
    fun {s r} hs hr => ?_⟩
  obtain ⟨I, hI, sep, net⟩ := net hs (show 0 < r / 4 by positivity)
  obtain ⟨b, hB, nonneg, support, plateau⟩ := hb hr
  let f x := ∑ i ∈ I, b i x ^ 2
  let w i x := G (f x) * b i x
  have hf : Budget f r (sqCost (finrank ℝ E) C) := by
    simpa only [one_mul] using localSq hr sep (fun i _ => hB i) (fun i _ => support i)
      (fun _ => 1) (fun _ _ => (abs_one).le)
  have hw (i : E) : Budget (w i) r cost := (hc hr hf).mul (hB i)
  have eq (x : E) : ∑ i ∈ I, w i x ^ 2 = G (f x) ^ 2 * f x := by
    simp only [w, f, mul_pow, Finset.mul_sum]
  have sup : ∀ i ∈ I, ∀ x, w i x ≠ 0 → dist x i < r :=
    fun i _ x hx => support i x (right_ne_zero_of_mul hx)
  refine ⟨I, w, hr, hI, sep, fun i _ => (hw i).smooth,
    fun i _ x => mul_nonneg (pos _) (nonneg i x), sup,
    fun x => (eq x).trans_le (lo _), ?_, ?_, ?_⟩
  · intro x y hy hx
    obtain ⟨i, hi', hd⟩ := net y hy
    have h : b i x = 1 := plateau _ _ ((dist_triangle x y i).trans (by linarith only [hd, hx]))
    rw [eq]
    apply hi
    calc
      1 = b i x ^ 2 := by rw [h, one_pow]
      _ ≤ _ := Finset.single_le_sum (f := fun j => b j x ^ 2) (fun _ _ => sq_nonneg _) hi'
  · intro i _ x k
    exact ((hw i).bound x k).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
  · intro a ha x k
    exact ((localSq hr sep (fun i _ => hw i) sup a ha).bound x k).trans
      (div_le_div_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _))

namespace Ribbon

variable {s : Set E} {r : ℝ} {I : Finset E} {b : E → E → ℝ} {C : ℕ → ℝ}

public lemma le_one (h : Ribbon s r I b C) {i : E} (hi : i ∈ I) (x : E) : b i x ≤ 1 :=
  le_of_sq_le_sq (by
    rw [one_pow]
    exact (Finset.single_le_sum (f := fun j => b j x ^ 2)
      (fun _ _ => sq_nonneg _) hi).trans (h.sum_le_one x)) zero_le_one

/-- A smooth cutoff to a neighborhood of `s`. -/
public lemma cutoff (h : Ribbon s r I b C) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x y, y ∈ s → dist x y ≤ r / 4 → f x = 1) ∧
      (∀ x, f x ≠ 0 → ∃ y ∈ s, dist x y < r) ∧
      ∀ x k, ‖iteratedFDeriv ℝ k f x‖ ≤ C k / r ^ k := by
  refine ⟨fun x => ∑ i ∈ I, b i x ^ 2,
    ContDiff.sum fun i hi => (h.smooth i hi).pow 2,
    fun x => ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, h.sum_le_one x⟩,
    fun _ _ => h.sum_eq_one, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨i, h.centers hi, h.support i hi x (fun he => hb (by rw [he]; norm_num))⟩
  · simpa only [one_mul] using h.weighted (fun _ => 1) (fun _ _ => abs_one.le)

end Ribbon

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
