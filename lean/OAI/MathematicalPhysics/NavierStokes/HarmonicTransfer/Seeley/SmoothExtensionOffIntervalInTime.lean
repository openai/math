module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import OAI.Analysis.NormEstimates.ScopedInstances
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth extension off an interval in time

Seeley reflection. We use this to work with data smooth on just the closed
interval, even when we need estimates in a fixed enlarged interval (e.g. for
input jets in the emission theorem of Paper II).

For the reflection coefficients we use a q-series construction. First make
a sequence d whose generating function vanishes on all powers of 8, starting at
the zeroth, via a first-order recursion. Dividing the terms by (1+8^n) and normalizing
gives alternating moments (the transient term dominates the tail so
the normalization is possible). "Alternating" means that the moments
in the variable 8^n alternate 1, −1; i.e. the moments in −8^n are 1.
In other words, a weighted sum of evaluations at −8^n represents
evaluation at 1 for polynomial tests.

Extend across a face by averaging the given function over reflected points,
multiplying the time coordinate by −8^n. With bounded derivatives on the
original half-space one gets absolute summability of differentiated series
and estimates therefrom; the moments make the jets match at the interface.
For a slab use a partition of unity. The results used elsewhere are
`interval` (quantitative) and `spacetime` (qualitative).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped ContDiff Topology Analysis.NormEstimates.FastNormed

namespace HarmonicTransfer.Seeley

section Coefficients

private def d : ℕ → ℝ
  | 0 => 1
  | n + 1 => -8 * d n / (8 ^ (n + 1) - 1)

private theorem d_step (n : ℕ) : d (n + 1) * (8 ^ (n + 1) - 1) = -8 * d n :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 8) (Nat.succ_ne_zero n)).ne')

private theorem sum_d (r : ℝ) : Summable (fun n => d n * r ^ n) := by
  apply summable_of_ratio_norm_eventually_le (show (1 : ℝ) / 2 < 1 by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8 by norm_num)).eventually
    (eventually_ge_atTop (2 * ‖r‖ + 1))] with n hn
  rw [d, pow_succ r, norm_mul, norm_div, norm_mul, norm_mul, norm_mul]
  have hd : 0 < 8 ^ (n + 1) - (1 : ℝ) := by rw [pow_succ]; linarith [norm_nonneg r]
  rw [Real.norm_of_nonneg hd.le, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  have hb : 8 * ‖r‖ / (8 ^ (n + 1) - 1) ≤ 1 / 2 :=
    (div_le_iff₀ hd).mpr (by rw [pow_succ]; linarith)
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem d_reflect {r a : ℝ} (h : HasSum (fun n => d n * r ^ n) a) :
    HasSum (fun n => d n * (r * 8) ^ n) ((1 - r * 8) * a) := by
  rw [sub_mul, one_mul, sub_eq_add_neg, ← neg_mul]
  convert h.add (show HasSum (fun n => d n * r ^ n * (8 ^ n - 1)) (-(r * 8) * a) from ?_) using 1
  · ext n
    rw [mul_pow]; ring
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, sub_self, mul_zero, sub_zero]
  convert! h.mul_left (-(r * 8)) using 1
  ext n
  rw [mul_right_comm, d_step, pow_succ]; ring

private theorem vanishes (k : ℕ) : HasSum (fun n => d n * (8 ^ k) ^ n) 0 := by
  induction k with
  | zero =>
    have := d_reflect (sum_d (1 / 8)).hasSum
    norm_num at this ⊢
    exact this
  | succ k ih =>
    rw [pow_succ]
    simpa using d_reflect ih

private def c (n : ℕ) : ℝ := d n / (1 + 8 ^ n)

private theorem total : HasSum c (∑' n, c n) ∧ 0 < ∑' n, c n := by
  have bd (n : ℕ) : |d n| ≤ 2 ^ n := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      have h : 4 ≤ (8 : ℝ) ^ (n + 1) - 1 := by
        rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := n)]
      rw [d, pow_succ 2, abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ih (by norm_num))
        (by norm_num) (h.trans (le_abs_self _))).trans (by apply le_of_eq; ring)
  have bc (n : ℕ) : ‖c n‖ ≤ (2 / 8 : ℝ) ^ n := by
    rw [Real.norm_eq_abs, c, abs_div, div_pow]
    exact div_le_div₀ (by positivity) (bd n) (by positivity)
      ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))
  have g := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 8) (by norm_num)
  have h := (g.summable.of_norm_bounded bc).hasSum
  refine ⟨h, ?_⟩
  have := ((hasSum_nat_add_iff' 1).mpr h).norm_le_of_bounded ((hasSum_nat_add_iff' 1).mpr g)
    (fun n => bc _)
  rw [Real.norm_eq_abs, Finset.sum_range_one, Finset.sum_range_one,
    show c 0 = 1 / 2 by norm_num [c, d], abs_le] at this
  linarith

private def coef (n : ℕ) : ℝ := c n / (∑' m, c m)

private theorem moments (k : ℕ) : HasSum (fun n => coef n * (-(8 : ℝ) ^ n) ^ k) 1 := by
  let s := ∑' n, c n
  have h : HasSum (fun n => c n * (-(8 : ℝ) ^ n) ^ k) s := by
    induction k with
    | zero => simpa using total.1
    | succ k ih =>
      convert! ih.sub ((vanishes k).mul_left ((-1) ^ k)) using 1
      · ext n
        rw [pow_succ, ← neg_one_mul ((8 : ℝ) ^ n), mul_pow, pow_right_comm (8 : ℝ) k n]
        have h : d n = c n * (1 + 8 ^ n) := (div_mul_cancel₀ _ (by positivity)).symm
        rw [h]; ring
      · simp
  convert! h.div_const s using 1
  · ext n; exact div_mul_eq_mul_div ..
  · exact (div_self total.2.ne').symm

end Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Smooth

variable {s t : Set E}

/-- One derivative step for Taylor series: `L` will be currying.
Differentiate on the interior, then use convexity and continuity up to
the boundary. -/
private theorem deriv_tsum
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace F]
    (L : G ≃ₗᵢ[ℝ] (E →L[ℝ] F))
    (hs : Convex ℝ s) (hc : IsClosed s) (h₀ : (interior s).Nonempty)
    (f : ℕ → E → F) (g : ℕ → E → G)
    (h : ∀ i z, z ∈ s → HasFDerivWithinAt (f i) (L (g i z)) s z)
    (sum : ∀ z ∈ s, Summable (fun i => f i z))
    (ct : ContinuousOn (fun z => ∑' i, f i z) s)
    (ct' : ContinuousOn (fun z => ∑' i, g i z) s)
    {u : ℕ → ℝ} (hu : Summable u) (hb : ∀ i z, z ∈ s → ‖g i z‖ ≤ u i)
    (x : E) (hx : x ∈ s) :
    HasFDerivWithinAt (fun z => ∑' i, f i z) (L (∑' i, g i x)) s x := by
  have df y (hy : y ∈ interior s) :
      HasFDerivAt (fun z => ∑' i, f i z) (L (∑' i, g i y)) y := by
    rw [show L (∑' i, g i y) = ∑' i, L (g i y) from
      L.toContinuousLinearEquiv.map_tsum]
    refine hasFDerivAt_tsum_of_isPreconnected (f := fun i z => f i z)
      (f' := fun i z => L (g i z)) hu isOpen_interior
      hs.interior.isPreconnected ?_ ?_ hy (sum y (interior_subset hy)) hy
    · exact fun i z hz => (h i z (interior_subset hz)).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hz)
    · intro i z hz
      rw [L.norm_map]
      exact hb i z (interior_subset hz)
  have cl := (hs.closure_interior_eq_closure_of_nonempty_interior h₀).trans hc.closure_eq
  rw [← cl]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (df y hy).differentiableAt.differentiableWithinAt) hs.interior isOpen_interior
    (fun y hy => (ct y (cl ▸ hy)).mono interior_subset) ?_
  refine (L.continuous.continuousAt.tendsto.comp
    ((ct' x hx).mono interior_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (df y hy).fderiv.symm

/-- Smooth series up to the boundary of a closed convex set. -/
private theorem taylor_tsum [CompleteSpace F] (hs : Convex ℝ s) (hc : IsClosed s)
    (h₀ : (interior s).Nonempty)
    {f : ℕ → E → F} {p : ℕ → E → FormalMultilinearSeries ℝ E F}
    (h : ∀ i, HasFTaylorSeriesUpToOn ∞ (f i) (p i) s)
    {v : ℕ → ℕ → ℝ} (hv : ∀ k, Summable (v k))
    (hb : ∀ k i x, x ∈ s → ‖p i x k‖ ≤ v k i) :
    HasFTaylorSeriesUpToOn ∞ (fun x => ∑' i, f i x) (fun x k => ∑' i, p i x k) s := by
  have ct k : ContinuousOn (fun x => ∑' i, p i x k) s :=
    continuousOn_tsum (fun i => (h i).cont k (by exact_mod_cast le_top)) (hv k) (hb k)
  have sum k x (hx : x ∈ s) : Summable (fun i => p i x k) :=
    (hv k).of_norm_bounded (fun i => hb k i x hx)
  refine ⟨?_, ?_, fun k _ => ct k⟩
  · intro x hx
    exact ((sum 0 x hx).map_tsum _ (continuousMultilinearCurryFin0 ℝ E F).continuous).trans
      (tsum_congr (fun i => (h i).zero_eq x hx))
  intro k hk
  exact deriv_tsum (continuousMultilinearCurryLeftEquiv ℝ _ F) hs hc h₀
    (fun i x => p i x k) (fun i x => p i x (k + 1))
    (fun i => (h i).fderivWithin k hk) (sum k) (ct k) (ct (k + 1)) (hv (k + 1)) (hb (k + 1))

private theorem taylor_union (hs : IsClosed s) (ht : IsClosed t)
    {f : E → F} {p : E → FormalMultilinearSeries ℝ E F}
    (a : HasFTaylorSeriesUpToOn ∞ f p s)
    (b : HasFTaylorSeriesUpToOn ∞ f p t) :
    HasFTaylorSeriesUpToOn ∞ f p (s ∪ t) where
  zero_eq x hx := hx.elim (a.zero_eq x) (b.zero_eq x)
  fderivWithin k hk x _ := by
    apply HasFDerivWithinAt.union
    · by_cases hx : x ∈ s
      · exact a.fderivWithin k hk x hx
      · exact .of_notMem_closure (by rwa [hs.closure_eq])
    · by_cases hx : x ∈ t
      · exact b.fderivWithin k hk x hx
      · exact .of_notMem_closure (by rwa [ht.closure_eq])
  cont k hk := (a.cont k hk).union_of_isClosed (b.cont k hk) hs ht

private theorem taylor_glue [DecidablePred (· ∈ s)] (hs : IsClosed s) (ht : IsClosed t)
    (hc : s ∪ t = univ)
    {f g : E → F} {p q : E → FormalMultilinearSeries ℝ E F}
    (a : HasFTaylorSeriesUpToOn ∞ f p s)
    (b : HasFTaylorSeriesUpToOn ∞ g q t) (h : EqOn p q (s ∩ t)) :
    HasFTaylorSeriesUpTo ∞ (s.piecewise f g) (s.piecewise p q) := by
  rw [← hasFTaylorSeriesUpToOn_univ_iff, ← hc]
  refine taylor_union hs ht ?_ ?_
  · exact (a.congr (fun x hx => ite_eq_left hx)).congr_series
      (fun _ _ x hx => by beta_reduce; rw [piecewise_eq_of_mem _ _ _ hx])
  · have e : EqOn (s.piecewise f g) g t := by
      intro x hx
      by_cases hxs : x ∈ s
      · rw [piecewise_eq_of_mem _ _ _ hxs, ← a.zero_eq x hxs, ← b.zero_eq x hx, h ⟨hxs, hx⟩]
      · exact ite_eq_right hxs
    refine (b.congr (fun _ hx => e hx)).congr_series ?_
    intro _ _ x hx
    beta_reduce
    by_cases hxs : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hxs, h ⟨hxs, hx⟩]
    · rw [piecewise_eq_of_notMem _ _ _ hxs]

end Smooth

/-- Multilinear form of the moment identity. -/
private theorem tensor_moments {k : ℕ} (L : E [×k]→L[ℝ] F) (u v : Fin k → E) :
    HasSum (fun n => coef n • L ((-(8 : ℝ) ^ n) • u + v)) (L (u + v)) := by
  have factor (s : Finset (Fin k)) (c : ℝ) :
      L (s.piecewise (c • u) v) = c ^ s.card • L (s.piecewise u v) := by
    have h := L.map_piecewise_smul (fun _ => c) (s.piecewise u v) s
    rw [Finset.prod_const] at h
    rw [← h]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [L.map_add_univ, factor, Finset.smul_sum, smul_smul]
  refine hasSum_sum (fun s _ => ?_)
  simpa only [one_smul] using (moments s.card).smul_const (L (s.piecewise u v))

/-! ## Extension across one face -/

variable (E) in
private structure Axis where
  t : E →L[ℝ] ℝ
  e : E
  te : t e = 1

namespace Axis

variable (a : Axis E)

private def half := {x | 0 ≤ a.t x}

private def normal : E →L[ℝ] E := a.t.smulRight a.e
private def tangent : E →L[ℝ] E := .id _ _ - a.normal

private def mirror (n : ℕ) : E →L[ℝ] E := (-(8 : ℝ) ^ n) • a.normal + a.tangent

private theorem mirror_apply (n : ℕ) (x : E) :
    a.mirror n x = (-(8 : ℝ) ^ n) • a.t x • a.e + (x - a.t x • a.e) := rfl

private def term (f : E → F) (n : ℕ) (x : E) : F := coef n • f (a.mirror n x)

open Classical in
private def extendHalf (f : E → F) : E → F :=
  a.half.piecewise f (fun x => ∑' n, a.term f n x)

private theorem extendHalf_eq (f : E → F) {x : E} (hx : x ∈ a.half) :
    a.extendHalf f x = f x := ite_eq_left hx

private def weight (k n : ℕ) : ℝ := ‖coef n‖ * ‖a.mirror n‖ ^ k

private def cost (k : ℕ) := max 1 (∑' n, a.weight k n)

private theorem sum_weight (k : ℕ) : Summable (a.weight k) := by
  have h := (moments k).summable.abs.mul_right ((‖a.normal‖ + ‖a.tangent‖) ^ k)
  refine .of_nonneg_of_le (fun n => by unfold weight; positivity) (fun n => ?_) h
  rw [← Real.norm_eq_abs, norm_mul, norm_pow, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ k) (norm_nonneg _)
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_smul (-(8 : ℝ) ^ n) a.normal).le)
    (le_mul_of_one_le_left (norm_nonneg _) ?_))
  rw [norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (8 : ℝ) ^ n)]
  exact one_le_pow₀ (by norm_num)

private theorem half_unique : UniqueDiffOn ℝ a.half := by
  refine uniqueDiffOn_convex (convex_halfSpace_ge a.t.isLinear _)
    ⟨a.e, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact a.t.continuous.continuousAt (Ici_mem_nhds (by rw [a.te]; exact zero_lt_one))

private def termP (p : E → FormalMultilinearSeries ℝ E F) (n : ℕ) (x : E)
    (k : ℕ) : E [×k]→L[ℝ] F :=
  coef n • (p (a.mirror n x) k).compContinuousLinearMap (fun _ => a.mirror n)

private theorem mirror_mem (n : ℕ) {x : E} (hx : a.t x ≤ 0) :
    a.mirror n x ∈ a.half := by
  change 0 ≤ a.t _
  simp [mirror_apply, a.te]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx

private theorem term_series {p : E → FormalMultilinearSeries ℝ E F} {f : E → F}
    (h : HasFTaylorSeriesUpToOn ∞ f p a.half) (n : ℕ) :
    HasFTaylorSeriesUpToOn ∞ (a.term f n) (a.termP p n) {x | a.t x ≤ 0} := by
  have h₁ := (h.compContinuousLinearMap (a.mirror n)).mono
    (t := {x | a.t x ≤ 0}) (fun _ hx => a.mirror_mem n hx)
  exact h₁.continuousLinearMap_comp (coef n • .id ℝ F)

private theorem term_bound (p : E → FormalMultilinearSeries ℝ E F) (n : ℕ)
    (x : E) (k : ℕ) {M : ℝ} (h : ‖p (a.mirror n x) k‖ ≤ M) :
    ‖a.termP p n x k‖ ≤ a.weight k n * M := by
  rw [termP, norm_smul, weight, mul_assoc, mul_comm _ M]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa using (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    (fun _ : Fin k => a.mirror n)).trans (mul_le_mul_of_nonneg_right h (by positivity))

private theorem term_edge (p : E → FormalMultilinearSeries ℝ E F)
    {x : E} (hx : a.t x = 0) (k : ℕ)
    (h : Summable (fun n => a.termP p n x k)) :
    p x k = ∑' n, a.termP p n x k := by
  ext v
  let u := a.normal ∘ v
  let w := a.tangent ∘ v
  have uv : u + w = v := by ext; simp [u, w, tangent]
  change _ = ContinuousMultilinearMap.apply ℝ _ F v _
  rw [ContinuousLinearMap.map_tsum _ h]
  have t := tensor_moments (p x k) u w
  rw [uv] at t
  rw [← t.tsum_eq]
  refine tsum_congr (fun n => ?_)
  change _ = coef n • p (a.mirror n x) k (a.mirror n ∘ v)
  rw [show a.mirror n x = x by simp [mirror_apply, hx]]
  rfl

private theorem half_spec [CompleteSpace F] {f : E → F} (hf : ContDiffOn ℝ ∞ f a.half)
    (M : ℕ → ℝ) (hb : ∀ k, ∀ x ∈ a.half, ‖iteratedFDerivWithin ℝ k f a.half x‖ ≤ M k) :
    ContDiff ℝ ∞ (a.extendHalf f) ∧
    ∀ k x, ‖iteratedFDeriv ℝ k (a.extendHalf f) x‖ ≤ a.cost k * M k := by
  classical
  let p := ftaylorSeriesWithin ℝ f a.half
  let q (x : E) : FormalMultilinearSeries ℝ E F := fun k => ∑' n, a.termP p n x k
  have hp := hf.ftaylorSeriesWithin a.half_unique
  have hv (k : ℕ) := (a.sum_weight k).mul_right (M k)
  have bound k n x (hx : a.t x ≤ 0) :
      ‖a.termP p n x k‖ ≤ a.weight k n * M k :=
    a.term_bound p n x k (hb k _ (a.mirror_mem n hx))
  have hs : HasFTaylorSeriesUpTo ∞ (a.extendHalf f) (a.half.piecewise p q) := by
    have ct : IsClosed {x | a.t x ≤ 0} := isClosed_le a.t.continuous continuous_const
    refine taylor_glue (s := a.half) (isClosed_le continuous_const a.t.continuous) ct
      (eq_univ_of_forall (fun x => le_total 0 (a.t x))) hp ?_ ?_
    · refine taylor_tsum (convex_halfSpace_le a.t.isLinear _) ct
        ⟨-a.e, mem_interior_iff_mem_nhds.mpr ?_⟩ (a.term_series hp) hv bound
      exact a.t.continuous.continuousAt (Iic_mem_nhds (by simp [a.te]))
    · rintro x ⟨h₁, h₂⟩
      funext k
      exact a.term_edge p (le_antisymm h₂ h₁) k
        ((hv k).of_norm_bounded (fun n => bound k n x h₂))
  refine ⟨hs.contDiff, fun k x => ?_⟩
  have hM := (norm_nonneg _).trans (hb k 0 (show 0 ≤ a.t 0 by simp))
  rw [← hs.eq_iteratedFDeriv (by exact_mod_cast le_top)]
  by_cases hx : x ∈ a.half
  · rw [piecewise_eq_of_mem _ _ _ hx]
    exact (hb k x hx).trans (le_mul_of_one_le_left hM (le_max_left ..))
  · rw [piecewise_eq_of_notMem _ _ _ hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hM)
    exact tsum_of_norm_bounded ((a.sum_weight k).hasSum.mul_right (M k))
      (fun n => bound k n x (le_of_not_ge hx))

/-! ## Application to a slab -/

private def slab : Set E := a.t ⁻¹' Icc 0 1

private theorem finite_order (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

private theorem slab_unique : UniqueDiffOn ℝ a.slab := by
  refine uniqueDiffOn_convex ((convex_Icc _ _).linear_preimage a.t.toLinearMap)
    ⟨(1 / 2 : ℝ) • a.e, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact a.t.continuous.continuousAt (Icc_mem_nhds (by norm_num [a.te]) (by norm_num [a.te]))

private theorem slab_zero : 0 ∈ a.slab := by simp [slab]

private def χ (t : ℝ) := Real.smoothTransition (2 - 3 * t)

private theorem χ_cd : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem χ_add (t : ℝ) : χ t + χ (1 - t) = 1 := by
  unfold χ
  rw [show 2 - 3 * (1 - t) = 1 - (2 - 3 * t) by ring]
  generalize 2 - 3 * t = x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)), ← add_div,
    div_self (Real.smoothTransition.pos_denom _).ne']

private theorem bound_χ (k : ℕ) :
    ∃ c, ∀ x ∈ a.slab, ‖iteratedFDerivWithin ℝ k (χ ∘ a.t) a.slab x‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (χ_cd.continuous_iteratedFDeriv (finite_order k)).continuousOn
  refine ⟨c * ‖a.t‖ ^ k, fun x hx => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv a.slab_unique
    (((χ_cd.of_le (finite_order k)).comp a.t.contDiff).contDiffAt) hx,
    a.t.iteratedFDeriv_comp_right χ_cd x (finite_order k)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hc _ hx) (by positivity)

private def part (f : E → F) (x : E) : F := χ (a.t x) • f x

private theorem part_near {x : E} (f : E → F) (hx : 1 ≤ a.t x) :
    a.part f =ᶠ[𝓝 x] 0 := by
  have h : 2 / 3 < a.t x := lt_of_lt_of_le (by norm_num) hx
  filter_upwards [a.t.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
  change 2 / 3 < a.t y at hy
  rw [part, χ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  rfl

private theorem part_cd {f : E → F} (hf : ContDiffOn ℝ ∞ f a.slab) :
    ContDiffOn ℝ ∞ (a.part f) a.half := by
  intro x hx
  rcases lt_or_ge (a.t x) 1 with h | h
  · have p := (χ_cd.comp a.t.contDiff).contDiffOn.smul hf
    refine (p x ⟨hx, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (a.t.continuous.continuousAt (Iic_mem_nhds h))] with y hy hy' using ⟨hy, hy'⟩
  · exact (contDiffAt_const.congr_of_eventuallyEq (a.part_near f h)).contDiffWithinAt

private theorem left [CompleteSpace F] :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (f : E → F) (M : ℕ → ℝ), Monotone M → ContDiffOn ℝ ∞ f a.slab →
        (∀ k, ∀ x ∈ a.slab, ‖iteratedFDerivWithin ℝ k f a.slab x‖ ≤ M k) →
        ∃ g, ContDiff ℝ ∞ g ∧ EqOn g (a.part f) a.slab ∧
          ∀ k x, ‖iteratedFDeriv ℝ k g x‖ ≤ C k * M k := by
  choose c hc using a.bound_χ
  have nc k := (norm_nonneg _).trans (hc k 0 a.slab_zero)
  let b k := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c i
  have nb k : 0 ≤ b k := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (nc i))
  refine ⟨fun k => a.cost k * b k, fun k =>
    mul_nonneg (zero_le_one.trans (le_max_left ..)) (nb k), ?_⟩
  intro f M hm hf hb
  have bound k x (hx : x ∈ a.half) :
      ‖iteratedFDerivWithin ℝ k (a.part f) a.half x‖ ≤ b k * M k := by
    rcases le_total (a.t x) 1 with h | h
    · have xs : x ∈ a.slab := ⟨hx, h⟩
      rw [← iteratedFDerivWithin_subset (fun _ hx => hx.1) a.slab_unique a.half_unique
        ((a.part_cd hf).of_le (finite_order k)) xs]
      refine (norm_iteratedFDerivWithin_smul_le (χ_cd.comp a.t.contDiff).contDiffOn hf
        a.slab_unique xs (finite_order k)).trans ?_
      unfold b
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul (mul_le_mul_of_nonneg_left (hc i x xs) (by positivity))
          ((hb _ x xs).trans (hm (Nat.sub_le ..))) (norm_nonneg _)
          (mul_nonneg (by positivity) (nc i))
    · have z := a.part_near f h
      rw [(z.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq z.self_of_nhds k,
        iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (nb _) ((norm_nonneg _).trans (hb _ 0 a.slab_zero))
  obtain ⟨h, h'⟩ := a.half_spec (a.part_cd hf) (fun k => b k * M k) bound
  exact ⟨_, h, fun _ hx => a.extendHalf_eq _ hx.1,
    fun k x => by rw [mul_assoc]; exact h' k x⟩

private def rev : Axis E := ⟨-a.t, -a.e, by simp [a.te]⟩

open scoped Pointwise

private theorem rev_slab (x : E) : x ∈ a.rev.slab ↔ a.e + x ∈ a.slab := by
  simp [slab, rev, a.te]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem rev_sub {x : E} (hx : x ∈ a.slab) : -a.e + x ∈ a.rev.slab := by
  simpa only [a.rev_slab, add_neg_cancel_left]

private theorem rev_eq : a.e +ᵥ a.rev.slab = a.slab := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (a.rev_slab y).mp hy
  · exact fun hx => ⟨_, a.rev_sub hx, add_neg_cancel_left ..⟩

private theorem extend [CompleteSpace F] :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (f : E → F) (M : ℕ → ℝ), Monotone M → ContDiffOn ℝ ∞ f a.slab →
        (∀ k, ∀ x ∈ a.slab, ‖iteratedFDerivWithin ℝ k f a.slab x‖ ≤ M k) →
        ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f a.slab ∧
          ∀ k x, ‖iteratedFDeriv ℝ k g x‖ ≤ C k * M k := by
  obtain ⟨c, nc, L⟩ := a.left (F := F)
  obtain ⟨d, nd, R⟩ := a.rev.left (F := F)
  refine ⟨fun k => c k + d k, fun k => add_nonneg (nc k) (nd k), ?_⟩
  intro f M hm hf hb
  obtain ⟨g, sg, eg, bg⟩ := L f M hm hf hb
  obtain ⟨h, sh, eh, bh⟩ := R (fun x => f (a.e + x)) M hm
    (hf.comp (by fun_prop) (fun x hx => (a.rev_slab x).mp hx)) (fun k x hx => by
      rw [iteratedFDerivWithin_comp_add_left, a.rev_eq]
      exact hb _ _ ((a.rev_slab _).mp hx))
  have sh' : ContDiff ℝ ∞ (fun x => h (-a.e + x)) := by fun_prop
  refine ⟨g + (fun x => h (-a.e + x)), sg.add sh', ?_, ?_⟩
  · intro x hx
    have ht : a.rev.t (-a.e + x) = 1 - a.t x := by simp [rev, a.te]; ring
    rw [Pi.add_apply, eg hx, eh (a.rev_sub hx)]
    simp only [part, add_neg_cancel_left, ht, ← add_smul, χ_add, one_smul]
  · intro k x
    beta_reduce
    rw [iteratedFDeriv_add_apply (sg.of_le (finite_order k)).contDiffAt
      (sh'.of_le (finite_order k)).contDiffAt, iteratedFDeriv_comp_add_left, add_mul]
    exact (norm_add_le ..).trans (add_le_add (bg ..) (bh ..))

end Axis

variable [CompleteSpace F]

/-! ## Simplified statements for compact support -/

private theorem compact_support (a : Axis E) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (f : E → F) (K : Set E), IsCompact K → K ⊆ a.slab →
        (∀ x ∈ a.slab, x ∉ K → f x = 0) → ContDiffOn ℝ ∞ f a.slab →
        ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f a.slab ∧
          ∀ (k : ℕ) (B : ℝ),
            (∀ j ≤ k, ∀ x ∈ a.slab, ‖iteratedFDerivWithin ℝ j f a.slab x‖ ≤ B) →
            ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C k * B := by
  obtain ⟨C, hC, h⟩ := a.extend (F := F)
  refine ⟨C, hC, ?_⟩
  intro f K hK hKs hs hf
  let m (j : ℕ) := ⨆ x : a.slab, ‖iteratedFDerivWithin ℝ j f a.slab x‖
  let M (k : ℕ) := (Finset.range (k + 1)).sup' (by simp) m
  have hm : Monotone M :=
    fun _ _ h => Finset.sup'_mono m (Finset.range_mono (Nat.succ_le_succ h)) _
  have hb j x (hx : x ∈ a.slab) : ‖iteratedFDerivWithin ℝ j f a.slab x‖ ≤ M j := by
    refine le_trans (b := m j) ?_ (Finset.le_sup' m (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    refine le_ciSup (f := fun x : a.slab => ‖iteratedFDerivWithin ℝ j f a.slab x‖) ?_ ⟨x, hx⟩
    have ct := hf.continuousOn_iteratedFDerivWithin (Axis.finite_order j) a.slab_unique
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (ct.mono hKs)
    refine ⟨max b 0, ?_⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    change ‖iteratedFDerivWithin ℝ j f a.slab y‖ ≤ max b 0
    by_cases hy' : y ∈ K
    · exact (hb y hy').trans (le_max_left ..)
    have z : f =ᶠ[𝓝[a.slab] y] 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hy')] using hs
    rw [z.iteratedFDerivWithin_eq (hs y hy hy'), iteratedFDerivWithin_zero]
    simp
  obtain ⟨g, sg, eg, bg⟩ := h f M hm hf hb
  have : Nonempty a.slab := ⟨⟨0, a.slab_zero⟩⟩
  exact ⟨g, sg, eg, fun k B hB x =>
    (bg k x).trans (mul_le_mul_of_nonneg_left (Finset.sup'_le _ m
      (fun j hj => ciSup_le fun x =>
        hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x x.property)) (hC k))⟩

/-- Extension from the unit interval, bounded at each derivative order. -/
public theorem interval :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ f : ℝ → F, ContDiffOn ℝ ∞ f (Icc 0 1) →
        ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f (Icc 0 1) ∧
          ∀ (k : ℕ) (B : ℝ),
            (∀ j ≤ k, ∀ x ∈ Icc 0 1, ‖iteratedFDerivWithin ℝ j f (Icc 0 1) x‖ ≤ B) →
            ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C k * B := by
  let a : Axis ℝ := ⟨.id _ _, 1, rfl⟩
  obtain ⟨C, hc, h⟩ := compact_support a (F := F)
  exact ⟨C, hc, fun f => h f (Icc 0 1) isCompact_Icc (Subset.refl _)
    (fun _ ha hb => (hb ha).elim)⟩

/-- Spacetime extension for spatially compactly supported data. -/
public theorem spacetime {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ univ))
    {K : Set E} (hK : IsCompact K) (hs : ∀ t ∈ Icc 0 1, ∀ x ∉ K, f (t, x) = 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f (Icc 0 1 ×ˢ univ) := by
  let a : Axis (ℝ × E) := ⟨.fst _ _ _, (1, 0), rfl⟩
  have e : Icc 0 1 ×ˢ univ = a.slab := by ext x; simp; rfl
  rw [e] at hf ⊢
  obtain ⟨_, _, h⟩ := compact_support a (F := F)
  obtain ⟨g, hg, hgf, _⟩ := h f (Icc 0 1 ×ˢ K) (isCompact_Icc.prod hK)
    (fun _ hx => hx.1) (fun x hx hn => hs _ hx _ (fun h => hn ⟨hx, h⟩)) hf
  exact ⟨g, hg, hgf⟩

end HarmonicTransfer.Seeley

end

end OAI.MathematicalPhysics.NavierStokes
