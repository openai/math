module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Output
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Angular
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Widening protection at a whole horizon

See Al2.4. Here:
* merging graph heights by a smoothed version of the maximum;
* building a fast-decreasing height profile given exponential decay of
  the angular label in the region where needed;
* a discrete contraction argument used to get the exponential decay
  (`controls`, from the stroboscopic asymptotics);
* uniform speed estimates (`regular`, from a metric station limit);
* `strip`: constructing the barrier and getting speed control
  within the strip it adds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise FastInstances.Elementwise

section

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology NNReal

/-! ## Smooth merge

We use a primitive of smoothTransition, turning on across transition
width δ. Its derivative `weight` goes from zero to one. -/

def weight (δ t : ℝ) := Real.smoothTransition (t / δ)

def primitive (δ t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, weight δ s

/-- A smooth merge lying between x and max x y.
The derivative is a convex combination with weight `weight δ (y - x)`
on the second variable. If that weight is positive, we're within δ
of y. If it's less than one, we're within δ **times weight** of x. -/
def merge (δ x y : ℝ) := x + primitive δ (y-x)

lemma weight_cd (δ) : ContDiff ℝ ∞ (weight δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)

lemma weight_nonneg (δ t) : 0 ≤ weight δ t := Real.smoothTransition.nonneg _
lemma weight_le (δ t) : weight δ t ≤ 1 := Real.smoothTransition.le_one _

lemma primitive_deriv (δ t : ℝ) : HasDerivAt (primitive δ) (weight δ t) t :=
  (weight_cd δ).continuous.integral_hasStrictDerivAt _ _ |>.hasDerivAt

lemma primitive_cd (δ : ℝ) : ContDiff ℝ ∞ (primitive δ) := by
  have d : deriv (primitive δ) = weight δ := funext fun t => (primitive_deriv δ t).deriv
  exact (contDiff_succ_iff_deriv (n := ∞)).mpr
    ⟨fun t => (primitive_deriv δ t).differentiableAt, by simp, d ▸ weight_cd δ⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E → ℝ} {q : E}

lemma merge_cd (δ) (hx : ContDiffAt ℝ 2 x q) (hy : ContDiffAt ℝ 2 y q) :
    ContDiffAt ℝ 2 (fun q => merge δ (x q) (y q)) q :=
  hx.add (((primitive_cd δ).of_le (by decide)).contDiffAt.comp q (hy.sub hx))

lemma merge_fderiv (δ) (hx : DifferentiableAt ℝ x q) (hy : DifferentiableAt ℝ y q) :
    fderiv ℝ (fun q => merge δ (x q) (y q)) q =
      fderiv ℝ x q + weight δ (y q - x q) • (fderiv ℝ y q - fderiv ℝ x q) :=
  (hx.hasFDerivAt.add ((primitive_deriv δ _).comp_hasFDerivAt q
    (hy.hasFDerivAt.sub hx.hasFDerivAt))).fderiv

end

lemma primitive_zero (δ : ℝ) : primitive δ 0 = 0 := intervalIntegral.integral_same

lemma primitive_diff (δ : ℝ) {a b : ℝ} (h : a ≤ b) :
    ∃ c ∈ Icc a b, primitive δ b - primitive δ a = weight δ c * (b-a) := by
  rcases h.eq_or_lt with rfl | h'
  · exact ⟨_, left_mem_Icc.mpr h, by simp⟩
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (primitive δ) (weight δ) h'
    (primitive_cd δ).continuous.continuousOn (fun t _ => primitive_deriv δ t)
  exact ⟨c, Ioo_subset_Icc_self hc, ((eq_div_iff (sub_pos.mpr h').ne').mp e).symm⟩

lemma merge_dist (δ : ℝ) {x x' y y' b : ℝ} (hx : dist x x' ≤ b) (hy : dist y y' ≤ b) :
    dist (merge δ x y) (merge δ x' y') ≤ b := by
  wlog h : y'-x' ≤ y-x generalizing x x' y y'
  · rw [dist_comm]
    exact this (by rwa [dist_comm]) (by rwa [dist_comm]) (le_of_not_ge h)
  obtain ⟨c, -, hc⟩ := primitive_diff δ h
  rw [Real.dist_eq, abs_le] at hx hy ⊢
  have hlo : 0 ≤ primitive δ (y-x) - primitive δ (y'-x') :=
    hc.symm ▸ mul_nonneg (weight_nonneg ..) (sub_nonneg.mpr h)
  have hhi := hc.trans_le (mul_le_of_le_one_left (sub_nonneg.mpr h) (weight_le ..))
  unfold merge
  constructor
  · linarith only [hx.1, hlo]
  · linarith only [hy.2, hhi]

structure MergeProperties (δ x y : ℝ) : Prop where
  lower : x ≤ merge δ x y
  upper : merge δ x y ≤ max x y
  first : weight δ (y-x) < 1 → y-x < δ ∧ merge δ x y - x ≤ δ * weight δ (y-x)
  second : 0 < weight δ (y-x) → |merge δ x y - y| ≤ δ

lemma merge_properties {δ : ℝ} (hδ : 0 < δ) (x y) : MergeProperties δ x y := by
  rcases le_total y x with h | h
  · obtain ⟨c, hc, e⟩ := primitive_diff δ (sub_nonpos.mpr h)
    have hw {a} (ha : a ≤ 0) : weight δ a = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hδ.le)
    rw [primitive_zero, hw hc.2, zero_mul, zero_sub, neg_eq_zero] at e
    constructor <;> simp [merge, e, hw (sub_nonpos.mpr h), (sub_nonpos.mpr h).trans_lt hδ]
  have ht := sub_nonneg.mpr h
  obtain ⟨c, hc, e⟩ := primitive_diff δ ht
  rw [primitive_zero, sub_zero, sub_zero] at e
  have lo := mul_nonneg (weight_nonneg δ c) ht
  have hi := mul_le_of_le_one_left ht (weight_le δ c)
  have hw {a} (ha : δ ≤ a) : weight δ a = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr ha)
  constructor <;> unfold merge
  · simpa [e] using lo
  · rw [max_eq_right h, e]
    exact add_le_of_le_sub_left hi
  · intro hh
    have hy : y-x < δ := lt_of_not_ge (fun h => hh.ne (hw h))
    have hm : weight δ c ≤ weight δ (y-x) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right hc.2 hδ.le)
    rw [add_sub_cancel_left, e, mul_comm δ]
    exact ⟨hy, mul_le_mul hm hy.le ht (weight_nonneg ..)⟩
  · intro _
    rw [abs_le]
    constructor
    · rcases le_total (y-x) δ with h' | h'
      · linarith only [h', lo, e]
      obtain ⟨c', hc', e'⟩ := primitive_diff δ h'
      obtain ⟨c'', -, e''⟩ := primitive_diff δ hδ.le
      rw [primitive_zero, sub_zero, sub_zero] at e''
      rw [hw hc'.1, one_mul] at e'
      linarith only [e', e'', mul_nonneg (weight_nonneg δ c'') hδ.le]
    · linarith only [hi, e, hδ]

/-! ## Height profiles -/

abbrev Pair := ℝ × V 3
abbrev unit : Set (V 3) := {x | rad x = 1}
def Domain (o : ℝ) := Iio o ×ˢ unit

/-- Rescaled label. We want this bounded and uniformly Lipschitz
in angular position, up to half time, on a region where one can
need protection. D here is gate radius minus horizon radius. -/
def offset (label : Pair → V 3) (star : V 3) (α : ℝ) (q : Pair) : V 3 :=
  Real.exp (-α * q.1) • (label q - star)

def sector (D : Pair → ℝ) (σ t : ℝ) : Set (V 3) :=
  unit ∩ {x | D (t, x) ≤ 2*σ}

structure Bounds {E : Type*} [NormedAddCommGroup E]
    (C : ℝ≥0) (s : Set (V 3)) (f : V 3 → E) : Prop where
  le (x) : x ∈ s → ‖f x‖ ≤ C
  lip : LipschitzOnWith C f s

def Controls (o : ℝ) (label : Pair → V 3) (star : V 3) (D : Pair → ℝ) : Prop :=
  ∃ σ > 0, ∃ α > 0, ∃ C, ∀ t < o/2,
    Bounds C (sector D σ t) (fun x => offset label star α (t, x))

/-- A collar profile `ψ`, whose small multiple squared will be the
outward shift of half of a pair of barriers.
The derivative is tested along vectors `(1, v)` keeping label constant.
Folding time at 0; solution top margin at o. -/
structure Profile (o : ℝ) (label : Pair → V 3) (star : V 3) (D : Pair → ℝ)
    (A σ : ℝ) (ψ : Pair → ℝ) : Prop where
  pos : 0 < σ
  cd {q : Pair} : q ∈ Domain o → ContDiffAt ℝ 2 ψ q
  bound : ∃ C, ∀ t < o, Bounds C unit (fun x => ψ (t, x))
  nonneg (q) : 0 ≤ ψ q
  taper {q : Pair} : o/2 ≤ q.1 → ψ q = 0
  falling {q : Pair} : q ∈ Domain o → D q < σ → ∀ v, fderiv ℝ label q (1, v) = 0 →
    fderiv ℝ ψ q (1, v) ≤ -A * ψ q
  vanishes {q : Pair} : label q = star → ψ q = 0
  power : ∃ n : ℕ, ∀ q : Pair, q.1 ≤ 0 → D q < σ → dist (label q) star ^ n ≤ ψ q

namespace Profile

private def drop (b : ℝ) (t : ℝ) := Real.smoothTransition ((b-t)/b)

private lemma low (b t : ℝ) : 0 ≤ drop b t := Real.smoothTransition.nonneg _
private lemma high (b t : ℝ) : drop b t ≤ 1 := Real.smoothTransition.le_one _

private lemma drop_cd (b) : ContDiff ℝ ∞ (drop b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const b)

private lemma bottom {b t} (hb : 0 < b) (ht : t ≤ 0) : drop b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hb).mpr (by linarith only [ht]))

private lemma top {b t} (hb : 0 < b) (ht : b ≤ t) : drop b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hb.le)

private lemma decay {b} (hb : 0 < b) (t) : deriv (drop b) t ≤ 0 := by
  refine Antitone.deriv_nonpos ?_
  exact fun x y h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub le_rfl h) hb.le)

private def shape (o : ℝ) (label : Pair → V 3) (star : V 3) (D : Pair → ℝ)
    (σ α : ℝ) (n : ℕ) (q : Pair) : ℝ :=
  drop (o/2) q.1 * drop σ (D q - σ) * rad (offset label star α q) ^ (2*n)

/-- Compose on a bounded set. -/
private lemma comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (h : ContDiff ℝ 1 f) (C : ℝ≥0) :
    ∃ K, ∀ (s) (g : V 3 → E), Bounds C s g → Bounds K s (f ∘ g) := by
  have hk := isCompact_closedBall (0 : E) C
  obtain ⟨r, hr⟩ := (hk.image h.continuous.norm).bddAbove
  obtain ⟨L, hL⟩ := h.locallyLipschitz.locallyLipschitzOn |>.exists_lipschitzOnWith_of_compact hk
  refine ⟨max r.toNNReal (L*C), fun s g hg => ?_⟩

  have hs : MapsTo g s (Metric.closedBall 0 C) :=
    fun x hx => mem_closedBall_zero_iff.mpr (hg.le x hx)
  refine ⟨fun x hx => ?_, (hL.comp hg.lip hs).weaken (le_max_right ..)⟩
  have := hr (mem_image_of_mem (fun x => ‖f x‖) (hs hx))
  exact this.trans ((show r ≤ r.toNNReal by simp).trans (NNReal.coe_le_coe.mpr (le_max_left ..)))

private lemma product {a : ℝ} (ha : ‖a‖ ≤ 1) {f g : V 3 → ℝ} {s s' : Set (V 3)} {C K}
    (hf : Bounds C s f) (hg : Bounds K s' g) (hz : ∀ x ∈ s, x ∉ s' → f x = 0) :
    Bounds (C*K + C*K) s (fun x => a * f x * g x) := by
  simp_rw [mul_assoc]
  have base {x} (hx : x ∈ s) : ‖f x * g x‖ ≤ C*K := by
    by_cases h : x ∈ s'
    · exact (norm_mul_le ..).trans (mul_le_mul (hf.le x hx) (hg.le x h) (norm_nonneg _) C.coe_nonneg)
    · rw [hz x hx h, zero_mul, norm_zero]
      positivity
  refine ⟨fun x hx => ?_, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  · rw [norm_mul, NNReal.coe_add, NNReal.coe_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (base hx)).trans (le_add_of_nonneg_right (by positivity))
  have aux {x y} (hx : x ∈ s) (hy : y ∈ s) (hx' : x ∈ s') :
      dist (f x*g x) (f y*g y) ≤ (C*K+C*K)*dist x y := by
    rw [add_mul]
    refine (dist_triangle _ (f y*g x) _).trans (add_le_add ?_ ?_)
    · rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm, mul_right_comm (C:ℝ)]
      exact mul_le_mul (hf.lip.dist_le_mul _ hx _ hy) (hg.le _ hx') (norm_nonneg _) (by positivity)
    · by_cases hy' : y ∈ s'
      · rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, mul_assoc]
        exact mul_le_mul (hf.le _ hy) (hg.lip.dist_le_mul _ hx' _ hy') dist_nonneg C.coe_nonneg
      · rw [hz y hy hy', zero_mul, zero_mul, dist_self]
        positivity
  intro x hx y hy
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  refine (mul_le_of_le_one_left dist_nonneg ha).trans ?_
  by_cases h : x ∈ s'
  · exact aux hx hy h
  by_cases h' : y ∈ s'
  · rw [dist_comm, dist_comm x y]; exact aux hy hx h'
  rw [hz x hx h, hz y hy h', zero_mul, zero_mul, dist_self]
  positivity

theorem build {o : ℝ} (ho : 0 < o) {label : Pair → V 3} {star : V 3} {D : Pair → ℝ}
    (cdL : ∀ q ∈ Domain o, ContDiffAt ℝ 2 label q)
    (cdD : ∀ q ∈ Domain o, ContDiffAt ℝ 2 D q)
    (bound : ∃ C, ∀ t < o, Bounds C unit (fun x => D (t, x)))
    (h : Controls o label star D) (A : ℝ) :
    ∃ σ ψ, Profile o label star D A σ ψ := by
  obtain ⟨σ, hσ, α, hα, C, hC⟩ := h
  obtain ⟨K, hK⟩ := bound
  have ho' := half_pos ho
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (A/(2*α)))
  have np : 0 < (n:ℝ) := (lt_of_le_of_lt (le_max_left ..) hn)
  have ne : 2*n ≠ 0 := by exact_mod_cast (show (2:ℝ)*n ≠ 0 by positivity)
  have ha : A ≤ 2*n*α := by
    rw [mul_comm (2:ℝ), mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans hn.le)
  have cd (q) (hq : q ∈ Domain o) :
      ContDiffAt ℝ 2 (shape o label star D σ α n) q := by
    have E := ((contDiffAt_const (c := -α)).mul contDiffAt_fst).exp.smul
      ((cdL q hq).sub (contDiffAt_const (c := star)))

    unfold shape offset
    simp_rw [pow_mul]
    exact ((((drop_cd _).of_le (by decide)).contDiffAt.comp _ contDiffAt_fst).mul
      (((drop_cd _).of_le (by decide)).contDiffAt.comp _ ((cdD q hq).sub contDiffAt_const))).mul
      (contDiff_sq_rad.pow n |>.contDiffAt.comp _ E)
  refine ⟨σ, shape o label star D σ α n, hσ, cd _, ?_, fun q =>
    mul_nonneg (mul_nonneg (low ..) (low ..)) (pow_nonneg (rad_nonneg _) _),
    ?_, ?_, ?_, ?_⟩
  · have c₀ : ContDiff ℝ 1 (fun x : ℝ => drop σ (x-σ)) :=
      ((drop_cd _).of_le (by decide)).comp (contDiff_id.sub contDiff_const)
    have c₁ : ContDiff ℝ 1 (fun x : V 3 => rad x ^ (2*n)) := by
      simp_rw [pow_mul]
      exact contDiff_sq_rad.pow n
    obtain ⟨r, hr⟩ := comp c₀ K
    obtain ⟨s, hs⟩ := comp c₁ C
    refine ⟨r*s+r*s, fun t ht => ?_⟩
    by_cases h : t < o/2
    · exact product (a := drop _ _)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (low ..)]; exact high ..)
        (hr _ _ (hK _ ht)) (hs _ _ (hC _ h)) (fun x hx hn => top hσ
          (by
            have : ¬ D (t, x) ≤ 2*σ := fun h => hn ⟨hx, h⟩
            linarith only [this]))
    · unfold shape
      simp only [top ho' (le_of_not_gt h), zero_mul]
      exact ⟨fun x _ => by rw [norm_zero]; positivity,
        lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ => by rw [dist_self]; positivity⟩
  · intro q hq
    simp [shape, top ho' hq]
  · intro q hq hd v he
    let ℓ (s : ℝ) := q + s • (1, v)
    have hv : HasDerivAt ℓ (1, v) 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const ((1, v) : Pair)).const_add q)
    have h₀ : ℓ 0 = q := by simp [ℓ]
    let p (x : V 3) := rad (x-star) ^ (2*n)
    have hp : Differentiable ℝ p := by
      unfold p
      simp_rw [pow_mul]
      exact (((contDiff_sq_rad.pow n).comp (contDiff_id.sub contDiff_const)).differentiable one_ne_zero)
    let B := 2*(n:ℝ)*α
    have local_eq (x : Pair) (hx : D x < σ) : shape o label star D σ α n x =
        (drop (o/2) x.1 * Real.exp (-B*x.1)) * p (label x) := by
      rw [shape, bottom hσ (sub_nonpos.mpr hx.le), mul_one, offset,
        rad_smul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
      have : ↑(2*n) * (-α*x.1) = -B*x.1 := by dsimp [B]; push_cast; ring
      rw [this]
    have hf := (((cd q hq).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv h₀.symm)
    have hl := (((cdL q hq).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv h₀.symm)
    rw [he] at hl
    have ht : HasDerivAt (fun t => (ℓ t).1) 1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivAt 0 hv
    have hg := ((((drop_cd (o/2)).differentiable (by decide)) _).hasDerivAt.comp _ ht |>.mul
      ((ht.const_mul (-B)).exp)).mul ((hp _).hasFDerivAt.comp_hasDerivAt _ hl)
    rw [hf.unique (hg.congr_of_eventuallyEq ?_)]
    · rw [local_eq q hd]
      simp only [Function.comp_apply, Pi.mul_apply, h₀, map_zero, mul_zero, mul_one, add_zero]
      rw [← mul_assoc (-A), mul_comm (-A), mul_assoc _ _ (-A)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (rad_nonneg _) _)
      refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
        (decay ho' _) (Real.exp_pos _).le)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (neg_le_neg ha) (Real.exp_pos _).le) (low ..)
    · have h : Tendsto ℓ (𝓝 0) (𝓝 q) := h₀ ▸ hv.continuousAt
      filter_upwards [((cdD q hq).continuousAt.tendsto.comp h).eventually (gt_mem_nhds hd)] with s hs
      exact local_eq _ hs
  · intro q h
    simp [shape, offset, h, ne]
  · refine ⟨2*n, fun q h hd => ?_⟩
    rw [shape, bottom hσ (sub_nonpos.mpr hd.le), bottom ho' h, one_mul, one_mul,
      offset, rad_smul, abs_of_pos (Real.exp_pos _), dist_eq_norm]
    have h₁ : 1 ≤ Real.exp (-α*q.1) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le) h)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_rad _).trans (le_mul_of_one_le_left (rad_nonneg _) h₁)) _

end Profile

/-! ## Label decay by a discrete contraction

We isolate a simple iteration estimate. On a sequence of seams,
assume:

* from seam j+1 to seam j we have maps eventually contracting on
  the complement of a given ball, and mapping it to itself;
* they are globally uniformly Lipschitz; and any fixed smaller
  concentric ball enjoys a forward expansion property;
* there is a Lipschitz field g on each seam, with the recurrence
  g(j+1)(x) = 2 • g(j)(project x).

Then g is uniformly Lipschitz on complements of arbitrarily small
concentric balls. First do it outside the given ball, by induction on j.
Then use the expansion and global Lipschitz properties to halve
the radius as many times as required.
-/

def outside (src : V 3) (r : ℝ) := unit ∩ {x | r ≤ dist x src}

structure Contracts (src : V 3) (r : ℝ) (f : ℕ → V 3 → V 3) : Prop where
  pos : 0 < r
  expands : ∀ d ∈ Ioc 0 r, ∀ᶠ j in atTop, MapsTo (f j) (outside src (d/2)) (outside src d)
  lip : ∃ C, ∀ᶠ j in atTop, LipschitzOnWith C (f j) unit
  contracts : ∀ᶠ j in atTop, LipschitzOnWith (1/2) (f j) (outside src r)

private lemma lift {f g g' : V 3 → V 3} {s t : Set (V 3)} {C D : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hm : MapsTo f s t)
    (hg : LipschitzOnWith D g t)
    (e : ∀ x ∈ s, g' x = (2:ℝ) • g (f x)) :
    LipschitzOnWith (D * (2*C)) g' s := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  rw [e x hx, e y hy, dist_smul₀, Real.norm_of_nonneg (by norm_num)]
  rw [mul_left_comm D, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hg.comp hf hm).dist_le_mul x hx y hy) (by norm_num)

lemma Contracts.field {src r f} (h : Contracts src r f) {g : ℕ → V 3 → V 3}
    (lip : ∀ j, ∃ C, LipschitzOnWith C (g j) unit)
    (step : ∀ᶠ j in atTop, ∀ x ∈ unit, g (j+1) x = (2:ℝ) • g j (f j x))
    {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ᶠ j in atTop, LipschitzOnWith C (g j) (outside src d) := by
  have all (k : ℕ) :
      ∃ C, ∀ᶠ j in atTop, LipschitzOnWith C (g j) (outside src (r/2^k)) := by
    induction k with
    | zero =>
      rw [pow_zero, div_one]
      obtain ⟨n, hn⟩ := eventually_atTop.1
        ((step.and h.contracts).and (h.expands r ⟨h.pos, le_rfl⟩))
      obtain ⟨C, hC⟩ := lip n
      refine ⟨C, eventually_atTop.2 ⟨n, fun j hj => ?_⟩⟩
      induction j, hj using Nat.le_induction with
      | base => exact hC.mono inter_subset_left
      | succ j hj ih =>
        obtain ⟨⟨e, hf⟩, hm⟩ := hn j hj
        have hh : MapsTo (f j) (outside src r) (outside src r) :=
          fun _ hx => hm ⟨hx.1, (half_lt_self h.pos).le.trans hx.2⟩
        have := lift hf hh ih (fun x hx => e x hx.1)
        simpa using this
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨D, hD⟩ := h.lip
      refine ⟨C * (2*D), ?_⟩
      have m := h.expands (r/2^k) ⟨div_pos h.pos (by positivity),
        div_le_self h.pos.le (one_le_pow₀ (by norm_num))⟩
      rw [pow_succ, ← div_div]
      obtain ⟨n, hn⟩ := eventually_atTop.1 (((step.and m).and hC).and hD)
      refine eventually_atTop.2 ⟨n+1, ?_⟩
      rintro (_ | j) hj
      · omega
      obtain ⟨⟨⟨e, hm⟩, a⟩, b⟩ := hn j (by omega)
      exact lift (b.mono inter_subset_left) hm a (fun x hx => e x hx.1)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r/d) (by norm_num : (1:ℝ) < 2)
  obtain ⟨C, hC⟩ := all k
  refine ⟨C, hC.mono fun j hh => hh.mono fun x hx => ⟨hx.1, le_trans (a := r/2^k) (b := d) ?_ hx.2⟩⟩
  exact ((div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀' hd).mp hk)).le

/-! ## Compactness helpers -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

lemma lip_on (hK : IsCompact K) {g : E → F} (h : ∀ x ∈ K, ContDiffAt ℝ 1 g x) :
    ∃ C, LipschitzOnWith C g K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK ?_
  intro x hx
  obtain ⟨C, U, hU, l⟩ := (h _ hx).exists_lipschitzOnWith
  exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, l⟩

lemma tends_lip {ι : Type*} {l : Filter ι} (hK : IsCompact K)
    {f : ι → E → F} {g : E → F} (h : TendsCOn 1 l f g K) :
    ∃ C, ∀ᶠ i in l, LipschitzOnWith C (f i) K := by
  obtain ⟨C, hC⟩ := lip_on hK (fun x hx => (h x hx).contDiffAt)
  refine ⟨1 + C, (h.eventually_lipschitzOnWith_sub hK le_rfl zero_lt_one).mono fun i hi => ?_⟩
  simpa using hi.add hC

end

/-- Uniform strict lower bound on compacta for a converging or locally bounded family. -/
lemma clearance {ι E : Type*} [TopologicalSpace E] {l : Filter ι} {K : Set E}
    (hK : IsCompact K) {f : ι → E → ℝ}
    (h : ∀ x ∈ K, ∃ d > 0, ∀ᶠ z in l ×ˢ 𝓝 x, d < f z.1 z.2) :
    ∃ d > 0, ∀ᶠ i in l, ∀ x ∈ K, d < f i x := by
  have a : ∀ᶠ y in (𝓝[>] (0:ℝ)) ×ˢ l, ∀ x ∈ K, y.1 < f y.2 x := by
    refine hK.eventually_all fun x hx => ?_
    obtain ⟨d, hd, h⟩ := h x hx
    filter_upwards [tendsto_fst.eventually (tendsto_fst.eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd))),
      ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd).eventually h] with _ ha hb
    exact lt_trans ha hb
  exact (Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin) a.curry).exists

private lemma compact_unit : IsCompact unit := isCompact_rad_eq 1

lemma unit_diam {x y : V 3} (hx : rad x = 1) (hy : rad y = 1) : dist x y ≤ 2 :=
  calc dist x y = ‖x - y‖ := dist_eq_norm ..
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le ..
    _ ≤ rad x + rad y := add_le_add (norm_le_rad _) (norm_le_rad _)
    _ = 2 := by rw [hx, hy]; norm_num

lemma Bounds.mono {E : Type*} [NormedAddCommGroup E] {C C'} {s t} {f : V 3 → E}
    (h : Bounds C s f) (hc : C ≤ C') (ht : t ⊆ s) : Bounds C' t f :=
  ⟨fun x hx => (h.le x (ht hx)).trans hc, (h.lip.weaken hc).mono ht⟩

private lemma bound_from_zero {s} (hs : s ⊆ unit) {C} {f : V 3 → V 3} {y}
    (h : LipschitzOnWith C f s) (hy : y ∈ s) (hz : f y = 0) : Bounds (C*2) s f := by
  refine ⟨fun x hx => ?_, h.weaken (le_mul_of_one_le_right (by positivity) (by norm_num))⟩
  rw [← dist_zero_right, ← hz, NNReal.coe_mul, NNReal.coe_ofNat]
  exact (h.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left (unit_diam (hs hx) (hs hy)) C.coe_nonneg)

private lemma lip_slice {f : Pair → V 3} {C I} (h : LipschitzOnWith C f (I ×ˢ unit))
    {t} (ht : t ∈ I) : LipschitzOnWith C (fun x => f (t, x)) unit := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  simpa [Prod.dist_eq] using h.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩

/-- Cover times below a seam by adjacent seam pairs, indexed by right end. -/
lemma cover {T : ℝ} (hT : 0 < T) {t : ℝ} {n : ℕ} (ht : t ≤ Graph.HJ.seam T n) :
    ∃ j ≥ n, ∃ s ∈ Icc (-T) 0, t = Graph.HJ.seam T j + s := by
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop n).and
    ((Graph.HJ.seam_tendsto hT).eventually (eventually_lt_atBot t))).exists
  induction k, hk using Nat.le_induction with
  | base => exact False.elim ((not_lt_of_ge ht) h)
  | succ j hj ih =>
    rcases le_or_gt t (Graph.HJ.seam T j) with h' | h'
    · exact ⟨j, hj, _, ⟨by linarith only [h, Graph.HJ.seam_succ T j], sub_nonpos.mpr h'⟩,
        (add_sub_cancel ..).symm⟩
    · exact ih h'

/-! ## Angular dynamics

Apply the contraction argument to horizon labels.
-/

section
open Graph Graph.HJ SphereField
variable {o T : ℝ} {m : NSModel} {h : Horizon} {v depth}
  (g : m.Good T) (a : h.Along o T m v depth)

include g a

private lemma time (j) : seam T j < o := (seam_nonpos g.T_pos.le j).trans_lt a.field.zero_mem

private lemma project (j : ℕ) (s : ℝ) (hs : seam T j + s < o)
    {x : V 3} (hx : rad x = 1) (α : ℝ) :
    offset h.label h.star α (seam T j + s, x) =
      Real.exp (-α * s) • offset h.label h.star α
        (seam T j, (odeC v).flow (seam T j + s) x (seam T j)) := by
  rw [offset, offset, a.label, a.field.label_flow hs (time g a j) hx, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- The limiting seam dynamics imply the contraction properties
for actual seam maps. -/
private lemma contracts :
    Contracts m.src m.radius (fun j x => (odeC v).flow (seam T (j+1)) x (seam T j)) := by
  have hc : TendsCOn 1 atTop
      (fun j x => (odeC v).flow (seam T (j+1)) x (seam T j))
      (fun x => φ m.B (T, x)) unit :=
    fun _ => NS.block_tends g.field a.tends
  refine ⟨g.model.pos, ?_, tends_lip compact_unit hc, ?_⟩
  · intro d hd
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc.tendstoUniformlyOn compact_unit) d hd.1]
      with j hj x hx
    refine ⟨a.field.rad_flow (time g a (j+1)) (time g a j) hx.1, ?_⟩
    simp only [mem_ofPred_eq]
    by_contra! hf
    have hh : dist (φ m.B (T, x)) m.src < d + d :=
      (dist_triangle ..).trans_lt (add_lt_add (hj x hx.1) hf)
    have h0 := g.model.src_contract hx.1
      (hh.le.trans (by linarith only [hd.2]))
    have hx' : d/2 ≤ dist x m.src := hx.2
    linarith only [h0, hh, hx']
  · filter_upwards [hc.eventually_dist_le compact_unit le_rfl (by norm_num : (0:ℝ) < 1/4)]
      with j hj
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => (hj x hx.1 y hy.1).trans ?_
    push_cast
    linarith only [g.model.sink_contract hx.1 hy.1 hx.2 hy.2]

variable {α : ℝ}

omit g in
private lemma last (s : ℝ) :
    ∃ C, ∀ t ∈ Icc s (o/2), Bounds C unit (fun x => offset h.label h.star α (t, x)) := by
  have ho : 0 < o := a.field.zero_mem
  rw [a.label]
  have cd : ∀ q ∈ Icc s (o/2) ×ˢ unit, ContDiffAt ℝ 1 (offset (label v) h.star α) q :=
    fun _ hq => (contDiffAt_const.mul contDiffAt_fst).exp.smul
      ((a.field.cd_label (hq.1.2.trans_lt (half_lt_self ho)) hq.2).sub contDiffAt_const)
  obtain ⟨C, hC⟩ := lip_on (isCompact_Icc.prod compact_unit) cd
  refine ⟨C * 2, fun t ht => ?_⟩
  have hto := ht.2.trans_lt (half_lt_self ho)
  exact bound_from_zero Subset.rfl (lip_slice hC ht)
    (a.field.rad_φ hto a.stats.star_mem) (by simp [offset, a.field.label_φ hto a.stats.star_mem])

/-- Lipschitz label decay at seams. -/
private lemma seam_bounds (eqn : Real.exp (-α * -T) = 2)
    {d} (hd : 0 < d) (hd' : d ≤ m.radius) :
    ∃ C, ∀ᶠ j in atTop, Bounds C (outside m.src d)
      (fun x => offset h.label h.star α (seam T j, x)) := by
  let f := fun j x => offset h.label h.star α (seam T j, x)
  have lip (j) : ∃ C, LipschitzOnWith C (f j) unit := by
    obtain ⟨C, hC⟩ := last a (α := α) (seam T j)
    exact ⟨_, (hC _ ⟨le_rfl, (seam_nonpos g.T_pos.le j).trans (half_pos a.field.zero_mem).le⟩).lip⟩
  have step (j x) (hx : x ∈ unit) :
      f (j+1) x = (2:ℝ) • f j ((odeC v).flow (seam T (j+1)) x (seam T j)) := by
    unfold f
    have e : seam T j + -T = seam T (j+1) := by linarith only [seam_succ T j]
    rw [← e, project g a _ _ (e.symm ▸ time g a (j+1)) hx, eqn]
  obtain ⟨C, hC⟩ := (contracts g a).field lip (.of_forall step) hd
  refine ⟨C*2, ?_⟩
  filter_upwards [hC, a.stats.tendsto_star.dist tendsto_const_nhds |>.eventually
    (lt_mem_nhds g.model.apart)] with j hj hs
  refine bound_from_zero inter_subset_left hj
    ⟨a.field.rad_φ (time g a j) a.stats.star_mem, hd'.trans (le_of_lt hs)⟩ ?_
  simp [offset, a.label, a.field.label_φ (time g a j) a.stats.star_mem]

/-- Convergence of maps projecting to the end seam. -/
private lemma tends :
    TendsCOn 1 atTop
      (fun j (q : Pair) => (odeC v).flow (seam T j + q.1) q.2 (seam T j))
      (label m.B) (Icc (-T) 0 ×ˢ unit) := by
  rintro ⟨t, x⟩ hx
  have hc : ContDiffAt ℝ 1 (fun q : Pair => (q.1, q.2, (0:ℝ))) (t, x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  simpa only [add_zero] using! hc.tendsCAt.andThen (NS.flow_tends g.field a.tends t 0 hx.2)

variable {D D' : Pair → ℝ}
  (conv : ∀ q, rad q.2 = 1 → Tendsto (fun z => shift (seam T z.1) D z.2)
    (atTop ×ˢ 𝓝 q) (𝓝 (D' q)))
  (pin : ∀ t, 0 < D' (t, φ m.B (t, m.src)))

include conv pin

/-- On the sector of interest, projections stay away from
the limiting seam-source. This is the role of the pin margin. -/
private lemma apart :
    ∃ σ > 0, σ ≤ m.radius ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc (-T) 0,
      MapsTo (fun x => (odeC v).flow (seam T j + t) x (seam T j))
        (sector D σ (seam T j + t)) (outside m.src σ) := by
  let f j (q : Pair) := max (shift (seam T j) D q)
    (dist ((odeC v).flow (seam T j + q.1) q.2 (seam T j)) m.src)
  have local_pos (q) (hq : q ∈ Icc (-T) 0 ×ˢ unit) :
      ∃ d > 0, ∀ᶠ z in atTop ×ˢ 𝓝 q, d < f z.1 z.2 := by
    have h : 0 < max (D' q) (dist (label m.B q) m.src) := by
      rw [lt_max_iff]
      rcases eq_or_ne (label m.B q) m.src with e | e
      · left
        simpa only [← e, g.field.φ_label (show q.1 ∈ univ from trivial) hq.2] using pin q.1
      · exact Or.inr (dist_pos.mpr e)
    exact ⟨_, half_pos h, ((conv q hq.2).max
      ((tends g a q hq).tendsto.dist tendsto_const_nhds)).eventually
        (lt_mem_nhds (half_lt_self h))⟩
  obtain ⟨d, hd, h⟩ := clearance (isCompact_Icc.prod compact_unit) local_pos
  refine ⟨min (d/2) m.radius, lt_min (half_pos hd) g.model.pos, min_le_right .., ?_⟩
  filter_upwards [h] with j hj t ht x hx
  have ho : seam T j + t < o := (add_le_of_nonpos_right ht.2).trans_lt (time g a j)
  refine ⟨a.field.rad_flow ho (time g a j) hx.1, ?_⟩
  have hs : min (d/2) m.radius ≤ d/2 := min_le_left ..
  have hD : shift (seam T j) D (t, x) ≤ d := le_trans hx.2 (by linarith only [hs])
  have := (lt_max_iff.mp (hj (t, x) ⟨ht, hx.1⟩)).resolve_left hD.not_gt
  exact (hs.trans (half_lt_self hd).le).trans this.le

omit g a conv pin in
private lemma compose {s t : Set (V 3)} {C L} {g f F : V 3 → V 3}
    {b : ℝ} (hb : ‖b‖ ≤ 2) (hg : Bounds C t g) (hf : LipschitzOnWith L f s)
    (hm : MapsTo f s t) (e : ∀ x ∈ s, F x = b • g (f x)) :
    Bounds (2 * (C * max 1 L)) s F := by
  constructor
  · intro x hx
    rw [e x hx, norm_smul, NNReal.coe_mul, NNReal.coe_ofNat]
    have hc : C ≤ C * max 1 L := le_mul_of_one_le_right (by positivity) (le_max_left ..)
    exact mul_le_mul hb ((hg.le _ (hm hx)).trans hc) (norm_nonneg _) (by norm_num)
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
    rw [e x hx, e y hy, dist_smul₀, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
    exact mul_le_mul hb
      ((hg.lip.comp (hf.weaken (le_max_right ..)) hm).dist_le_mul x hx y hy) dist_nonneg (by norm_num)

/-- Rescaled label decay from limiting north–south dynamics. -/
theorem controls : Controls o h.label h.star D := by
  let α := Real.log 2 / T
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) g.T_pos
  have eqn : Real.exp (-α * -T) = 2 := by
    rw [neg_mul_neg, div_mul_cancel₀ _ g.T_pos.ne', Real.exp_log (by norm_num : (0:ℝ) < 2)]
  obtain ⟨σ, hσ, hσ', hm⟩ := apart g a conv pin
  obtain ⟨C, hc⟩ := seam_bounds g a eqn hσ hσ'
  obtain ⟨L, hl⟩ := tends_lip (isCompact_Icc.prod compact_unit) (tends g a)
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hc.and hl).and hm)
  obtain ⟨B, hb⟩ := last a (α := α) (seam T n)
  refine ⟨σ, hσ, α, hα, max B (2 * (C * max 1 L)), fun t ht => ?_⟩
  rcases le_total (seam T n) t with ht' | ht'
  · exact (hb _ ⟨ht', ht.le⟩).mono (le_max_left ..) inter_subset_left
  obtain ⟨j, hj, s, hs, rfl⟩ := cover g.T_pos ht'
  obtain ⟨⟨b, l⟩, m⟩ := hn j hj
  refine (compose (b := Real.exp (-α * s)) ?_ b
    ((lip_slice l hs).mono inter_subset_left) (m _ hs) ?_).mono (le_max_right ..) Subset.rfl
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← eqn, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hs.1 (neg_nonpos.mpr hα.le)
  · exact fun x hx => project g a _ _
      (ht.trans (half_lt_self a.field.zero_mem)) hx.1 α

end

end

/-! ## Barrier construction and causal speed -/

open _root_.Set _root_.Filter World Graph
open scoped _root_.ContDiff Topology NNReal Matrix.Norms.Elementwise

abbrev MetricField := V 4 → Mat 4 4

variable {q : Pair} {g : MetricField} {r : ℝ}

lemma rpos (hr : r ∈ Icc rim stop) : 0 < r := rim_pos.trans_le hr.1

private lemma ne_zero {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

/-! ### Angular part of slope

Full slope does not need to be uniformly controlled; we
can drop its time component and the part normal to the sphere.
-/

def tilt (x : V 3) (j : Slope) : Slope :=
  j.comp ((0 : Pair →L[ℝ] ℝ).prod ((fderiv ℝ angle x).comp (ContinuousLinearMap.snd ..)))

lemma tilt_smul (x) (a : ℝ) (j) : tilt x (a • j) = a • tilt x j := rfl
lemma tilt_add (x j d) : tilt x (j + d) = tilt x j + tilt x d := rfl
lemma tilt_sub (x j d) : tilt x (j - d) = tilt x j - tilt x d := rfl

lemma tilt_bound (hx : rad q.2 = 1) {f : Pair → ℝ} (hf : DifferentiableAt ℝ f q)
    {L} (hl : LipschitzOnWith L (fun x => f (q.1, x)) unit) :
    ‖tilt q.2 (fderiv ℝ f q)‖ ≤ L * 3 := by
  have hd : HasFDerivAt (fun y : Pair => f (q.1, angle y.2)) (tilt q.2 (fderiv ℝ f q)) q := by
    have he := ((contDiffAt_angle (ne_zero hx)).differentiableAt one_ne_zero).hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℝ ℝ (V 3)).hasFDerivAt
    have h : HasFDerivAt f (fderiv ℝ f q) (q.1, angle q.2) := by
      rw [angle_eq hx]; exact hf.hasFDerivAt
    exact h.comp q ((hasFDerivAt_const _ _).prodMk he)
  refine hd.le_of_lip' (by positivity) (.of_forall fun y => ?_)
  rw [angle_eq hx, mul_assoc]
  refine (hl.norm_sub_le (rad_angle _) hx).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  have h : ‖y.2 - q.2‖ ≤ ‖y - q‖ := le_max_right ..
  have h' : ‖y.2 - angle y.2‖ ≤ 2 * ‖y - q‖ := by
    calc
      _ ≤ rad (y.2 - angle y.2) := norm_le_rad _
      _ = |rad y.2 - rad q.2| := by
        rw [hx, show y.2 - angle y.2 = (rad y.2 - 1) • angle y.2 by simp [sub_smul],
          rad_smul, rad_angle, mul_one]
      _ ≤ rad (y.2 - q.2) := abs_rad_sub_rad_le ..
      _ ≤ Real.sqrt (3 : ℕ) * ‖y.2 - q.2‖ := rad_le _
      _ ≤ _ := mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) h (norm_nonneg _) (by norm_num)
  rw [norm_sub_rev] at h'
  exact (norm_sub_le_norm_sub_add_norm_sub _ y.2 _).trans (by linarith only [h, h'])

private lemma speed_tilt [SpeedAPI] (hx : rad q.2 = 1)
    (hr : 0 < r) (hs : Sliced (g (place q r))) (j : Slope) :
    speed g (q, r, j) = speed g (q, r, tilt q.2 j) + j (1, 0) := by
  rw [← speed_add hr hs (tilt q.2 j) (j - tilt q.2 j), add_sub_cancel]
  intro v hv
  change j (1, v) - j (0, fderiv ℝ angle q.2 v) = _
  rw [fderiv_angle (ne_zero hx), hx, hv, ← map_sub]
  simp

/-! ### Local estimates

`Estimates` feeds into the barrier construction. They are uniform
estimates on the (inward) support speed:

* Lip under change of radius;
* quadratic error in slope;
* strict sign at the gate.

For the first two, we only need slopes up to the scale L · 3
plus a unit (angular parts).
-/

structure Estimates (g : MetricField) (G : RadGraph) (L : ℝ≥0)
    (K μ : ℝ) (q : Pair) : Prop where
  radial {r s j} : r ∈ Icc rim stop → s ∈ Icc rim stop →
    ‖tilt q.2 j‖ ≤ L * 3 + 1 →
    speed g (q, r, j) ≤ speed g (q, s, j) + K * |r - s|
  quadratic {r j d} : r ∈ Icc rim stop →
    ‖tilt q.2 j‖ ≤ L * 3 → ‖tilt q.2 d‖ ≤ 1 →
    speed g (q, r, j+d) + speed g (q, r, j-d) ≤
      2 * speed g (q, r, j) + 2 * K * ‖tilt q.2 d‖ ^ 2
  strict : speed g (G.jet q) ≤ -μ

private lemma quadratic [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r)))
    (j d : Slope) {K : ℝ}
    (hl : dist (angular g (q, r, j+d)) (angular g (q, r, j-d)) ≤ K * (2 * ‖d‖)) :
    speed g (q, r, j+d) + speed g (q, r, j-d) ≤
      2 * speed g (q, r, j) + 2 * K * ‖d‖ ^ 2 := by
  have h := speed_add_le hr hs (j+d) (-d)
  have h' := speed_add_le hr hs (j-d) d
  rw [neg_apply, add_neg_cancel_right] at h
  rw [sub_add_cancel] at h'
  have h'' : d (1, angular g (q, r, j+d)) - d (1, angular g (q, r, j-d)) ≤
      ‖d‖ * (K * (2 * ‖d‖)) := by
    rw [← map_sub]
    refine (le_trans (le_abs_self _) (d.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [← dist_eq_norm, Prod.dist_eq] using hl
  linarith only [h, h', h'']

private def zone (B : Set Pair) (L : ℝ≥0) : Set Jet :=
  B ×ˢ Icc rim stop ×ˢ Metric.closedBall 0 (L * 3 + 1)

private lemma estimates [SpeedAPI] {G : RadGraph} {L : ℝ≥0} {μ : ℝ} {B : Set Pair}
    {K : ℝ≥0} (hs : ∀ p, Sliced (g p)) (hq : q ∈ B) (hx : rad q.2 = 1)
    (hspeed : LipschitzOnWith K (speed g) (zone B L))
    (hang : LipschitzOnWith K (angular g) (zone B L))
    (hstrict : speed g (G.jet q) ≤ -μ) : Estimates g G L K μ q := by
  refine ⟨?_, ?_, hstrict⟩
  · intro r s j hr hS hj
    rw [speed_tilt hx (rpos hr) (hs _), speed_tilt hx (rpos hS) (hs _),
      add_right_comm _ (j (1, 0)), add_le_add_iff_right]
    have h := hspeed.dist_le_mul (q, r, tilt q.2 j) ⟨hq, hr, mem_closedBall_zero_iff.mpr hj⟩
      (q, s, tilt q.2 j) ⟨hq, hS, mem_closedBall_zero_iff.mpr hj⟩
    rw [← Real.dist_eq, ← sub_le_iff_le_add']
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    simpa [Prod.dist_eq] using h
  · intro r j d hr hj hd
    rw [speed_tilt hx (rpos hr) (hs _) (j+d), speed_tilt hx (rpos hr) (hs _) (j-d),
      speed_tilt hx (rpos hr) (hs _) j, tilt_add, tilt_sub, add_apply, sub_apply]
    set i := tilt q.2 j
    set e := tilt q.2 d
    have h₁ : (q, r, i+e) ∈ zone B L :=
      ⟨hq, hr, mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans (add_le_add hj hd))⟩
    have h₂ : (q, r, i-e) ∈ zone B L :=
      ⟨hq, hr, mem_closedBall_zero_iff.mpr ((norm_sub_le ..).trans (add_le_add hj hd))⟩
    have h := hang.dist_le_mul _ h₁ _ h₂
    have he : dist (i+e) (i-e) = 2 * ‖e‖ := by
      rw [dist_eq_norm, show i+e-(i-e) = (2:ℝ) • e by rw [two_smul]; abel, norm_smul]
      norm_num
    have b := quadratic (q := q) (rpos hr) (hs _) i e (K := K)
      (by simpa [Prod.dist_eq, he] using h)
    linarith only [b]

def Regular (g : MetricField) (G : RadGraph) (L : ℝ≥0) : Prop :=
  ∃ K > 0, ∃ μ > 0, ∀ q, rad q.2 = 1 → Estimates g G L K μ q

/-! ### Deep station limits give uniform estimates -/

section

variable [SpeedAPI]
  {ι : Type*} {l : Filter ι} {u : ι → MetricField}
  (h : ∀ p, TendsCAt 1 l u g p) (hs : ∀ p, Sliced (g p))

include h hs

private lemma tends_speed {q : Pair} (hx : rad q.2 = 1) (hr : 0 < r) (j : Slope) :
    TendsCAt 1 l (fun i => speed (u i)) (speed g) (q, r, j) ∧
    TendsCAt 1 l (fun i => angular (u i)) (angular g) (q, r, j) := by
  have hn := ne_zero hx
  have hp : ContDiffAt ℝ 1 (fun a : Jet => place a.1 a.2.1) (q, r, j) :=
    (place_cd hn r).comp (q, r, j) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have input := (hp.tendsCAt.andThen (h _)).prodMk
    (tendsCAt_fst.snd.prodMk tendsCAt_snd)
  have hv := input.post (velocityAt_cd (by decide) (hs _) hn hr j)
  exact ⟨input.post (speedAt_cd (by decide) (hs _) hn hr j),
    (tendsCAt_fst.snd.prodMk (tendsCAt_snd.fst.prodMk hv)).post (turn_cd hn hr _)⟩

private lemma uniform (L : ℝ≥0) {B : Set Pair} (hc : IsCompact B)
    (hx : ∀ q ∈ B, rad q.2 = 1)
    {G : RadGraph} (hG : G.Reg 2 univ)
    (neg : ∀ q ∈ B, speed g (G.jet q) < 0) :
    ∃ K > 0, ∃ μ > 0, ∀ᶠ i in l,
      (∀ p, Sliced (u i p)) → ∀ q ∈ B, Estimates (u i) G L K μ q := by
  have hZ : IsCompact (zone B L) :=
    hc.prod (isCompact_Icc.prod (isCompact_closedBall ..))
  have hsp : TendsCOn 1 l (fun i => speed (u i)) (speed g) (zone B L) :=
    fun _ ha => (tends_speed h hs (hx _ ha.1) (rpos ha.2.1) _).1
  have han : TendsCOn 1 l (fun i => angular (u i)) (angular g) (zone B L) :=
    fun _ ha => (tends_speed h hs (hx _ ha.1) (rpos ha.2.1) _).2
  obtain ⟨S, hS⟩ := tends_lip hZ hsp
  obtain ⟨A, hA⟩ := tends_lip hZ han
  obtain ⟨μ, hμ, hd⟩ := clearance hc (l := l) (f := fun i q => -speed (u i) (G.jet q)) (by
    intro q hq
    have cj : ContDiffAt ℝ 1 G.jet q :=
      jet_cd (hG.cd trivial (hx q hq)) (by decide)
    have lim := cj.tendsCAt.andThen
      (tends_speed h hs (hx q hq) (hG.pos trivial (hx q hq)) (fderiv ℝ G.r q)).1
    have hp := neg_pos.mpr (neg q hq)
    exact ⟨_, half_pos hp, lim.tendsto.neg.eventually (lt_mem_nhds (half_lt_self hp))⟩)
  let K := max (max S A) 1
  refine ⟨K, NNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right ..)), μ, hμ, ?_⟩
  filter_upwards [hS, hA, hd] with i hi ha hi' hs' q hq
  exact estimates hs' hq (hx q hq)
    (hi.weaken ((le_max_left ..).trans (le_max_left ..)))
    (ha.weaken ((le_max_right ..).trans (le_max_left ..)))
    (by simpa using neg_le_neg (hi' q hq).le)

end

private lemma Estimates.shift {G L K μ} {g' : MetricField} {b : ℝ}
    (h : Estimates g G L K μ q) (per : Function.Periodic G.r (b, 0))
    (eqn : ∀ r j, speed g' (q + (b, 0), r, j) = speed g (q, r, j)) :
    Estimates g' G L K μ (q + (b, 0)) := by
  constructor
  · simp only [eqn, Prod.snd_add, add_zero]
    exact fun hr hs => h.radial hr hs
  · simp only [eqn, Prod.snd_add, add_zero]
    exact fun hr => h.quadratic hr
  · rw [jet_shift per]
    simpa only [RadGraph.jet, Prod.mk_add_mk, add_zero, eqn] using h.strict

theorem regular [SpeedAPI] {u v : ℕ → MetricField} {P : ℝ} (hP : 0 < P)
    (h : ∀ p, TendsCAt 1 deep (fun i x => u i.1 (tx (i.2 * P) 0 + x)) g p)
    (hs : ∀ p, Sliced (g p))
    (hu : ∀ᶠ n in atTop, ∀ p, Sliced (u n p))
    (hv : ∀ᶠ n in atTop, ∀ p, ∃ c > (0:ℝ), v n p = c • u n p)
    {G : RadGraph} (reg : G.Reg 2 univ) (per : Function.Periodic G.r (P, 0))
    (neg : ∀ q, rad q.2 = 1 → speed g (G.jet q) < 0) (L : ℝ≥0) :
    ∀ᶠ n in atTop, Regular (v n) G L := by
  obtain ⟨K, hK, μ, hμ, hh⟩ := uniform h hs L (B := Icc 0 P ×ˢ unit)
    (isCompact_Icc.prod (isCompact_rad_eq 1)) (fun _ hq => hq.2)
    reg (fun _ hq => neg _ hq.2)
  filter_upwards [(eventually_deeper.mp hh).1, hu, hv] with n hn su sv
  refine ⟨K, hK, μ, hμ, ?_⟩
  rintro ⟨t, x⟩ hx
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hP t 0
  rw [zero_add] at hk
  let b := ((-k : ℤ) : ℝ) * P
  have e : (t, x) = (t + k • P, x) + (b, 0) := by simp [b, zsmul_eq_mul]
  rw [e]
  refine (hn (-k) (fun _ => su _) (t + k • P, x) ⟨Ico_subset_Icc_self hk, hx⟩).shift ?_ ?_
  · simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul] using per.zsmul (-k)
  · intro r j
    rw [speed_conformal sv, speed, place_shift, add_comm _ (tx b _), Prod.snd_add, add_zero]
    rfl

/-! ### A falling width at the horizon

Normalize the profile to be very small with Lipschitz constant
at most 1/6. Take the square. Then angular derivatives squared are
bounded by the width itself.
-/

private structure WidthProfile (o : ℝ) (h : Horizon) (G : RadGraph) (A ε σ : ℝ)
    (w : Pair → ℝ) : Prop where
  pos : 0 < σ
  nonneg (q : Pair) : 0 ≤ w q
  small {q : Pair} : q ∈ Domain o → w q ≤ ε
  narrow {q : Pair} : q ∈ Domain o → w q ≤ σ/2
  cd {q : Pair} : q ∈ Domain o → ContDiffAt ℝ 2 w q
  lip {t} : t < o → LipschitzOnWith 1 (fun x => w (t, x)) unit
  sq {q : Pair} : q ∈ Domain o → ‖tilt q.2 (fderiv ℝ w q)‖ ^ 2 ≤ w q
  falling {q : Pair} : q ∈ Domain o → G.r q - h.r q < σ →
    ∀ v, fderiv ℝ h.label q (1, v) = 0 → fderiv ℝ w q (1, v) ≤ -A * w q
  vanishes {q : Pair} : h.label q = h.star → w q = 0
  power : ∃ n : ℕ, ∃ c > 0, ∀ q : Pair, q.1 ≤ 0 → rad q.2 = 1 →
    c * dist (h.label q) h.star ^ n ≤ max (w q) (G.r q - h.r q)

variable {o lo : ℝ} {L : ℝ≥0} {G : RadGraph} {h : Horizon} {A ε σ : ℝ}

private lemma square (ho : 0 < o) (b : h.Basic 2 (Iio o)) (hε : 0 < ε)
    {f} (p : Profile o h.label h.star (G.r - h.r) (A/2) σ f) :
    ∃ w, WidthProfile o h G A ε σ w := by
  obtain ⟨C, hC⟩ := p.bound
  let u := min (1/6) (min ε (σ/2))
  have hu : 0 < u := lt_min (by norm_num) (lt_min hε (half_pos p.pos))
  have hu' : u ≤ 1/6 := min_le_left ..
  let a := u / (C + 1)
  have ha : 0 < a := by positivity
  have ha' : a * C ≤ u :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : (C:ℝ) + 1 ≠ 0))
  let y q := a * f q
  have yn (q) : 0 ≤ y q := mul_nonneg ha.le (p.nonneg _)
  have ys {q : Pair} (hq : q ∈ Domain o) : y q ≤ u :=
    (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hC _ hq.1).le _ hq.2)) ha.le).trans ha'
  have ys' {q : Pair} (hq : q ∈ Domain o) : y q ^ 2 ≤ u := by
    have hy := ys hq
    rw [sq]
    exact (mul_le_of_le_one_right (yn q) ((hy.trans hu').trans (by norm_num))).trans hy
  have yl {t} (ht : t < o) : LipschitzOnWith (1/6) (fun x => y (t, x)) unit := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx z hz => ?_
    unfold y
    rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg ha.le, ← dist_eq_norm]
    push_cast
    exact (mul_le_mul_of_nonneg_left
      ((hC t ht).lip.dist_le_mul _ hx _ hz) ha.le).trans
        ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right (ha'.trans hu') dist_nonneg))
  have yc {q : Pair} (hq : q ∈ Domain o) : ContDiffAt ℝ 2 y q := contDiffAt_const.mul (p.cd hq)
  have yd {q : Pair} (hq : q ∈ Domain o) := (yc hq).differentiableAt (by decide)
  have der {q : Pair} (hq : q ∈ Domain o) :
      fderiv ℝ (fun q => y q ^ 2) q = (2*y q) • fderiv ℝ y q := by
    simpa using ((yd hq).hasFDerivAt.pow 2).fderiv
  refine ⟨fun q => y q ^ 2, p.pos, fun q => sq_nonneg _,
    fun hq => (ys' hq).trans (min_le_of_right_le (min_le_left ..)),
    fun hq => (ys' hq).trans (min_le_of_right_le (min_le_right ..)),
    fun hq => (yc hq).pow _, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx z hz => ?_
    rw [Real.dist_eq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (yn _) (yn _)), ← Real.dist_eq]
    have h₁ : y (t, x) + y (t, z) ≤ 1 :=
      (add_le_add (@ys (t,x) ⟨ht, hx⟩) (@ys (t,z) ⟨ht, hz⟩)).trans (by linarith only [hu'])
    exact (mul_le_of_le_one_left dist_nonneg h₁).trans
      (((yl ht).weaken (by rw [← NNReal.coe_le_coe]; norm_num : (1/6:ℝ≥0) ≤ 1)).dist_le_mul _ hx _ hz)
  · intro q hq
    rw [der hq, tilt_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (yn _))]
    have hy := tilt_bound hq.2 (yd hq) (yl hq.1)
    push_cast at hy
    refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (yn _)) (norm_nonneg _)) ?_ _
    exact (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (yn _))).trans_eq (by ring)
  · intro q hq hσ v hv
    rw [der hq, smul_apply, smul_eq_mul]
    unfold y
    rw [((p.cd hq).differentiableAt (by decide)).hasFDerivAt.const_mul a |>.fderiv, smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (p.falling hq hσ v hv) ha.le) (mul_nonneg (by norm_num) (yn _))
      ).trans_eq (by ring)
  · intro q hq
    simp [y, p.vanishes hq]
  · obtain ⟨n, hn⟩ := p.power
    refine ⟨n*2, min (a^2) (σ / 2^(n*2)), lt_min (by positivity)
      (div_pos p.pos (by positivity)), fun q ht hx => ?_⟩
    rcases lt_or_ge (G.r q - h.r q) σ with hD | hD
    · refine le_max_of_le_left
        ((mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans ?_)
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hn q ht hD) ha.le) _
    · have rx : rad (h.label q) = 1 := b.rad_label (ht.trans_lt ho) hx
      have le := pow_le_pow_left₀ dist_nonneg (unit_diam rx b.rad_star) (n*2)
      refine le_max_of_le_right ((mul_le_mul (min_le_right ..) le (by positivity)
        (div_nonneg p.pos.le (by positivity))).trans ?_)
      rwa [div_mul_cancel₀ _ (by positivity)]

lemma radius {B : RadGraph} (hb : Barrier o lo L g B) (hq : q ∈ Domain o) :
    B.r q ∈ Icc rim stop :=
  ⟨(hb.front hq.1).rim_lt.le.trans ((hb.front hq.1).lower hq.2),
    (hb.front hq.1).upper hq.2⟩

private lemma diff {B : RadGraph} (hb : Barrier o lo L g B) (hq : q ∈ Domain o) :
    DifferentiableAt ℝ B.r q := (hb.reg.cd hq.1 hq.2).differentiableAt (by decide)

private lemma profiles (ho : 0 < o) (b : h.Basic 2 (Iio o))
    (bh : Barrier o lo L g h.toRadGraph) (bg : Barrier o lo L g G)
    (controls : Controls o h.label h.star (G.r - h.r))
    (A : ℝ) (hε : 0 < ε) :
    ∃ σ w, WidthProfile o h G A ε σ w := by
  have bound : ∃ C, ∀ t < o, Bounds C unit (fun x => (G.r - h.r) (t, x)) := by
    refine ⟨max stop.toNNReal (L + L), fun t ht => ⟨fun x hx => ?_,
      ((bg.front ht).lip.sub (bh.front ht).lip).weaken (le_max_right ..)⟩⟩
    have hq : (t, x) ∈ Domain o := ⟨ht, hx⟩
    have hg := radius bg hq
    have hh := radius bh hq
    rw [Pi.sub_apply, Real.norm_eq_abs, NNReal.coe_max, Real.coe_toNNReal _ stop_pos.le]
    exact le_max_of_le_left (abs_le.mpr (by
      constructor
      · linarith only [hg.1, hh.2, rim_pos]
      · linarith only [hg.2, hh.1, rim_pos]))

  obtain ⟨σ, f, p⟩ := Profile.build ho (fun _ hq => b.cd_label hq.1 hq.2)
    (fun _ hq => (bg.reg.cd hq.1 hq.2).sub (bh.reg.cd hq.1 hq.2)) bound controls (A/2)
  exact ⟨σ, square ho b hε p⟩

/-! ### Speed supports and convexity -/

/-- Speed at the horizon has an affine support via the angular
velocity on the generator, along which label is constant. -/
private lemma support [SpeedAPI] (b : h.Basic 2 (Iio o)) (hn : h.Null g (Iio o))
    (hq : q ∈ Domain o) (hs : Sliced (g (place q (h.r q)))) :
    ∃ v, fderiv ℝ h.label q (1, v) = 0 ∧ ∀ d : Slope,
      - d (1, v) ≤ speed g (q, h.r q, fderiv ℝ h.r q - d) := by
  have hx := b.rad_label hq.1 hq.2
  have e : h.cyl (q.1, h.label q) = place q (h.r q) := by
    rw [place_pt _ hq.2, Horizon.cyl, b.flow_label hq.1 hq.2]
  have nz : (2:ℕ∞ω) ≠ 0 := by decide
  have hr := b.reg.pos hq.1 hq.2
  let V := deriv (fun s => h.cyl (s, h.label q)) q.1
  have hV := hn.causal hq.1 hx
  have time : V 0 = 1 := b.deriv_cyl_time nz hq.1 hx
  have gap := b.deriv_gap_cyl nz isOpen_Iio.uniqueDiffOn hq.1 hx
  have mark := b.deriv_mark_cyl nz isOpen_Iio.uniqueDiffOn hq.1 hx
  rw [e] at hV gap mark
  refine ⟨turn q.2 (h.r q) V, ?_, fun d => ?_⟩
  · change fderiv ℝ (h.label ∘ RadGraph.base) _ V = 0 at mark
    have db := (RadGraph.cd_base (place_ne q hr)).differentiableAt one_ne_zero
    rw [fderiv_comp _ _ db, ContinuousLinearMap.comp_apply, fderiv_base_place _ hr, time,
      base_place hq.2 hr] at mark
    · exact mark
    · rw [base_place hq.2 hr]; exact (b.cd_label hq.1 hq.2).differentiableAt nz
  · have test := (optimal hr hs (fderiv ℝ h.r q - d)).le (v := V) hV
    change fderiv ℝ h.gap _ V = 0 at gap
    rw [← normal_gap hq.2 hr ((b.reg.cd hq.1 hq.2).differentiableAt nz)] at gap
    rw [normal_dot _ hr, time] at gap test
    rw [sub_apply, mul_one] at test
    linarith only [gap, test]

private lemma convex [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r)))
    (i j : Slope) {a : ℝ} (hl : 0 ≤ a) (hu : a ≤ 1) :
    speed g (q, r, i + a • (j - i)) ≤ (1-a)*speed g (q, r, i) + a*speed g (q, r, j) := by
  set d := i + a • (j - i)
  have h := speed_add_le hr hs d (i-d)
  have k := speed_add_le hr hs d (j-d)
  rw [add_sub_cancel, sub_apply] at h k
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left k hl))
  conv_rhs =>
    -- expand d evaluated on a vector
    rw [show ∀ x, d x = i x + a * (j x - i x) from fun _ => rfl]
  exact le_of_eq (by ring)

/-! ### Merging the widened graph with the gate -/

/-- Pure speed bookkeeping at a time-angle pair. The horizon and gate
have radii x and y. We add width w to x, then merge with y to obtain B.
Check speed at r = B or within the new strip.

Near enough to x+w, the x+w slope gives good speed (from the
profile decay). Near y we have speed margin with the gate slope.
Then with the interpolated slope we still have speed control. -/
private lemma interpolate {δ x y w B K μ X Y a : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (tiny : (K+2)*δ ≤ μ/2)
    (hb : B = merge δ (x+w) y) (ha : a = weight δ (y-(x+w)))
    (hxr : x ≤ r) (hrs : r ≤ B) (choice : r = B ∨ y ≤ r)
    (hX : y-(x+w) < δ → X ≤ -(K+2)*w + K*|r-x|)
    (hY : Y ≤ -μ + K*|r-y|) :
    (1-a)*X + a*Y ≤ -(2*(B-r)) := by
  have m := merge_properties hδ (x+w) y
  have lo : 0 ≤ a := ha.symm ▸ weight_nonneg ..
  have hi : a ≤ 1 := ha.symm ▸ weight_le ..
  have e : 0 ≤ μ/2 := le_trans (by positivity) tiny
  have b : 0 ≤ 1-a := sub_nonneg.mpr hi
  have h₁ : (1-a)*(X + 2*(B-r)) ≤ μ/2*a := by
    rcases hi.eq_or_lt with eq | lt
    · rw [eq, sub_self, zero_mul, mul_one]; exact e
    obtain ⟨hy, hm⟩ := m.first (ha ▸ lt)
    rw [← ha, ← hb] at hm
    suffices hh : X + 2*(B-r) ≤ μ/2*a from
      (mul_le_mul_of_nonneg_left hh b).trans
        (mul_le_of_le_one_left (mul_nonneg e lo) (sub_le_self _ lo))
    have h := hX hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxr)] at h
    linarith only [h, hxr, mul_le_mul_of_nonneg_left hrs hK.le,
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K + 2),
      mul_le_mul_of_nonneg_right tiny lo]
  have h₂ : a*(Y + 2*(B-r)) ≤ a*(-(μ/2)) := by
    rcases lo.eq_or_lt with eq | lt
    · rw [← eq, zero_mul, zero_mul]
    have hm := m.second (ha ▸ lt)
    rw [← hb] at hm
    -- r inside the strip or at B; the |r-y| error plus B-r costs at most δ.
    have hh : |r-y| + (B-r) ≤ δ := by
      rcases choice with h | h
      · rwa [h, sub_self, add_zero]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [(abs_le.mp hm).2]
    refine mul_le_mul_of_nonneg_left ?_ lo
    have hd : |r-y| ≤ δ := by linarith only [hrs, hh]
    linarith only [hY, hh, abs_nonneg (r-y), tiny, mul_le_mul_of_nonneg_left hd hK.le]
  linarith only [h₁, h₂]

variable {K μ : ℝ} {w : Pair → ℝ}

private lemma widened [SpeedAPI] (b : h.Basic 2 (Iio o)) (hn : h.Null g (Iio o))
    (bh : Barrier o lo L g h.toRadGraph) (hs : ∀ p : V 4, p 0 < o → Sliced (g p))
    (hK : 0 < K) (p : WidthProfile o h G (3*K+2) ε σ w) (hε : ε ≤ 1)
    (hq : q ∈ Domain o) (es : Estimates g G L K μ q)
    (hr : r ∈ Icc rim stop) (hnear : G.r q - h.r q < σ) :
    speed g (q, r, fderiv ℝ h.r q + fderiv ℝ w q) ≤ -(K+2)*w q + K*|r-h.r q| := by
  have hh := radius bh hq
  have hj := tilt_bound hq.2 (diff bh hq) (bh.front hq.1).lip
  have sq := p.sq hq
  have hd : ‖tilt q.2 (fderiv ℝ w q)‖ ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact sq.trans ((p.small hq).trans hε)) zero_le_one
  refine (es.radial hr hh ?_).trans ?_
  · rw [tilt_add]
    exact (norm_add_le ..).trans (add_le_add hj hd)
  rw [add_le_add_iff_right]
  have base : speed g (q, h.r q, fderiv ℝ h.r q) ≤ 0 :=
    (outflow_iff (b.reg.of_le (by decide)) (fun _ ht _ => hs _ ht)).mp bh.out q hq.1 hq.2
  obtain ⟨v, hv, hv'⟩ := support b hn hq (hs _ hq.1)
  linarith only [base, es.quadratic hh hj hd, p.falling hq hnear v hv, hv' (fderiv ℝ w q),
    mul_le_mul_of_nonneg_left sq hK.le]

private lemma fused [SpeedAPI] (b : h.Basic 2 (Iio o)) (hn : h.Null g (Iio o))
    (bh : Barrier o lo L g h.toRadGraph) (bg : Barrier o lo L g G)
    (hs : ∀ p : V 4, p 0 < o → Sliced (g p))
    (hK : 0 < K) (p : WidthProfile o h G (3*K+2) ε σ w) (hε : ε ≤ 1)
    {δ} (hδ : 0 < δ) (tiny : (K+2)*δ ≤ μ/2) (narrow : δ ≤ σ/2)
    (hq : q ∈ Domain o) (es : Estimates g G L K μ q)
    {f} (hf : f = fun q => merge δ (h.r q + w q) (G.r q))
    (hr : r ∈ Icc rim stop)
    (hx : h.r q ≤ r) (hb : r ≤ f q) (choice : r = f q ∨ G.r q ≤ r) :
    speed g (q, r, fderiv ℝ f q) ≤ -(2*(f q-r)) := by
  subst f
  have dw := (p.cd hq).differentiableAt (by decide)
  rw [merge_fderiv δ (show DifferentiableAt ℝ (fun q => h.r q + w q) q
    from (diff bh hq).add dw) (diff bg hq), fderiv_fun_add (diff bh hq) dw]
  refine (convex (rpos hr) (hs _ hq.1) _ _ (weight_nonneg ..) (weight_le ..)).trans
    (interpolate hK hδ tiny rfl rfl hx hb choice ?_ ?_)
  · intro hnear
    exact widened b hn bh hs hK p hε hq es hr
      (by linarith only [hnear, narrow, p.narrow hq])
  · have hG := tilt_bound hq.2 (diff bg hq) (bg.front hq.1).lip
    exact (es.radial hr (radius bg hq)
      (hG.trans (le_add_of_nonneg_right zero_le_one))).trans (add_le_add es.strict le_rfl)

/-- Desired quantitative barrier. `inward` is used strictly inside
the new strip (if there is one). -/
structure Strip (o lo : ℝ) (L : ℝ≥0) (g : MetricField) (h : Horizon)
    (G : RadGraph) (ε : ℝ) (B : RadGraph) : Prop where
  barrier : Barrier o lo (L+1) g B
  lower {q : Pair} : q ∈ Domain o → h.r q ≤ B.r q
  upper {q : Pair} : q ∈ Domain o → B.r q ≤ max (h.r q + ε) (G.r q)
  inward {q : Pair} {r : ℝ} : q ∈ Domain o → max (h.r q) (G.r q) ≤ r → r < B.r q →
    h.label q ≠ h.star ∧ speed g (q, r, fderiv ℝ B.r q) ≤ -(2 * (B.r q - r))
  power : ∃ n : ℕ, ∃ c > 0, ∀ q : Pair, q.1 ≤ 0 → rad q.2 = 1 →
    h.r q + c * dist (h.label q) h.star ^ n ≤ max (B.r q) (G.r q)

theorem strip [SpeedAPI] (ho : 0 < o) (b : h.Basic 2 (Iio o)) (hn : h.Null g (Iio o))
    (bh : Barrier o lo L g h.toRadGraph) (bg : Barrier o lo L g G)
    (hs : ∀ p : V 4, p 0 < o → Sliced (g p))
    (reg : Regular g G L) (ctrl : Controls o h.label h.star (G.r - h.r))
    (hε : ε ∈ Ioc 0 1) (room : ∀ q ∈ Domain o, h.r q + ε ≤ stop) :
    ∃ B, Strip o lo L g h G ε B := by
  obtain ⟨K, hK, μ, hμ, he⟩ := reg
  obtain ⟨σ, w, p⟩ := profiles ho b bh bg ctrl (3*K+2) hε.1
  let δ := min (σ/2) (μ/2/(K+2))
  have hδ := lt_min (half_pos p.pos) (by positivity : 0 < μ/2/(K+2))
  have tiny : (K+2)*δ ≤ μ/2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let B : RadGraph := ⟨fun q => merge δ (h.r q + w q) (G.r q)⟩
  have m (q) := merge_properties hδ (h.r q + w q) (G.r q)
  have lower (q) : h.r q ≤ B.r q :=
    (le_add_of_nonneg_right (p.nonneg q)).trans (m q).lower
  have upper {q : Pair} (hq : q ∈ Domain o) : B.r q ≤ max (h.r q + ε) (G.r q) :=
    (m q).upper.trans (max_le_max (add_le_add le_rfl (p.small hq)) le_rfl)
  have top {q : Pair} (hq : q ∈ Domain o) : B.r q ≤ stop :=
    (upper hq).trans (max_le (room q hq) (radius bg hq).2)
  have cd : B.Reg 2 (Iio o) :=
    ⟨fun ht hx => (bh.reg.pos ht hx).trans_le (lower _), fun ht hx => merge_cd δ
      ((bh.reg.cd ht hx).add (p.cd ⟨ht, hx⟩)) (bg.reg.cd ht hx)⟩
  have bound {q : Pair} (hq : q ∈ Domain o) {r} (hl : h.r q ≤ r) (hu : r ≤ B.r q)
      (hy : r = B.r q ∨ G.r q ≤ r) :
      speed g (q, r, fderiv ℝ B.r q) ≤ -(2*(B.r q-r)) :=
    fused b hn bh bg hs hK p hε.2 hδ tiny (min_le_left ..) hq (he _ hq.2)
      rfl ⟨(radius bh hq).1.trans hl, hu.trans (top hq)⟩ hl hu hy
  refine ⟨B, ⟨?_, cd, ?_⟩, fun _ => lower _, upper, ?_, ?_⟩
  · intro t ht
    refine ⟨(bh.front ht).rim_lt, fun hx => ((bh.front ht).lower hx).trans (lower _),
      fun hx => top ⟨ht, hx⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro x hx y hy
    exact merge_dist _
      (((bh.front ht).lip.add (p.lip ht)).dist_le_mul _ hx _ hy)
      (((bg.front ht).lip.weaken (le_add_of_nonneg_right zero_le_one)).dist_le_mul _ hx _ hy)
  · refine (outflow_iff (cd.of_le (by decide)) (fun _ ht _ => hs _ ht)).mpr fun q ht hx => ?_
    simpa [RadGraph.jet] using bound ⟨ht, hx⟩ (lower q) le_rfl (.inl rfl)
  · intro q r hq hr hb
    obtain ⟨hl, hy⟩ := max_le_iff.mp hr
    refine ⟨fun eq => hb.not_ge ?_, bound hq hl hb.le (.inr hy)⟩
    exact (m q).upper.trans (by rwa [p.vanishes eq, add_zero])
  · obtain ⟨n, c, hc, power⟩ := p.power
    refine ⟨n, c, hc, fun q ht hx => (add_le_add le_rfl (power q ht hx)).trans ?_⟩
    rw [← max_add_add_left, add_sub_cancel]
    exact max_le_max (m _).lower le_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width
