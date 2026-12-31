module

public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local interpolation of derivatives and jets

For jet bounds at radius r and order k, one only needs the sup norm and
the oscillation of the top derivative on the same ball. Importantly, the
constant is *exponential* in k. Optimizing in r we get `Calculus.JetBounds.JetBoundOn.interp`,
as well as the fractional-order `Calculus.JetBounds.HolderJetOn.interp` elsewhere.

Proof idea: pick a step d small enough for k steps within the ball. We have
bounds on f and on ΔD^k f (differences up to one step). Then Δf inherits the
same kind of control for k-1 and on a ball smaller by one step; indeed
D^k Δf is already bounded. So by induction we can estimate ΔD^i f for
all i ≤ k. But oscillations of two consecutive derivatives control the latter,
as we see in the first lemma here.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

public noncomputable section

open Metric Set Filter
open scoped Topology ContDiff

namespace JetBounds

open scoped FastNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k i : ℕ} {r σ A : ℝ} {f : E → F} {x : E}

/-- Control slope on the scale r given oscillation and slope oscillation. -/
theorem norm_fderiv_le_of_osc (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y)
    (h₀ : ∀ y ∈ closedBall x r, dist (f y) (f x) ≤ A * r)
    (h₁ : ∀ y ∈ closedBall x r, dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ A) :
    ‖fderiv ℝ f x‖ ≤ A + A := by
  have hx := mem_closedBall_self (x := x) hr.le
  have hA := dist_nonneg.trans (h₁ x hx)
  simp only [dist_eq_norm] at h₀ h₁
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (add_nonneg hA hA) fun v hv => ?_
  have hn : ‖r • v‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
  have hy : x + r • v ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
  have h := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le' hf h₁ hx hy
  rw [add_sub_cancel_left, hn] at h
  apply le_of_mul_le_mul_left _ hr
  rw [mul_comm r (A + A), add_mul, ← Real.norm_of_nonneg hr.le, ← norm_smul, ← map_smul,
    Real.norm_of_nonneg hr.le, ← sub_sub_cancel (f (x + r • v) - f x) (fderiv ℝ f x _)]
  exact (norm_sub_le ..).trans (add_le_add (h₀ _ hy) h)

private lemma next_osc {d : ℝ} (hd : 0 < d) {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ (↑(k + 1 : ℕ)) f y)
    (h : ∀ y ∈ s, ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ A / d ^ (k + 1))
    (y) (hy : y ∈ s) (z) (hz : z ∈ s) (hyz : dist y z ≤ d) :
    dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f z) ≤ 2 * A / d ^ k := by
  simp_rw [← norm_fderiv_iteratedFDeriv] at h
  have nn : 0 ≤ A / d ^ (k + 1) := (h y hy).trans' (by positivity)
  rw [dist_eq_norm]
  refine (hs.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hf p hp).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr k.lt_succ_self))
    h hz hy).trans ?_
  rw [← dist_eq_norm]
  have hyz' : dist y z ≤ 2 * d := hyz.trans (le_mul_of_one_le_left hd.le one_le_two)
  apply (mul_le_mul_of_nonneg_left hyz' nn).trans
  rw [mul_left_comm, pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hd.ne', ← mul_div_assoc]

theorem iterated_interp {d : ℝ} (hd : 0 < d)
    (hf : ∀ y ∈ closedBall x (k * d), ContDiffAt ℝ k f y)
    (hlo : ∀ y ∈ closedBall x (k * d), ‖f y‖ ≤ A)
    (hosc : ∀ y ∈ closedBall x (k * d), ∀ z ∈ closedBall x (k * d),
      dist y z ≤ d →
        dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f z) ≤ 2 * A / d ^ k)
    (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ 4 ^ k * A / d ^ i := by
  induction k generalizing i f x A with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa using hlo x (mem_closedBall_self (by positivity))
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hf hlo hosc
    have lo := hlo x (mem_closedBall_self (by positivity))
    have hA := (norm_nonneg _).trans lo
    cases i with
    | zero =>
      simpa using lo.trans (le_mul_of_one_le_left hA
        (one_le_pow₀ (n := k + 1) (by norm_num : (1 : ℝ) ≤ 4)))
    | succ i =>
      have hx := mem_closedBall_self (x := x) hd.le
      let s := closedBall (0 : E) (k * d)
      have hz₀ : 0 ∈ s := mem_closedBall_self (by positivity)
      have sub {y z} (hy : y ∈ closedBall x d) (hz : z ∈ s) : z + y ∈ closedBall x (k * d + d) := by
        rw [← zero_add x]
        exact (dist_add_add_le ..).trans (add_le_add hz hy)
      have smooth {y z} (hy : y ∈ closedBall x d) (hz : z ∈ s) :
          ContDiffAt ℝ (↑(k + 1 : ℕ)) (fun z => f (z + y)) z :=
        (hf _ (sub hy hz)).comp z (contDiffAt_id.add contDiffAt_const)
      -- Recover lower order oscillations through differences.
      have osc j (hj : j ≤ k + 1) (y) (hy : y ∈ closedBall x d) :
          dist (iteratedFDeriv ℝ j f y) (iteratedFDeriv ℝ j f x) ≤
            4 ^ k * (2 * A) / d ^ j := by
        let g z := f (z + y) - f (z + x)
        have hg z (hz : z ∈ s) : ContDiffAt ℝ (↑(k + 1 : ℕ)) g z :=
          (smooth hy hz).sub (smooth hx hz)
        have norm j (hj : j ≤ k + 1) z (hz : z ∈ s) :
            ‖iteratedFDeriv ℝ j g z‖ =
              dist (iteratedFDeriv ℝ j f (z + y)) (iteratedFDeriv ℝ j f (z + x)) := by
          unfold g
          rw [fun_iteratedFDeriv_sub_apply ((smooth hy hz).of_le (Nat.cast_le.mpr hj))
            ((smooth hx hz).of_le (Nat.cast_le.mpr hj)),
            iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right, dist_eq_norm]
        have top z (hz : z ∈ s) : ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤ 2 * A / d ^ (k + 1) := by
          rw [norm _ le_rfl z hz]
          exact hosc _ (sub hy hz) _ (sub hx hz) ((dist_add_left ..).trans_le hy)
        rw [← zero_add y, ← zero_add x, ← norm j hj 0 hz₀]
        rcases hj.eq_or_lt with rfl | lt
        · apply (top 0 hz₀).trans
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        refine ih (fun z hz => (hg z hz).of_le (Nat.cast_le.mpr k.le_succ)) ?_
          (next_osc hd (convex_closedBall ..) hg top) (Nat.le_of_lt_succ lt)
        intro z hz
        rw [two_mul]
        exact (norm_sub_le ..).trans (add_le_add (hlo _ (sub hy hz)) (hlo _ (sub hx hz)))
      -- Consecutive oscillations control the higher derivative.
      have alg : (4 : ℝ) ^ (k + 1) * A = 4 ^ k * (2 * A) + 4 ^ k * (2 * A) := by
        rw [pow_succ, mul_assoc, ← mul_add, ← add_mul]; norm_num
      rw [← norm_fderiv_iteratedFDeriv, alg, add_div]
      apply norm_fderiv_le_of_osc hd
      · intro y hy
        have sy := sub hy hz₀
        rw [zero_add] at sy
        exact (hf y sy).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hi)
      · rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hd.ne']
        exact osc i (Nat.le_of_lt hi)
      · intro y hy
        simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          LinearIsometryEquiv.dist_map] using osc _ hi y hy

/-- Per-order cost of local jet interpolation. -/
@[expose] def interpCost (σ : ℝ) : ℝ := 2 * (3 ^ max 1 σ * 4)

theorem interpCost_one_le : interpCost 1 ≤ 512 := by norm_num [interpCost]

theorem one_le_interpCost (σ : ℝ) : 1 ≤ interpCost σ :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow
      (by norm_num) (by positivity)) (by norm_num))

theorem interpCost_pos (σ : ℝ) : 0 < interpCost σ := zero_lt_one.trans_le (one_le_interpCost σ)

-- Pick a step: the radius affords k steps, the top weight
-- affords k differences, and all intermediate weights are within
-- exponential cost of the corresponding powers.
private lemma interp_weights (k : ℕ) (σ : ℝ) (hr : 0 < r) :
    ∃ d ∈ Ioc (0 : ℝ) r, k * d ≤ r ∧ d ^ k ≤ jetWeight σ r k ∧
      ∀ i ≤ k, jetWeight σ r i ≤ (3 ^ max 1 σ) ^ k * d ^ i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨r, ⟨hr, le_rfl⟩, by simpa using hr.le, by simp, by simp⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ k := by positivity
  have high := Real.self_le_rpow_of_one_le hk' (le_max_left 1 σ)
  refine ⟨r / k ^ max 1 σ, ⟨by positivity, div_le_self hr.le (hk'.trans high)⟩, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right high hr.le
  · rw [jetWeight, max_eq_right hr.le, div_pow, Real.rpow_pow_comm hk₀]
    gcongr
    exact_mod_cast k.factorial_le_pow
  · intro i _
    rw [jetWeight, max_eq_right hr.le, div_pow, Real.rpow_pow_comm hk₀,
      Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 3),
      ← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc,
      ← Real.div_rpow (by positivity) (by positivity), mul_comm _ (r ^ i)]
    gcongr
    apply (Real.pow_div_factorial_le_exp _ hk₀ i).trans
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

variable {ε : ℝ}

/-- For interpolation, only a bound on differences of the top-order
derivative is needed (besides the smoothness and the sup bound). -/
theorem JetBoundAt.of_osc {S : Set E} {s : ℝ} (hs : 0 < s) (cover : closedBall x s ⊆ S)
    (hf : ∀ y ∈ S, ContDiffAt ℝ k f y)
    (hlo : ∀ y ∈ S, ‖f y‖ ≤ ε)
    (hosc : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ s →
      jetWeight σ s k * dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f z) ≤ 2 * ε) :
    JetBoundAt k σ s f x (interpCost σ ^ k * ε) := by
  obtain ⟨d, ⟨hd, hds⟩, hdr, top, weights⟩ := interp_weights k σ hs
  have hx := cover (mem_closedBall_self hs.le)
  have hε := (norm_nonneg _).trans (hlo x hx)
  have sub : closedBall x (k * d) ⊆ S := (closedBall_subset_closedBall hdr).trans cover
  refine (jetAt_of_terms (hf _ hx)
    (fun _ => (3 ^ max 1 σ) ^ k * (4 ^ k * ε)) ?_).weaken ?_
  · intro i hi
    refine (mul_le_mul_of_nonneg_right (weights i hi) (by positivity)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← le_div_iff₀' (by positivity)]
    refine iterated_interp hd (fun _ hy => hf _ (sub hy))
      (fun y hy => hlo y (sub hy)) ?_ hi
    intro y hy z hz hyz
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right top dist_nonneg).trans
      (hosc y (sub hy) z (sub hz) (hyz.trans hds))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, interpCost,
      mul_pow, mul_pow, mul_assoc ((2 : ℝ) ^ k), mul_assoc]
    gcongr
    exact_mod_cast (Nat.lt_two_pow_self : k + 1 ≤ 2 ^ k)

/-- Fixed-scale version of `Calculus.JetBounds.JetBoundOn.interp`. -/
theorem JetBoundOn.interp_scale (hf : JetBoundOn k σ r f (closedBall x r) A) (hr : 0 < r)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hδε : δ ^ k * A ≤ ε) :
    JetBoundAt k σ (δ * r) f x (interpCost σ ^ k * ε) := by
  have sub : closedBall x (δ * r) ⊆ closedBall x r :=
    closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hδ')
  refine JetBoundAt.of_osc (mul_pos hδ hr) sub (fun _ => hf.smooth) hlo fun y hy z hz _ => ?_
  rw [jetWeight_mul hδ.le, mul_assoc, two_mul]
  refine le_trans ?_ (add_le_add hδε hδε)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (dist_le_norm_add_norm ..) (jetWeight_nonneg ..)).trans ?_
  rw [mul_add]
  exact add_le_add ((hf y hy).term le_rfl) ((hf z hz).term le_rfl)

lemma geom_mean_self {B θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hB : 0 ≤ B) :
    B ^ (1 - θ) * B ^ θ = B := by
  rw [← Real.rpow_add_of_nonneg hB (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]

lemma geom_mean_mono {x y u v θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) :
    x ^ (1 - θ) * y ^ θ ≤ u ^ (1 - θ) * v ^ θ :=
  mul_le_mul (Real.rpow_le_rpow hx hu (sub_nonneg.mpr hθ'))
    (Real.rpow_le_rpow hy hv hθ) (by positivity)
    (Real.rpow_nonneg (hx.trans hu) _)

lemma le_geom_mean {A ε B θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hB : 0 ≤ B) (hε : B ≤ ε) (hA : B ≤ A) :
    B ≤ ε ^ (1 - θ) * A ^ θ :=
  (geom_mean_self hθ hθ' hB).symm.trans_le (geom_mean_mono hθ hθ' hB hB hε hA)

-- Optimization common to integer and fractional order p.
lemma JetBoundOn.interp_of_scale (hf : JetBoundOn k σ r f (closedBall x r) A) (hr : 0 < r)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε)
    {θ p : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hik : i ≤ k) (hi : (i : ℝ) ≤ θ * p)
    (scale : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ^ p * A ≤ ε →
      JetBoundAt k σ (δ * r) f x (interpCost σ ^ k * ε)) :
    JetBoundAt i σ r f x (interpCost σ ^ k * (ε ^ (1 - θ) * A ^ θ)) := by
  have hx := mem_closedBall_self (x := x) hr.le
  have h := (hf x hx).order hik
  have hA := h.nonneg
  have hε := (norm_nonneg _).trans (hlo x hx)
  have hcost := interpCost_pos σ
  have trivial_cost : ε ^ (1 - θ) * A ^ θ ≤ interpCost σ ^ k * (ε ^ (1 - θ) * A ^ θ) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_interpCost σ))
  rcases eq_or_ne i 0 with rfl | hi₀
  · refine ⟨h.smooth, ?_⟩
    rw [jetNorm_zero_order]
    exact (le_geom_mean hθ hθ' (norm_nonneg _) (hlo x hx) h.norm_le).trans trivial_cost
  rcases le_or_gt A ε with hle | hgt
  · exact h.weaken ((le_geom_mean hθ hθ' hA hle le_rfl).trans trivial_cost)
  rcases hε.eq_or_lt with heq | he
  · refine (JetBoundAt.zero.congr ?_).weaken (by positivity)
    filter_upwards [closedBall_mem_nhds x hr] with y hy
    exact norm_le_zero_iff.mp ((hlo y hy).trans heq.ge)
  have hp : 0 < p := pos_of_mul_pos_right ((by positivity : (0 : ℝ) < i).trans_le hi) hθ
  let b := (A / ε) ^ p⁻¹
  have ha : 0 < A := he.trans hgt
  have hb : 1 ≤ b := Real.one_le_rpow ((one_le_div he).mpr hgt.le) (by positivity)
  have hbk : b ^ p = A / ε := Real.rpow_inv_rpow (by positivity) hp.ne'
  have hδε : b⁻¹ ^ p * A ≤ ε := by
    rw [Real.inv_rpow (by positivity), hbk, inv_div, div_mul_cancel₀ ε ha.ne']
  have hs := ((scale (by positivity) (inv_le_one_of_one_le₀ hb)
    hδε).order hik).scale hb
  rw [mul_inv_cancel_left₀ (by positivity : b ≠ 0)] at hs
  refine hs.weaken ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    b ^ i * ε ≤ b ^ (p * θ) * ε := by
      rw [← Real.rpow_natCast, mul_comm p]
      gcongr
    _ = ε ^ (1 - θ) * A ^ θ := by
      rw [Real.rpow_mul (by positivity), hbk, Real.div_rpow hA hε,
        Real.rpow_sub he, Real.rpow_one, div_mul_eq_mul_div, div_mul_eq_mul_div,
        mul_comm ε]

/-- Local jet interpolation. Combine a bound `A` through order k with a (typically smaller)
sup-norm bound `ε`, on the closed ball with radius equal to the jet scale. -/
theorem JetBoundOn.interp (hf : JetBoundOn k σ r f (closedBall x r) A) (hr : 0 < r)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hi : (i : ℝ) ≤ θ * k) :
    JetBoundAt i σ r f x (interpCost σ ^ k * (ε ^ (1 - θ) * A ^ θ)) := by
  have hik : i ≤ k := Nat.cast_le.mp
    (hi.trans (mul_le_of_le_one_left (by positivity) hθ'))
  refine hf.interp_of_scale hr hlo hθ hθ' hik hi fun hδ hδ' hδε =>
    hf.interp_scale hr hlo hδ hδ' (by rwa [← Real.rpow_natCast])

theorem JetBoundOn.interp_half (hf : JetBoundOn (2 * k) σ r f (closedBall x r) A) (hr : 0 < r)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε) :
    JetBoundAt k σ r f x (interpCost σ ^ (2 * k) * √(ε * A)) := by
  have hε := (norm_nonneg _).trans (hlo x (mem_closedBall_self hr.le))
  have h := hf.interp (i := k) hr hlo (θ := 1 / 2) (by norm_num) (by norm_num)
    (by push_cast; exact le_of_eq (by ring))
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rwa [Real.sqrt_mul hε, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Transfer geometric-in-order jet bounds to a smaller radius. -/
theorem JetBoundAt.of_geometric {B : ℝ} (hB : 0 < B)
    (hf : ∀ i ≤ k, JetBoundAt i σ r f x (B ^ i * A)) :
    JetBoundAt k σ (r / (2 * B)) f x (2 * A) := by
  refine jetAt_of_terms_half (hf _ le_rfl).smooth ?_
  intro i hi
  rw [div_eq_inv_mul, jetWeight_mul (by positivity), mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((hf i hi).term le_rfl) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one, one_div]

/-- At order k using bounds through order 2k, with finite radius loss and constants
independent of k. -/
theorem JetBoundOn.interp_sqrt (hf : JetBoundOn (2 * k) σ r f (closedBall x r) A) (hr : 0 < r)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε) :
    JetBoundAt k σ (r / (2 * interpCost σ ^ 2)) f x (2 * √(ε * A)) := by
  refine JetBoundAt.of_geometric (pow_pos (interpCost_pos σ) _) fun i hi => ?_
  rw [← pow_mul]
  exact (hf.order (by omega)).interp_half hr hlo

/-!
## Interpolation with logarithmic loss on the radius

Local Gevrey jet estimates for a function may be qualitatively good but
cost too much in amplitude compared with a better sup estimate. One can
use that better budget on a smaller jet radius, losing only polynomial in
the log of the ratio. Iterate the order-independent square-root
estimate, which halves this log (up to constants), halves the order
and costs a bounded factor on the radius.
-/

variable {B : ℝ}

private lemma dyadic_log (hb : 0 ≤ B) (hr : 0 < r)
    (hB : ∀ y ∈ closedBall x (2 * r), ‖f y‖ ≤ B)
    {n : ℕ} (hf : JetBoundOn (2 ^ n * k) 2 r f (closedBall x (2 * r))
      (4 * B * Real.exp (2 ^ n))) :
    JetBoundAt k 2 (r / ((2 : ℝ) ^ n) ^ 25) f x (12 * B) := by
  induction n generalizing r with
  | zero =>
    simp only [pow_zero, one_mul, one_pow, div_one] at *
    have h := hf x (mem_closedBall_self (by positivity))
    apply h.weaken
    exact (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)).trans_eq (by ring)
  | succ n ih =>
    have sr : 2 * (r / 2 ^ 25) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀' (by positivity)]; gcongr; norm_num
    rw [pow_succ' _ n, mul_pow, ← div_div]
    refine ih (by positivity) (fun y hy => hB y (closedBall_subset_closedBall
      (sr.trans (le_mul_of_one_le_left hr.le one_le_two)) hy)) ?_
    intro y hy
    have sub : closedBall y r ⊆ closedBall x (2 * r) :=
      closedBall_subset_closedBall' (by
        rw [two_mul]; exact add_le_add le_rfl ((mem_closedBall.mp hy).trans sr))
    rw [pow_succ', mul_assoc] at hf
    have h := (hf.subset sub).interp_sqrt hr (fun z hz => hB z (sub hz))
    refine (h.shrink ?_).weaken ?_
    · have := interpCost_pos 2
      gcongr
      norm_num [interpCost, Real.rpow_two]
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), pow_succ' _ n, two_mul, Real.exp_add]
      exact le_of_eq (by ring)

theorem JetBoundOn.interp_log {v : ℝ} {j : ℕ}
    (hf : JetBoundOn j 2 r f (closedBall x (2 * r)) A) (hr : 0 < r) (hv : 1 ≤ v)
    (hj : 2 * v * k ≤ j) (hA : A ≤ B * Real.exp v)
    (hB : ∀ y ∈ closedBall x (2 * r), ‖f y‖ ≤ B) :
    JetBoundAt k 2 (r / (2 * v) ^ 25) f x (12 * B) := by
  have hb := (norm_nonneg _).trans (hB x (mem_closedBall_self (by positivity)))
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near hv one_lt_two
  have hv' : (2 : ℝ) ^ (n + 1) ≤ 2 * v := by rw [pow_succ']; gcongr
  have ho : 2 ^ (n + 1) * k ≤ j := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg k)).trans hj
  refine (dyadic_log hb hr hB ((hf.order ho).weaken (hA.trans ?_))).shrink (by gcongr)
  gcongr
  exact le_mul_of_one_le_left hb (by norm_num)

theorem interp_log {v : ℝ}
    (hf : ∀ j, JetBoundOn j 2 r f (closedBall x (2 * r)) A) (hr : 0 < r) (hv : 1 ≤ v)
    (hA : A ≤ B * Real.exp v)
    (hB : ∀ y ∈ closedBall x (2 * r), ‖f y‖ ≤ B) :
    JetBoundAt k 2 (r / (2 * v) ^ 25) f x (12 * B) :=
  (hf _).interp_log hr hv (Nat.le_ceil _) hA hB

end JetBounds

end

end OAI.Analysis.Calculus
