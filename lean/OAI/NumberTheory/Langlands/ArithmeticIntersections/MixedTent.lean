module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Copositive
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lower Fourier bound for the tent-truncated smoothed mode kernel
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory Set
open scoped ComplexConjugate
open Complex

section Packing

variable {K : ℝ → ℝ} {u C : ℝ}

lemma PackedAt.lower (h : PackedAt u C K) (he : K.Even) (hc : Continuous K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, -D ≤ K x := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-u) u) hc.continuousOn
  refine ⟨|K 0 + C| + |A|, by positivity, fun x => ?_⟩
  rcases le_or_gt |x| u with hx|hx
  · have hm := hA x (abs_le.mp hx)
    rw [Real.norm_eq_abs, abs_le] at hm
    linarith [le_abs_self A, abs_nonneg (K 0 + C)]
  · linarith [h.two_point he hx, le_abs_self (K 0 + C), abs_nonneg A]

lemma PackedAt.feature (h : PackedAt u C K) {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ a x, 0 ≤ f a x) {H : ℝ → ℝ}
    (hH : ∀ x y, H (x - y) = ∑ a, f a x * f a y) :
    PackedAt u (C * H 0) (fun x => H x * K x) := by
  intro n x c hc hx
  have hd y : H 0 = ∑ a, f a y ^ 2 := by simpa [sq] using hH y y
  calc
    _ = ∑ a, -C * ∑ i, (c i * f a (x i)) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← hd, ← Finset.sum_mul]
      ring
    _ ≤ ∑ a, ∑ i, ∑ j, (c i * f a (x i)) * (c j * f a (x j)) * K (x i - x j) :=
      Finset.sum_le_sum fun a _ => h n x (fun i => c i * f a (x i))
        (fun i => mul_nonneg (hc i) (hf ..)) hx
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [hH, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

lemma PackedAt.cos (h : PackedAt u C K) (ξ : ℝ) :
    PackedAt u (C * (3/2)) (fun x => (1 + Real.cos (ξ*x) / 2) * K x) := by
  let f (i : Fin 4) (x : ℝ) :=
    if i = 0 then (1 + Real.cos (ξ*x)) / 2
    else if i = 1 then (1 - Real.cos (ξ*x)) / 2
    else if i = 2 then (1 + Real.sin (ξ*x)) / 2
    else (1 - Real.sin (ξ*x)) / 2
  let H x := 1 + Real.cos (ξ*x) / 2
  rw [show 3/2 = H 0 by norm_num [H]]
  apply h.feature f (H := H)
  · intro i x
    unfold f
    have := abs_le.mp (Real.abs_cos_le_one (ξ*x))
    have := abs_le.mp (Real.abs_sin_le_one (ξ*x))
    split_ifs <;> linarith
  · intro x y
    simp [Fin.sum_univ_succ, f, H, mul_sub ξ, Real.cos_sub]
    ring

end Packing

variable {S : Set Nat.Primes} {r u : ℝ}

lemma ScalarPacked.mixed (h : ScalarPacked S r u) : MixedPacked S 1 1 r u := by
  obtain ⟨C, hC⟩ := h
  refine ⟨1/2, by norm_num, C * (3/2), fun ξ => ?_⟩
  convert hC.cos ξ using 1
  ext x
  have hi : (pulseK S 1 1 r u x).im = 0 := by
    rw [← pulseK_real]
    simp
  simp [exp_re, hi]
  ring

lemma ScalarPacked.lower (h : ScalarPacked S r u) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, -D ≤ (pulseK S 1 1 r u x).re := by
  obtain ⟨_, hC⟩ := h
  exact hC.lower (fun x => by simp [pulseK_neg]) ((continuous_re.comp (pulseK_continuous ..)))

def TentUpper (G : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ L : ℝ, 1 ≤ L → ∫ x, tentL L x * G x ≤ A * L

def TentLower (K : ℝ → ℂ) : Prop :=
  ∃ A : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ ξ : ℝ,
    -A * L ≤ ∫ x, tentL L x * (exp (-I * ξ * x) * K x).re

lemma TentUpper.mixed {G : ℝ → ℝ} (ht : TentUpper G) {K : ℝ → ℂ}
    (he : G.Even) (hk : ∀ x, K (-x) = conj (K x))
    (hc : Continuous G) (hkc : Continuous K)
    (hu : 0 ≤ u) {δ C : ℝ} (hd : 0 < δ)
    (hp : ∀ ξ : ℝ, PackedAt u C (fun x => G x + δ * (exp (-I * ξ * x) * K x).re)) :
    TentLower K := by
  let R (ξ x : ℝ) := (exp (-I * ξ * x) * K x).re
  have hr (ξ x) : |R ξ x| ≤ ‖K x‖ :=
    (abs_re_le_norm _).trans (by simp [norm_exp])
  have hrc ξ : Continuous (R ξ) := by unfold R; fun_prop
  have hre ξ : (R ξ).Even := by
    intro x
    unfold R
    rw [hk]
    conv => rhs; rw [← conj_re]
    simp only [map_mul, ← exp_conj, map_neg, conj_I, conj_ofReal, neg_neg, ofReal_neg,
      neg_mul, mul_neg]
  let F ξ x := G x + δ * R ξ x
  have hfe ξ : (F ξ).Even := by intro x; simp [F, he x, hre ξ x]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-u) u) (f := fun x => |G x| + δ * ‖K x‖) (by fun_prop)
  have hfb ξ x (hx : |x| ≤ u) : |F ξ x| ≤ M := by
    refine (abs_add_le ..).trans (le_trans ?_ (hM x (abs_le.mp hx)))
    rw [abs_mul, abs_of_pos hd, Real.norm_eq_abs]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr ..) hd.le)).trans (le_abs_self _)
  let D := 2*|M| + |C|
  have hb ξ x (hx : |x| ≤ u) : F ξ 0 + C ≤ F ξ x + D := by
    unfold D
    linarith [abs_le.mp (hfb ξ 0 (by simpa)), abs_le.mp (hfb ξ x hx),
      le_abs_self M, le_abs_self C]
  obtain ⟨A, hA⟩ := ht
  refine ⟨(D * (u+1)^2 + A) / δ, fun L hL ξ => ?_⟩
  have p : PackedAt u C (F ξ) := hp ξ
  have h0 := p.tent_lower hu (hfe ξ) (hc.add (continuous_const.mul (hrc ξ)))
    (D := D) (by unfold D; positivity) (hb ξ) (show 0 ≤ L by linarith)
  have heq x : tentL L x * F ξ x = tentL L x * G x + δ * (tentL L x * R ξ x) := by
    unfold F; ring
  simp_rw [heq] at h0
  rw [integral_add (tentL_integrable_mul hc _)
    ((tentL_integrable_mul (hrc ξ) _).const_mul _), integral_const_mul] at h0
  rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀' hd]
  change _ ≤ δ * ∫ x, tentL L x * R ξ x
  linarith [hA L hL]

lemma MixedPacked.tentLower {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
    (h : MixedPacked S a b r u) (hu : 0 ≤ u)
    (ht : TentUpper (fun x => (pulseK S 1 1 r u x).re)) :
    TentLower (pulseK S a b r u) := by
  obtain ⟨_, hd, _, hp⟩ := h
  exact ht.mixed (fun x => by simp [pulseK_neg]) (pulseK_neg S a b r u)
    (continuous_re.comp (pulseK_continuous ..)) (pulseK_continuous ..) hu hd hp

/-- If a kernel is bounded below and becomes integrable after averaging against a positive
weight, with finite first moment, then its integrals against normalized triangles are bounded
above. -/
lemma tentUpper_of_average {G B : ℝ → ℝ} (hc : Continuous G)
    (hg : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, -D ≤ G x) (hbc : Continuous B) (hp : ∀ x, 0 ≤ B x)
    (hb : Integrable B) (hm : 0 < ∫ x, B x) (hmom : Integrable (fun x => |x| * B x))
    (hi : ∀ y, Integrable (fun x => B (y - x) * G x))
    (he : Integrable (fun y => ∫ x, B (y - x) * G x)) :
    TentUpper G := by
  let m := ∫ x, B x
  change 0 < m at hm
  let d := (∫ x, |x| * B x) / m
  have hd : 0 ≤ d := div_nonneg
    (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hp x)) hm.le
  obtain ⟨D, hD, hl⟩ := hg
  let H x := G x + D
  have hH x : 0 ≤ H x := by unfold H; linarith [hl x]
  let E y := ∫ x, B (y - x) * G x
  change Integrable E at he
  let N := ∫ y, |E y|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  refine ⟨((1+d) * N + (2*d + d^2)*m*D) / m, fun L hL1 => ?_⟩
  have hL : 0 ≤ L := by linarith
  let T := tentL (L+d)
  have htp y : 0 ≤ T y := tentL_nonneg ..
  have ht y : T y ≤ L+d := tentL_le (add_nonneg hL hd) y
  -- Slightly broadened triangle convolved with B/m dominates the original triangle.
  have hmajor x : m * tentL L x ≤ ∫ y, T y * B (y - x) := by
    rw [← integral_add_right_eq_self _ x]
    simp_rw [add_sub_cancel_right]
    unfold tentL
    rw [mul_max_of_nonneg _ _ hm.le, mul_zero, max_le_iff]
    refine ⟨?_, integral_nonneg fun y => mul_nonneg (htp _) (hp _)⟩
    calc
      _ = ∫ y, (L - |x| + d) * B y - |y| * B y := by
        rw [integral_sub (hb.const_mul _) hmom, integral_const_mul]
        change m * _ = _ * m - _
        rw [add_mul, show d * m = ∫ y, |y| * B y from div_mul_cancel₀ _ hm.ne']
        ring
      _ ≤ _ := by
        refine integral_mono ((hb.const_mul _).sub hmom) ?_ (fun y => ?_)
        · refine hb.bdd_mul (c := L+d) (by unfold T; fun_prop) ?_
          exact (Filter.Eventually.of_forall fun y =>
            by simpa [Real.norm_of_nonneg (htp (y+x))] using ht (y+x))
        · rw [← sub_mul]
          refine mul_le_mul_of_nonneg_right (le_max_of_le_left ?_) (hp y)
          linarith [abs_add_le y x]
  have hTE : Integrable (fun y => T y * E y) :=
    he.bdd_mul (c := L+d) (tentL_continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_of_nonneg (htp y)] using ht y)
  let F y x := T y * (B (y-x) * H x)
  have hFy y : Integrable (F y) ∧ ∫ x, F y x = T y * E y + T y * (m*D) := by
    unfold F H
    simp_rw [mul_add (B _)]
    have hi' := (hb.comp_sub_left y).mul_const D
    refine ⟨((hi y).add hi').const_mul _, ?_⟩
    rw [integral_const_mul, integral_add (hi y) hi', integral_mul_const, integral_sub_left_eq_self,
      mul_add]
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h0 : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F T H; fun_prop
    rw [integrable_prod_iff h0.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => (hFy y).1, ?_⟩
    have hn y x : ‖F y x‖ = F y x :=
      Real.norm_of_nonneg (mul_nonneg (htp _) (mul_nonneg (hp _) (hH _)))
    simp only [Function.uncurry_apply_pair, hn, (hFy _).2]
    exact hTE.add ((tentL_integrable _).mul_const _)
  have hs : m * ((∫ x, tentL L x * G x) + L^2 * D) ≤ (L+d)*N + (L+d)^2*(m*D) := by
    calc
      _ = ∫ x, m * (tentL L x * H x) := by
        rw [integral_const_mul]
        unfold H
        simp_rw [mul_add (tentL L _)]
        rw [integral_add (tentL_integrable_mul hc L) ((tentL_integrable _).mul_const _),
          integral_mul_const, integral_tentL hL]
      _ ≤ ∫ x, ∫ y, F y x := by
        have hch : Continuous H := hc.add continuous_const
        refine integral_mono ((tentL_integrable_mul hch _).const_mul _)
          hF.integral_prod_right (fun x => ?_)
        unfold F
        simp_rw [← mul_assoc, integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hmajor x) (hH _)
      _ = (∫ y, T y * E y) + (L+d)^2*(m*D) := by
        rw [← integral_integral_swap hF]
        simp_rw [(hFy _).2]
        rw [integral_add hTE ((tentL_integrable _).mul_const _), integral_mul_const]
        rw [show (∫ y, T y) = (L+d)^2 from integral_tentL (by positivity)]
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        unfold N
        rw [← integral_const_mul]
        exact integral_mono hTE (he.abs.const_mul _) fun y =>
          mul_le_mul_of_nonneg (ht y) (le_abs_self _) (htp _) (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀' hm]
  have hpos : 0 ≤ (L-1) * (d*N + d^2*m*D) :=
    mul_nonneg (sub_nonneg.mpr hL1) (by positivity)
  linarith only [hs, hpos]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
