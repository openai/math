module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Independence.Basic

/-!
# From packed positivity to copositivity

A simple merging-neighbours trick to replace P1 scalar:packing's argument with a
random separated set. With an ℓ² error bound, positivity of a kernel tested only
on separated sets implies copositivity on all finite sets after adjusting it by
a bounded amount near zero. Indeed, arrange that nearby pairs have exactly the same
mutual kernel value as the diagonal. Then the quadratic form is affine as we transfer
weight between two nearby points, so we may merge them.

To integrate a copositive kernel against any product μ×μ we simply test it on
arbitrarily many i.i.d. points, now unrestricted by packing.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory
open ProbabilityTheory
open Finset

variable {K : ℝ → ℝ} {u C : ℝ}

lemma PackedAt.finset (h : PackedAt u C K) {ι : Type*} (s : Finset ι) (x c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u < |x i - x j|) :
    -C * ∑ i ∈ s, c i ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K (x i - x j) := by
  let e := (Fintype.equivFin s).symm
  have hs (f : ι → ℝ) : ∑ i, f (e i) = ∑ i ∈ s, f i :=
    (e.sum_comp fun i => f i).trans (s.sum_attach f)
  have hp := h _ (fun i => x (e i)) (fun i => c (e i)) (fun _ => hc _)
    (fun i j hij => hx _ (e i).property _ (e j).property
      (fun eq => hij (e.injective (Subtype.ext eq))))
  simp_rw [← hs]
  exact hp

/-- Propagate packed copositivity by merging near pairs. -/
lemma PackedAt.copos_finset (h : PackedAt u 0 K) (he : K.Even)
    (hk : ∀ x, |x| ≤ u → K x = K 0)
    {ι : Type*} (x : ι → ℝ) (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K (x i - x j) := by
  classical
  let k (i j : ι) := K (x i - x j)
  have ke (i j) : k i j = k j i := by simpa [k] using he (x j - x i)
  let Q (s : Finset ι) (c : ι → ℝ) := ∑ i ∈ s, ∑ j ∈ s, c i * c j * k i j
  change 0 ≤ Q s c
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u < |x i - x j|
    · simpa [Q, k] using h.finset s x c hc hx
    push Not at hx
    let r (b : ι → ℝ) (i : ι) := ∑ a ∈ s, b a * k i a
    have pair : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ k i j = K 0 ∧ r c i ≤ r c j := by
      obtain ⟨i, hi, j, hj, hne, hle⟩ := hx
      rcases le_total (r c i) (r c j) with hr|hr
      · exact ⟨i, hi, j, hj, hne, hk _ hle, hr⟩
      · exact ⟨j, hj, i, hi, hne.symm, (ke _ _).trans (hk _ hle), hr⟩
    obtain ⟨i, hi, j, hj, hne, hkij, hrij⟩ := pair
    let b a := c a + (if i = a then c j else 0) - (if j = a then c j else 0)
    have bz : b j = 0 := by simp [b, hne]
    have hb (a) : 0 ≤ b a := by
      by_cases heq : j = a
      · exact heq ▸ bz.ge
      simp only [b, ite_eq_right heq, sub_zero]
      exact add_nonneg (hc _) (by split <;> simp [hc])
    have step (f : ι → ℝ) : ∑ a ∈ s, b a * f a =
        ∑ a ∈ s, c a * f a + c j * f i - c j * f j := by
      simp [b, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, ite_mul, hi, hj]
    have hbr : r b i ≤ r b j := by
      have hd a : k a a = K 0 := by simp [k]
      unfold r
      rw [step, step, ke j i, hkij, hd, hd, add_sub_cancel_right, add_sub_cancel_right]
      exact hrij
    have le (f : ι → ℝ) (hle : f i ≤ f j) : ∑ a ∈ s, b a * f a ≤ ∑ a ∈ s, c a * f a := by
      rw [step, sub_le_iff_le_add, add_le_add_iff_left]
      exact mul_le_mul_of_nonneg_left hle (hc _)
    calc
      0 ≤ Q (s.erase j) b := ih _ (erase_ssubset hj) b hb
      _ = Q s b := by
        conv => rhs; rw [← insert_erase hj]
        simp only [Q, sum_insert (notMem_erase j s), bz, zero_mul, mul_zero,
          sum_const_zero, zero_add]
      _ = ∑ a ∈ s, b a * r b a := by simp [Q, r, mul_sum, mul_assoc]
      _ ≤ ∑ a ∈ s, c a * r b a := le _ hbr
      _ = ∑ a ∈ s, b a * r c a := by
        simp only [r, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by rw [ke d a]; ring
      _ ≤ ∑ a ∈ s, c a * r c a := le _ hrij
      _ = Q s c := by simp [Q, r, mul_sum, mul_assoc]

lemma PackedAt.copos (h : PackedAt u C K) (hu : 0 ≤ u) (he : K.Even) {G : ℝ → ℝ}
    (hnear : ∀ x, |x| ≤ u → K 0 + C ≤ G x)
    (hfar : ∀ x, u < |x| → K x ≤ G x)
    {ι : Type*} (x : ι → ℝ) (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * G (x i - x j) := by
  let H y := if u < |y| then K y else K 0 + C
  have hz : H 0 = K 0 + C := ite_eq_right (by simpa)
  have hH : PackedAt u 0 H := by
    intro n y b hb hy
    have h_eq i j : b i * b j * H (y i - y j) =
        b i * b j * K (y i - y j) + if i = j then C * b i ^ 2 else 0 := by
      split_ifs with hij
      · rw [hij, sub_self, hz]; ring
      · simp [H, hy i j hij]
    simp_rw [h_eq, sum_add_distrib]
    simpa [← mul_sum, ← neg_le_iff_add_nonneg, neg_mul] using h _ y b hb hy
  have h0 := hH.copos_finset
    (fun y => by simp [H, he y])
    (fun y hy => (ite_eq_right (not_lt_of_ge hy)).trans hz.symm) x s c hc
  refine h0.trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc i) (hc j)))
  dsimp [H]
  split
  · exact hfar _ ‹_›
  · exact hnear _ (not_lt.mp ‹_›)

private lemma copos_prob {G : ℝ → ℝ} (hg : ∀ n (x : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, G (x i - x j)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun p => G (p.1 - p.2)) (μ.prod μ)) :
    0 ≤ ∫ p, G (p.1 - p.2) ∂(μ.prod μ) := by
  let m := ∫ p, G (p.1 - p.2) ∂(μ.prod μ)
  change 0 ≤ m
  by_contra! hm
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((G 0 - m) / -m))
  rw [max_lt_iff, div_lt_iff₀ (neg_pos.mpr hm)] at hn
  let P := Measure.pi (fun _ : Fin n => μ)
  have hmp (i j : Fin n) (hne : i ≠ j) :
      MeasurePreserving (fun x => (x i, x j)) P (μ.prod μ) := by
    refine ⟨by fun_prop, ?_⟩
    have hev (a : Fin n) : MeasurePreserving (fun x => x a) P μ :=
      measurePreserving_eval (fun _ : Fin n => μ) a
    have hind : iIndepFun (fun i x => x i) P :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    rw [(hind.indepFun hne).map_prod_eq_prod_map_map
        (hev i).measurable.aemeasurable (hev j).measurable.aemeasurable,
      (hev i).map_eq, (hev j).map_eq]
  have hint (i j : Fin n) : Integrable (fun x => G (x i - x j)) P := by
    by_cases he : i = j
    · simp_rw [he, sub_self]; exact integrable_const _
    exact ((hmp i j he).integrable_comp hi.aestronglyMeasurable).2 hi
  have eqn (i j : Fin n) : ∫ x, G (x i - x j) ∂P =
      m + if i = j then G 0 - m else 0 := by
    split_ifs with he
    · simp [he]
    rw [add_zero]
    unfold m
    rw [← (hmp i j he).map_eq, integral_map (by fun_prop)]
    rw [(hmp i j he).map_eq]
    exact hi.aestronglyMeasurable
  have hpos : 0 ≤ ∫ x, ∑ i, ∑ j, G (x i - x j) ∂P := integral_nonneg (hg n)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))] at hpos
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), eqn] at hpos
  simp [sum_add_distrib, ← mul_add] at hpos
  exact (mul_neg_of_pos_of_neg hn.1 (show n * m + (G 0 - m) < 0 by linarith)).not_ge hpos

lemma PackedAt.integral_nonneg (h : PackedAt u C K) (hu : 0 ≤ u) (he : K.Even) {G : ℝ → ℝ}
    (hnear : ∀ x, |x| ≤ u → K 0 + C ≤ G x)
    (hfar : ∀ x, u < |x| → K x ≤ G x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    0 ≤ ∫ p, G (p.1 - p.2) ∂(μ.prod μ) := by
  by_cases hz : μ = 0
  · simp [hz]
  by_cases hi : Integrable (fun p => G (p.1 - p.2)) (μ.prod μ)
  swap
  · exact (integral_undef hi).ge
  let c := (μ Set.univ)⁻¹
  have hm : μ Set.univ ≠ 0 := by simpa
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hm
  have hc : 0 < c.toReal := ENNReal.toReal_pos (by simp [c]) hct
  have : IsProbabilityMeasure (c • μ) := ⟨ENNReal.inv_mul_cancel hm (measure_ne_top _ _)⟩
  have hg (n) (x : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, G (x i - x j) := by
    simpa using h.copos hu he hnear hfar x univ (fun _ => 1) (by simp)
  have hp := copos_prob hg (c • μ) (by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hi.smul_measure hct).smul_measure hct)
  simpa [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
    smul_eq_mul, mul_nonneg_iff_of_pos_left hc] using hp

/-- Unscaled triangle (autocorrelation of the unit-height rectangle of length L). -/
@[expose] noncomputable def tentL (L x : ℝ) := max (L - |x|) 0

lemma tentL_nonneg (L x : ℝ) : 0 ≤ tentL L x := le_max_right _ _

lemma tentL_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : tentL L x ≤ L :=
  max_le (sub_le_self _ (abs_nonneg _)) hL

@[fun_prop] lemma tentL_continuous (L : ℝ) : Continuous (tentL L) := by unfold tentL; fun_prop

lemma tentL_hasCompactSupport (L : ℝ) : HasCompactSupport (tentL L) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Set.Icc (-L) L)
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (max_eq_right (sub_nonpos.mpr h.le)))

lemma tentL_integrable (L : ℝ) : Integrable (tentL L) :=
  (tentL_continuous _).integrable_of_hasCompactSupport (tentL_hasCompactSupport _)

lemma tentL_integrable_mul {G : ℝ → ℝ} (hg : Continuous G) (L : ℝ) :
    Integrable (fun x => tentL L x * G x) :=
  ((tentL_continuous L).mul hg).integrable_of_hasCompactSupport
    ((tentL_hasCompactSupport L).mul_right)

open Set in
lemma tentL_slice (L x : ℝ) :
    volume.real (Icc 0 L ∩ Icc x (x+L)) = tentL L x := by
  rw [Icc_inter_Icc, Real.volume_real_Icc]
  unfold tentL
  congr 1
  rcases le_total x 0 with h|h
  · rw [max_eq_left h, min_eq_right (by linarith), abs_of_nonpos h]; ring
  · rw [max_eq_right h, min_eq_left (by linarith), abs_of_nonneg h]

open Set in
lemma integral_tentL_mul {G : ℝ → ℝ} (hg : Continuous G) (L : ℝ) :
    ∫ z, tentL L z * G z =
    ∫ p, G (p.1 - p.2) ∂((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))) := by
  let μ := volume.restrict (Icc 0 L)
  have hi : Integrable (fun p => G (p.1 - p.2)) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hg.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  let J := Icc 0 L
  let H z x := J.indicator (fun _ => G z) (x - z)
  have he z : H z = (Icc z (z+L)).indicator (fun _ => G z) := by
    ext x
    have : x - z ∈ J ↔ x ∈ Icc z (z+L) := by
      simp [J, add_comm L z]
    simp [H, indicator, this]
  have slice (z c : ℝ) :
      ∫ x, (Icc z (z+L)).indicator (fun _ => c) x ∂μ = tentL L z * c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    unfold μ
    rw [measureReal_restrict_apply measurableSet_Icc, inter_comm, tentL_slice, smul_eq_mul]
  have hh : Integrable (Function.uncurry H) (volume.prod μ) := by
    have hm : Measurable (Function.uncurry H) := by
      unfold Function.uncurry H
      simp only [indicator]
      exact Measurable.ite (measurableSet_Icc.preimage (measurable_snd.sub measurable_fst))
        (by fun_prop) measurable_const
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    simp only [Function.uncurry_apply_pair, he, norm_indicator_eq_indicator_norm, slice]
    exact ⟨Filter.Eventually.of_forall fun z =>
      (integrable_const _).indicator measurableSet_Icc, tentL_integrable_mul hg.norm L⟩
  have hfirst z : ∫ x, H z x ∂μ = tentL L z * G z := by simp_rw [he, slice]
  have hsecond x : ∫ z, H z x = ∫ y, G (x - y) ∂μ := by
    rw [← integral_sub_left_eq_self (fun z => H z x) volume x]
    have eq : (fun y => H (x-y) x) = J.indicator (fun y => G (x-y)) := by
      ext; simp [H, indicator]
    rw [eq, integral_indicator measurableSet_Icc]
  simp_rw [← hfirst]
  rw [integral_integral_swap hh, integral_prod _ hi]
  simp_rw [hsecond]

lemma integral_tentL {L : ℝ} (hL : 0 ≤ L) : ∫ z, tentL L z = L ^ 2 := by
  have := integral_tentL_mul (G := fun _ => 1) continuous_const L
  rw [integral_const, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod] at this
  simpa [sq, hL] using this

lemma PackedAt.tent_lower (h : PackedAt u C K) (hu : 0 ≤ u) (he : K.Even) (hc : Continuous K)
    {D L : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |x| ≤ u → K 0 + C ≤ K x + D) (hL : 0 ≤ L) :
    -(D * (u + 1) ^ 2) * L ≤ ∫ x, tentL L x * K x := by
  let B x := D * tentL (u+1) x
  have hp x : 0 ≤ B x := mul_nonneg hD (tentL_nonneg ..)
  have hbc : Continuous B := by unfold B; fun_prop
  have hi : Integrable B := (tentL_integrable _).const_mul _
  have h0 : 0 ≤ ∫ x, tentL L x * (K x + B x) := by
    rw [integral_tentL_mul (G := fun x => K x + B x) (hc.add hbc)]
    refine h.integral_nonneg hu he ?_ (fun x _ => le_add_of_nonneg_right (hp x)) _
    intro x hx
    refine (hb x hx).trans (add_le_add le_rfl (le_mul_of_one_le_right hD ?_))
    unfold tentL
    exact le_max_of_le_left (by linarith)
  simp only [mul_add] at h0
  rw [integral_add (tentL_integrable_mul hc _) (tentL_integrable_mul hbc _)] at h0
  have h1 := integral_mono (tentL_integrable_mul hbc L) (hi.const_mul L)
    (fun x => mul_le_mul_of_nonneg_right (tentL_le hL x) (hp x))
  rw [integral_const_mul] at h1
  have heq : ∫ x, B x = D * (u+1)^2 := by
    unfold B
    rw [integral_const_mul, integral_tentL (by positivity)]
  rw [heq] at h1
  linarith

lemma PackedAt.two_point (h : PackedAt u C K) (he : K.Even) {x : ℝ} (hx : u < |x|) :
    -(K 0 + C) ≤ K x := by
  let y : Fin 2 → ℝ := fun i => if i = 0 then 0 else x
  have := h 2 y (fun _ => 1) (by simp) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [y])
  simp [Fin.sum_univ_two, y, he x] at this
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections
