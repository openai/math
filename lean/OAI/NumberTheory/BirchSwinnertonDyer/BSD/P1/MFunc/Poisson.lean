module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Reflection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Hadamard

/-!
# The Poisson-weighted sum and the real part of the log derivative
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Complex
open scoped ComplexConjugate

variable {f : MFunc} {a : ℝ} {z s : ℂ}

/-- Real part of a logarithmic derivative kernel. -/
def pk (z s : ℂ) : ℝ := ((z-s)⁻¹).re

theorem pk_nonneg (h : s.re ≤ z.re) : 0 ≤ pk z s := by
  rw [pk, inv_re, sub_re]
  exact div_nonneg (sub_nonneg.mpr h) (normSq_nonneg _)

private theorem recover {ι : Type} {u : ι → ℝ} {R : ι → ι} {x : ℝ}
    (h : HasSum (fun s => u s + u (R s)) (x + x))
    (he : Function.Involutive R)
    (hb : ∀ s, ‖u s‖ ≤ |u s + u (R s)|) :
    HasSum u x := by
  have hu := (h.summable.abs.of_norm_bounded hb).hasSum
  have h' := h.unique (hu.add ((he.toPerm R).hasSum_iff.mpr hu))
  rw [show x = ∑' s, u s by linarith]
  exact hu

/-- On taking real parts, Hadamard's formula can be split into two sums.
With reflection symmetry we need no constant term even for a single point. -/
private theorem poisson_two (hf : f.Had) (he : f.FE) :
    HasSum (fun s => (f.ord s : ℝ) * pk 2 s) (f.reg 2).re := by
  have hz : f.ord 2 = 0 := hf.ord_zero (by left; simp)
  let u (s) := (f.ord s : ℝ) * pk 2 s
  let R (s : ℂ) := 1 - conj s
  have hw : f.ord (R 2) = 0 := (he.ord_reflect _).trans hz
  have h : HasSum (fun s => u s + u (R s)) ((f.reg 2).re + (f.reg 2).re) := by
    have h := hasSum_re (hf.expansion 2 (R 2))
    rw [reg_eq hw, he.log_reflect hz, ← reg_eq hz, sub_neg_eq_add, add_re, conj_re] at h
    apply h.congr_fun
    intro s
    have hRs : f.ord (R s) = f.ord s := he.ord_reflect s
    have e : R 2 - s = -conj (2 - R s) := by simp [R]; ring
    unfold u
    rw [dk, e, inv_neg, ← map_inv₀, sub_neg_eq_add, mul_re, add_re, conj_re, hRs]
    simp [pk, mul_add]
  refine recover h (by intro; simp [R]) fun s => ?_
  have hRs : f.ord (R s) = f.ord s := he.ord_reflect s
  rw [← Real.norm_eq_abs, hRs, ← mul_add]
  by_cases h0 : f.ord s = 0
  · simp [h0]
  have hp (s) (hs : f.ord s ≠ 0) : 0 ≤ pk 2 s :=
    pk_nonneg ((hf.support hs).2.trans (by norm_num))
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hp _ h0),
    Real.norm_of_nonneg (add_nonneg (hp _ h0) (hp _ (hRs ▸ h0)))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp _ (hRs ▸ h0))) (norm_nonneg _)

theorem Had.hasSum_pk (hf : f.Had) (he : f.FE) (z) :
    HasSum (fun s => (f.ord s : ℝ) * pk z s) (f.reg z).re := by
  have h := (hasSum_re (hf.expansion z 2)).add (poisson_two hf he)
  rw [sub_re, sub_add_cancel] at h
  exact h.congr_fun fun s => by simp [dk, pk, mul_re, mul_sub]

open Filter Topology in
private lemma regular_center (f : MFunc) : ∃ t, f.ord (center t) = 0 := by
  have hc : Tendsto center (𝓝[≠] 0) (𝓝[≠] (center 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨((show Continuous center by unfold center; fun_prop).tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono (fun _ h => center_injective.ne h)⟩
  obtain ⟨t, ht⟩ := (hc.eventually (f.eventually_ne _)).exists
  exact ⟨t, ord_zero.mpr ht⟩

theorem Had.poisson (hf : f.Had) (he : f.FE)
    (hc : ∀ s, f.ord s ≠ 0 → s.re = 1/2) (ha : 3/2 ≤ a) (v : ℝ) :
    HasSum (fun u : ℝ => (f.ord (center u) : ℝ) * (a / (a^2 + (u-v)^2)))
      (logDeriv f (center v + a)).re := by
  have h1 : Far (center v + a) := by left; simp; linarith
  obtain ⟨t, ht⟩ := regular_center f
  have hi : (logDeriv f (center t)).re = 0 := by
    have hr := congrArg re (he.log_reflect ht)
    simp at hr
    linarith
  have h := hasSum_re (hf.expansion (center v + a) (center t))
  rw [reg_eq (hf.ord_zero h1), reg_eq ht, sub_re, hi, sub_zero] at h
  have h' := (center_injective.hasSum_iff (by
    intro s hs
    have : f.ord s = 0 := not_not.mp fun hn => hs ⟨_, center_im_eq (hc s hn)⟩
    simp [this])).mpr h
  refine h'.congr_fun fun u => ?_
  rw [Function.comp_apply]
  simp [mul_re, dk, inv_re, normSq_apply]
  left
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
