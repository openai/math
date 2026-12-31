module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tame signed local smoothing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace SmoothStep

local notation "w" => cone (1/4)

structure Low (δ : ℝ) (k K : ℕ) (M : ℝ) (u : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  basic {j f C} : JetBound w j f C → JetBound w j (u f) (M*C)
  gain {j f C} : JetBound w j f C → JetBound w (j+k) (u f) (M*δ⁻¹^k*C)
  error {j f C} : JetBound w (j+K) f C → JetBound w j (f-u f) (M*δ^K*C)

variable {δ M N : ℝ} {k K : ℕ}
variable {u v : (ℝ → ℝ) → ℝ → ℝ}

theorem Low.improve (hu : Low δ k K M u) (hv : Low δ k 1 N v)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hδ : 0 < δ) :
    Low δ k (K+1) (M + N * (1+M)) (fun f => u f + v (f - u f)) where
  basic hf := ((hu.basic hf).add (hv.basic (hf.sub (hu.basic hf)))).weaken
    (le_of_eq (by ring))
  gain hf := ((hu.gain hf).add (hv.gain (hf.sub (hu.basic hf)))).weaken
    (le_of_eq (by ring))
  error {j f C} hf := by
    rw [show j + (K+1) = j+1+K by omega] at hf
    rw [← sub_sub]
    apply (hv.error (hu.error hf)).weaken
    rw [show _ * (_ * C) = N*M*δ^(K+1)*C by ring]
    have := hf.nonneg
    gcongr
    nlinarith

theorem Low.both (hu : Low δ k K M u) (hv : Low δ 1 K N v)
    (hm : 0 ≤ M) (hδ : 0 < δ) :
    Low δ (k+1) K (M + N*M) (fun f => v (u f)) where
  basic hf := (hv.basic (hu.basic hf)).weaken (by nlinarith [hf.nonneg])
  gain {j f C} hf := by
    apply (hv.gain (hu.gain hf)).weaken
    rw [show _ * (_ * C) = N*M*δ⁻¹^(k+1)*C by ring]
    have := hf.nonneg
    gcongr
    exact le_add_of_nonneg_left hm
  error {j f C} hf := by
    rw [← sub_add_sub_cancel f (u f)]
    exact ((hu.error hf).add (hv.error (hu.basic hf))).weaken (le_of_eq (by ring))

variable {f : ℝ → ℝ} {j : ℕ} {C : ℝ}

private def F (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

private def avg (δ : ℝ) (f : ℝ → ℝ) :=
  δ⁻¹ • ((fun x => F f (x+δ)) - F f)

private theorem dF (h : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt (F f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable ..)
    h.continuous.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt

private theorem df (h : ContDiff ℝ ∞ f) : deriv (F f) = f := funext fun x => (dF h x).deriv

private theorem smoothF (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (F f) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (dF h x).differentiableAt, by rwa [df h]⟩

private theorem smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avg δ f) :=
  (((smoothF h).comp (contDiff_id.add contDiff_const)).sub (smoothF h)).const_smul δ⁻¹

private theorem jet (h : ContDiff ℝ ∞ f) (x : ℝ) :
    iteratedDeriv k (avg δ f) x =
      (iteratedDeriv k (F f) (x+δ) - iteratedDeriv k (F f) x) / δ := by
  have a := (smoothF h).of_le (nat_le_inf k)
  have b : ContDiff ℝ k (fun x => F f (x+δ)) := a.comp (contDiff_id.add contDiff_const)
  rw [avg, iteratedDeriv_const_smul_field, iteratedDeriv_sub b.contDiffAt a.contDiffAt,
    iteratedDeriv_comp_add_const, smul_eq_mul, div_eq_inv_mul]

private theorem slope (h : ContDiff ℝ ∞ f) (k : ℕ) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Set.Ioo x y, iteratedDeriv (k+1) f z =
      (iteratedDeriv k f y - iteratedDeriv k f x) / (y-x) := by
  rw [iteratedDeriv_succ]
  have d := h.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
  exact exists_hasDerivAt_eq_slope _ _ hxy d.continuous.continuousOn
    (fun z _ => (d z).hasDerivAt)

private theorem mean (h : ContDiff ℝ ∞ f) (hp : 0 < δ) (k : ℕ) (x : ℝ) :
    ∃ y ∈ Set.Ioo x (x+δ), iteratedDeriv k (avg δ f) x = iteratedDeriv k f y := by
  obtain ⟨y, hy, he⟩ := slope (smoothF h) k (lt_add_of_pos_right x hp)
  rw [iteratedDeriv_succ', df h, add_sub_cancel_left] at he
  exact ⟨y, hy, by rw [jet h, he]⟩

private theorem nearby (h : JetBound w j f C) (hk : k ≤ j) {x y : ℝ}
    (hy : y ∈ Set.Icc x (x+1)) :
    exp (w x) * ‖iteratedDeriv k f y‖ ≤ exp 1 * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.est hk y) (Real.exp_pos 1).le)
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  rw [cone, cone]
  linarith [hy.1, hy.2, abs_sub_abs_le_abs_sub x y,
    abs_of_nonpos (sub_nonpos.mpr hy.1)]

private theorem one (hp : 0 < δ) (hd : δ ≤ 1) :
    Low δ 1 1 (exp 1 + 1) (avg δ) := by
  have basic {j f C} (h : JetBound w j f C) : JetBound w j (avg δ f) ((exp 1 + 1)*C) := by
    refine ⟨smooth h.smooth, fun {k} hk x => ?_⟩
    obtain ⟨y,hy,he⟩ := mean h.smooth hp k x
    rw [he]
    exact (nearby h hk ⟨hy.1.le, by linarith [hy.2]⟩).trans (by linarith [h.nonneg])
  refine ⟨basic, fun {j f C} h => ?_, fun {j f C} h => ?_⟩
  · refine ⟨smooth h.smooth, fun {k} hk x => ?_⟩
    rw [pow_one]
    cases k with
    | zero =>
      exact ((basic h).est (Nat.zero_le _) x).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hp).mpr hd)) h.nonneg)
    | succ k =>
      rw [jet h.smooth, iteratedDeriv_succ', df h.smooth, norm_div,
        Real.norm_of_nonneg hp.le, ← mul_div_assoc, div_le_iff₀ hp]
      apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.exp_pos _).le)
      rw [mul_add]
      have hk' := Nat.le_of_succ_le_succ hk
      apply (add_le_add (nearby h hk' ⟨by linarith, by linarith⟩) (h.est hk' x)).trans
      exact le_of_eq (by field_simp)
  · refine ⟨h.smooth.sub (smooth h.smooth), fun {k} hk x => ?_⟩
    obtain ⟨y,hy,he⟩ := mean h.smooth hp k x
    obtain ⟨z,hz,hd'⟩ := slope h.smooth k hy.1
    rw [iteratedDeriv_sub h.finiteAt (basic h).finiteAt, he, norm_sub_rev,
      ← (eq_div_iff (sub_pos.mpr hy.1).ne').mp hd', norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le), ← mul_assoc, pow_one, mul_right_comm _ δ]
    have e := nearby h (Nat.succ_le_succ hk) ⟨hz.1.le, by linarith [hz.2,hy.2]⟩
    have := h.nonneg
    exact mul_le_mul (e.trans (by linarith)) (by linarith [hy.2])
      (sub_nonneg.mpr hy.1.le) (by positivity)

def Works (k K : ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ u, Low δ k K M u

theorem works (k K : ℕ) : Works k K := by
  have first : Works 1 K := by
    induction K with
    | zero =>
      refine ⟨1, by norm_num, fun δ hp _ => ⟨fun _ => 0, ?_⟩⟩
      refine ⟨fun h => JetBound.zero.weaken ?_, fun h => JetBound.zero.weaken ?_,
        fun h => by simpa using h⟩
      all_goals have := h.nonneg; positivity
    | succ K ih =>
      obtain ⟨M,hM,ih⟩ := ih
      refine ⟨M+(exp 1+1)*(1+M), by positivity, fun δ hp hd => ?_⟩
      obtain ⟨_,hu⟩ := ih δ hp hd
      exact ⟨_, hu.improve (one hp hd) hM (by positivity) hp⟩
  induction k with
  | zero =>
    refine ⟨1, by norm_num, fun δ hp _ => ⟨id, ⟨fun h => by simpa using h, fun h => by simpa using h, ?_⟩⟩⟩
    intro j f C h
    rw [id_eq, sub_self]
    have := h.nonneg
    exact JetBound.zero.weaken (by positivity)
  | succ k ih =>
    obtain ⟨M,hM,ih⟩ := ih
    obtain ⟨N,hN,first⟩ := first
    refine ⟨M+N*M, by positivity, fun δ hp hd => ?_⟩
    obtain ⟨_,hu⟩ := ih δ hp hd
    obtain ⟨_,hv⟩ := first δ hp hd
    exact ⟨_, hu.both hv hM hp⟩

end SmoothStep
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
