module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Layer
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Size

/-! Cancel external factors in family price comparisons. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Sector.Panel
open Sheet Coh NFlag
open scoped BigOperators unitInterval

variable {W : Coh} {ι : Type*} [Fintype ι] [W.Metric] [W.TensorCompat] [W.Strict]
  [BackAPI] [BackLocal]
variable {A B : W.C.Ob} {v : W.Place} {T : ℝ} {Z : Sector W ι}
  (p : Z.Panel v T A)
variable {x y : ι → W.G.Back.NFlag} {f : W.G.Back.NFlag}
include p

theorem priceF_swap (u : ∀ i, W.StepF A (x i)) (b : W.Register B)
    (w : ∀ i, W.StepF B (y i)) :
    Z.priceF v T (A * B) (fun i => x i * y i) =
      Z.priceF v T (B * A) (fun i => y i * x i) := by
  have on : A.back.swap B.back :ₒ (A * B).back ⟶ (B * A).back := by wt
  rw [← (p.rr b).priceF_act (fun i => (u i).mul (w i)) on (Ob.iso_swap ..)]
  simp only [Harr_swap, act_swap (u _).host (w _).host]

theorem priceF_mix (u : ∀ i, W.StepF A (x i)) (w : ∀ i, W.StepF A (y i)) (t : I) :
    Z.priceF v T A (fun i => (x i).mix (y i) t) ≤
      (1-(t:ℝ))* Z.priceF v T A x + (t:ℝ)* Z.priceF v T A y := by
  rw [← p.priceF_smul (fun i => (u i).host) (sub_nonneg.mpr t.2.2),
      ← p.priceF_smul (fun i => (w i).host) t.2.1]
  have e (i) := (u i).host.trans (w i).host.symm
  simp_rw [mix_eq (e _)]
  exact p.priceF_add (fun i => (u i).smul _) (fun i => (w i).smul _)

private theorem priceF_double (u : ∀ i, W.StepF A (x i)) (b : W.Register B) (w : W.StepF B f) :
    Z.priceF v T (B * B * A) (fun i => ((1/2:ℝ) • (f*f)) * x i) ≤
      Z.priceF v T (B * A) (fun i => f * x i) := by
  let z := (W.H B).anchor 0
  have hz := b.bundle.step_anchor 0
  have pf := p.ll b
  have pp := p.ll (b.mul b)
  have fst : Z.priceF v T (B * B * A) (fun i => z*f*x i) =
      Z.priceF v T (B * A) (fun i => f*x i) := by
    simp_rw [z, mul_assoc, ← ll_eq]
    exact pf.priceF_ll (fun i => w.mul (u i)) b
  have snd : Z.priceF v T (B * B * A) (fun i => f*z*x i) =
      Z.priceF v T (B * A) (fun i => f*x i) := by
    simp_rw [mul_assoc]
    rw [(p.extend b).priceF_swap (fun _ => w) pf.register (fun i => hz.mul (u i))]
    simp_rw [mul_assoc, ← ll_eq]
    rw [(p.rr b).priceF_ll (fun i => (u i).mul w) b,
        p.priceF_swap u b (fun _ => w)]
  have h := pp.priceF_add (fun i => (hz.mul w).mul (u i)) (fun i => (w.mul hz).mul (u i))
  rw [fst, snd] at h
  have ff : z*f + f*z = f*f := by
    rw [NFlag.mul_add_mul ((host_anchor ..).trans w.host.symm) (w.host.trans (host_anchor ..).symm)]
    rw [add_anchor w.host, anchor_add w.host, NFlag.shift_zero]
  have step (i) : ((1/2:ℝ) • (f*f)) * x i =
      (1/2:ℝ) • (z*f*x i + f*z*x i) := by
    have e : (z*f).host = (f*z).host := (hz.mul w).host.trans (w.mul hz).host.symm
    symm
    rw [NFlag.mul_add_mul e rfl, NFlag.smul_mul, ff,
        NFlag.smul_add _ rfl, ← NFlag.add_smul (by norm_num) (by norm_num)]
    norm_num [NFlag.one_smul]
  simp_rw [step]
  rw [pp.priceF_smul (fun i =>
    (((hz.mul w).mul (u i)).add ((w.mul hz).mul (u i))).host) (by norm_num)]
  linarith only [h]

private theorem cancel_aux (u : ∀ i, W.StepF A (x i)) (b : W.Register B)
    (w : W.StepF B f) (hf : f.mean = 0) (n : ℕ) :
    Z.priceF v T A x ≤ Z.priceF v T (B * A) (fun i => f * x i) +
      (3/4)^n * f.size + W.deltaF T A x := by
  induction n generalizing B f with
  | zero =>
    rw [← p.priceF_ll u b]
    refine ((p.ll b).priceF_compare (fun i => (u i).ll b.bundle) (fun i => w.mul (u i))).trans ?_
    have de : W.deltaF T (B * A) (fun i => (x i).ll (W.H B)) = W.deltaF T A x := by
      simp only [deltaF, (u _).feeF_ll b]
    rw [de, pow_zero, one_mul]
    gcongr
    have := p.even.nonempty
    apply Finset.expect_le Finset.univ_nonempty
    intro i _
    have rx : 0 < (x i).host.rk := by rw [(u i).host, rk_H]; exact p.register.pos
    rw [ll_eq, d₁_mul_right ((host_anchor ..).trans w.host.symm) rx,
        NFlag.d₁_comm ((host_anchor ..).trans w.host.symm)]
    exact (d₁_le_d₂ ..).trans_eq (d₂_zero w.host)
  | succ n ih =>
    have rf : 0 < f.host.rk := by rw [w.host, rk_H]; exact b.pos
    have mn : ((1/2:ℝ) • (f*f)).mean = 0 := by
      rw [mean_smul (by norm_num), mean_mul rf rf, hf, add_zero, mul_zero]
    refine (ih (b.mul b) ((w.mul w).smul _) mn).trans (add_le_add
      (add_le_add (p.priceF_double u b w) ?_) le_rfl)
    rw [pow_succ, mul_assoc, size_smul _ (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := size_mul_sq rf rf
    rw [hf] at h
    have := f.size_nonneg
    rw [← sq_le_sq₀ (mul_nonneg (by norm_num) (f*f).size_nonneg) (by positivity)]
    nlinarith only [h, sq_nonneg f.size]

open Filter Topology

theorem priceF_cancel (u : ∀ i, W.StepF A (x i)) (b : W.Register B) (w : W.StepF B f) :
    Z.priceF v T A x ≤ Z.priceF v T (B * A) (fun i => f * x i) + W.deltaF T A x := by
  let t := -f.mean
  have mn : (f.shift t).mean = 0 := by
    rw [mean_shift w.host (by rw [rk_H]; exact b.pos)]
    exact add_neg_cancel _
  have h := p.cancel_aux u b (w.shift t) mn
  have step (i) : f.shift t * x i = (f * x i).shift t := by
    simpa only [NFlag.shift_zero, add_zero] using shift_mul_shift f (x i) t 0
  simp only [step, priceF_shift] at h
  have l : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (f.shift t).size) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => (3/4:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using q.mul_const (f.shift t).size
  rw [← add_zero (Z.priceF v T (B * A) _)]
  exact ge_of_tendsto' ((l.const_add _).add_const _) h

end OAI.NumberTheory.BSD.RADCOM.C14.Sector.Panel

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet NFlag

variable {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
variable {T : ℝ} {A B : W.C.Ob} {x y : W.G.Back.NFlag}

theorem StepF.feeF_mul (u : W.StepF A x) (w : W.StepF B y)
    (a : W.Register A) (b : W.Register B) (ht : 0 < T) :
    W.feeF T (A * B) (x * y) ≤ W.feeF T A x + W.feeF T B y := by
  rw [mul_def, u.host, w.host, ← u.feeF_rr b, ← w.feeF_ll a]
  exact (u.rr b.bundle).feeF_add (w.ll a.bundle) (a.mul b) ht

theorem TestF.feeF_mul (u : W.TestF A x) (w : W.StepF B y)
    (a : W.Register A) (b : W.Register B) (ht : 0 < T) :
    W.feeF T (A * B) (x * y) ≤ W.feeF T B y := by
  simpa only [u.feeF, zero_add] using u.toStepF.feeF_mul w a b ht

end OAI.NumberTheory.BSD.RADCOM.Coh
