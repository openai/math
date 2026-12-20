module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Regular
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer
import OAI.NumberTheory.ShaFiniteness.Flags.Convex

/-! Fees on generic registers. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet NFlag MeasureTheory
open scoped unitInterval BigOperators

variable {W : Coh} {A B : W.C.Ob} {T : ℝ} {f : W.C.Back.Arr}

/-! ## Fee -/

variable {X Y : W.G.Back.Cut}

theorem Regular.fee_nonneg (h : W.Regular A X) (a : W.Register A) (ht : 0 < T) :
    0 ≤ W.fee T A X :=
  div_nonneg (mul_nonneg (by norm_num) (h.cost_nonneg a.neutral)) (mul_pos ht a.pos).le

theorem Free.fee (h : W.Free A X) (T) : W.fee T A X = 0 := by
  simp [Coh.fee, h.cost]

variable [BackAPI]

@[simp] theorem fee_bot (W : Coh) (T A) : W.fee T A ⊥ = 0 := by
  simp [fee]

theorem Neutral.fee_full (a : W.Neutral A) (T) : W.fee T A (W.H A).full = 0 :=
  a.free_full.fee T

theorem Regular.fee_submod (h : W.Regular A X) (k : W.Regular A Y)
    (a : W.Register A) (ht : 0 < T) :
    W.fee T A (X ⊓ Y) + W.fee T A (X ⊔ Y) ≤ W.fee T A X + W.fee T A Y := by
  unfold fee
  rw [← add_div, ← add_div, ← mul_add, ← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.submod k) (by norm_num)) (mul_pos ht a.pos).le

theorem Regular.fee_map (h : W.Regular A X) (hf : f :ₒ A.back ⟶ B.back)
    (i : f.Iso) (T) : W.fee T B ((W.Harr f).map X) = W.fee T A X := by
  rw [fee, fee, h.cost_map_of_mono hf i.mono, W.r_iso hf.front_eq i.front]

theorem Regular.fee_mul_full [W.Strict] (h : W.Regular A X) (b : W.Register B) (T) :
    W.fee T (A * B) (X * (W.H B).full) = W.fee T A X := by
  rw [fee, fee, h.cost_mul b.bundle.regular_full, b.neutral.free_full.cost,
    Ob.len_full, rk_H, mul_zero, zero_add, r_mul, ← mul_assoc, ← mul_assoc,
    mul_div_mul_right _ _ b.pos.ne']

theorem Regular.fee_full_mul [W.Strict] (k : W.Regular B Y) (a : W.Register A) (T) :
    W.fee T (A * B) ((W.H A).full * Y) = W.fee T B Y := by
  rw [fee, fee, a.bundle.regular_full.cost_mul k, a.neutral.free_full.cost,
    Ob.len_full, rk_H, zero_mul, add_zero, r_mul, mul_left_comm _ (W.r A),
    mul_left_comm T (W.r A), mul_div_mul_left _ _ a.pos.ne']

/-! ## Layer fee -/

section
variable [W.Metric] {x y : W.G.Back.NFlag}

omit [BackAPI] in
theorem RegularF.feeF_nonneg (hx : W.RegularF A x) (a : W.Register A) (ht : 0 < T) :
    0 ≤ W.feeF T A x :=
  integral_nonneg (fun t => (hx.regular t).fee_nonneg a ht)

omit [BackAPI] in
theorem FreeF.feeF (hx : W.FreeF A x) (T) : W.feeF T A x = 0 := by
  simp [Coh.feeF, (hx.free _).fee]

theorem Neutral.feeF_anchor (a : W.Neutral A) (t T) :
    W.feeF T A ((W.H A).anchor t) = 0 :=
  (a.test_anchor t).feeF T

theorem StepF.fee_integrable (hx : W.StepF A x) (a : W.Neutral A) (T) :
    Integrable (fun t => W.fee T A (x.cut t)) :=
  hx.simple.integrable hx.host _ (W.fee_bot ..) (a.fee_full T)

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

private theorem feeF_eq_spread (hx : x.host = W.H A) (a : W.Neutral A) (T) :
    W.feeF T A x =
      spread (fun U : NC (W.H A) => W.fee T A U.val) (x.valAt (W.H A)) := by
  rw [feeF, spread_eq_integral (by exact a.fee_full T)]
  simp_rw [NFlag.cut_at _ hx]

theorem Neutral.feeF_indic (a : W.Neutral A) (h : X ≤ (W.H A).full) (T) :
    W.feeF T A ((W.H A).indic X) = W.fee T A X := by
  rw [feeF_eq_spread rfl a, valAt_indic rfl, OAI.NumberTheory.ShaFiniteness.indic, spread_ind (by exact W.fee_bot ..),
    val_nc h]

theorem StepF.feeF_add (hx : W.StepF A x) (hy : W.StepF A y)
    (a : W.Register A) (ht : 0 < T) :
    W.feeF T A (x + y) ≤ W.feeF T A x + W.feeF T A y := by
  rw [feeF_eq_spread (hx.add hy).host a.neutral, feeF_eq_spread hx.host a.neutral,
    feeF_eq_spread hy.host a.neutral, valAt_add hx.host]
  let D : Set (NC (W.H A)) := {U | W.Regular A U.val}
  have hh {z} (hz : W.StepF A z) : SimpleOn D (z.valAt (W.H A)) :=
    ⟨(Simple_at _ hz.host).mp hz.simple, fun t => by
      have h := hz.regular t
      rw [cut_at _ hz.host] at h
      exact h⟩
  exact (hh hx).spread_cadd_le (hh hy)
    ⟨fun _ h _ k => Regular.sup h k, fun _ h _ k => Regular.inf h k⟩
    (W.fee_bot ..) (fun _ h _ k => Regular.fee_submod h k a ht)

omit [BackAPI] in
theorem feeF_shift (W : Coh) [W.Metric] (T A) (x : W.G.Back.NFlag) (t) :
    W.feeF T A (x.shift t) = W.feeF T A x := by
  simp_rw [feeF, NFlag.cut_shift]
  exact integral_sub_right_eq_self (fun r => W.fee T A (x.cut r)) _

theorem Neutral.feeF_smul (a : W.Neutral A) (hx : x.host = W.H A)
    {c : ℝ} (hc : 0 ≤ c) (T) :
    W.feeF T A (c • x) = c * W.feeF T A x := by
  rw [feeF_eq_spread ((host_smul ..).trans hx) a, feeF_eq_spread hx a, valAt_smul hx]
  exact spread_dil (W.fee_bot ..) hc _

theorem RegularF.feeF_act (hx : W.RegularF A x) (hf : f :ₒ A.back ⟶ B.back)
    (i : f.Iso) (T) :
    W.feeF T B ((W.Harr f).act x) = W.feeF T A x := by
  have h := hx.host.trans (W.Harr_on hf).src.symm
  simp_rw [feeF, (W.iso_Harr i).cut_act h, (hx.regular _).fee_map hf i]

theorem RegularF.feeF_rr [W.Strict] (hx : W.RegularF A x) (b : W.Register B) (T) :
    W.feeF T (A * B) (x.rr (W.H B)) = W.feeF T A x := by
  simp_rw [feeF, cut_rr, (hx.regular _).fee_mul_full b]

theorem RegularF.feeF_ll [W.Strict] (hy : W.RegularF B y) (a : W.Register A) (T) :
    W.feeF T (A * B) (y.ll (W.H A)) = W.feeF T B y := by
  simp_rw [feeF, cut_ll, (hy.regular _).fee_full_mul a]

end

/-! ## Family fee -/

variable {ι : Type*} [Fintype ι] {U : ι → W.G.Back.Cut}

section
omit [BackAPI]

theorem integral_expect {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ι → α → ℝ} (hg : ∀ i, Integrable (g i) μ) :
    ∫ t, 𝔼 i, g i t ∂μ = 𝔼 i, ∫ t, g i t ∂μ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hg i)]

theorem integrable_expect {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ι → α → ℝ} (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun t => 𝔼 i, g i t) μ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun i _ => hg i).div_const _

theorem Register.delta_nonneg (a : W.Register A) (ht : 0 < T)
    (h : ∀ i, W.Regular A (U i)) : 0 ≤ W.delta T A U :=
  Finset.expect_nonneg fun i _ => (h i).fee_nonneg a ht

theorem delta_const [Nonempty ι] (W : Coh) (T A X) :
    W.delta T A (fun _ : ι => X) = W.fee T A X :=
  Finset.expect_const Finset.univ_nonempty _

theorem Register.deltaF_nonneg [W.Metric] {x : ι → W.G.Back.NFlag}
    (a : W.Register A) (ht : 0 < T) (h : ∀ i, W.StepF A (x i)) :
    0 ≤ W.deltaF T A x :=
  Finset.expect_nonneg fun i _ => (h i).feeF_nonneg a ht

theorem deltaF_const [Nonempty ι] (W : Coh) [W.Metric] (T A x) :
    W.deltaF T A (fun _ : ι => x) = W.feeF T A x :=
  Finset.expect_const Finset.univ_nonempty _

end

variable [W.Metric] {x : ι → W.G.Back.NFlag}

theorem Neutral.integral_delta (a : W.Neutral A) (h : ∀ i, W.StepF A (x i)) (T) :
    ∫ t, W.delta T A (fun i => (x i).cut t) = W.deltaF T A x :=
  integral_expect fun i => (h i).fee_integrable a T

theorem Neutral.integrable_delta (a : W.Neutral A) (h : ∀ i, W.StepF A (x i)) (T) :
    Integrable (fun t => W.delta T A (fun i => (x i).cut t)) :=
  integrable_expect fun i => (h i).fee_integrable a T

end OAI.NumberTheory.BSD.RADCOM.Coh
