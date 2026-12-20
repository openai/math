module

public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Topology

/-- Parameters shared across samples. -/
structure Desk where
  /-- minus velocity of valuation along the ray -/
  m : ℝ
  /-- price against origin, per unit time (separation parameter J) -/
  f : ℝ → ℝ
  /-- speed -/
  v : ℝ
  /-- valuation of the target -/
  a : ℝ
  /-- conversion cost -/
  B : ℝ
  /-- uniform error constants -/
  K : ℝ

/-- Second moment coefficient in the exponential expansion. -/
def jet (H q μ : ℝ) := H ^ 2 * (Real.exp (q / H) - 1 - μ / H)

namespace Desk

variable (d : Desk)

/-- Regularity at origin, deduced as soon as we have one sample. -/
structure Regular : Prop where
  lower : ∀ {J}, 0 < J → d.m ≤ d.f J
  upper : ∃ C, ∀ᶠ J in atTop, jet J (d.f J) d.m ≤ C

def corrected (g : ℝ → ℝ → ℝ) (J L : ℝ) :=
  J * (g J L - d.a) + d.m * d.a

/-- Error in lower bound for corrected. Vanishes uniformly. -/
def error (J L : ℝ) :=
  d.K / L + (d.f J - d.m + (2 * d.B + d.K / (L * J)) / L) * (d.a + d.B)

/-- Crude upper bound from midpoint split. -/
def crude (J : ℝ) :=
  J * (d.f (J/2) - d.m) + d.K + d.m * d.a

structure Reads (g : ℝ → ℝ → ℝ) (b : ℝ) : Prop where
  regular : d.Regular
  bound : |b| ≤ d.v * d.B
  lower : ∀ {J L}, 0 < J → 0 < L → b ≤ d.corrected g J L + d.error J L
  upper : ∀ {J L}, 0 < J → 1 ≤ L → d.corrected g J L ≤ d.crude J
  pointwise :
    Tendsto (Function.uncurry (d.corrected g)) (atTop ×ˢ atTop) (𝓝 b)

/-- Price q at target: price against origin plus adjusted price g. -/
def q (g : ℝ → ℝ → ℝ) (J L : ℝ) := L * d.f J + g J L

/-- Inequalities after taking metric estimates as inputs. -/
structure Single (g : ℝ → ℝ → ℝ) (b : ℝ) : Prop where
  regular : d.Regular
  bound : |b| ≤ d.v * d.B
  lower : ∀ {J L}, 0 < J → 0 < L → b ≤ d.corrected g J L + d.error J L
  antitone : ∀ {J L L'}, 0 < J → 0 < L → L ≤ L' → g J L' ≤ g J L
  coarse : ∀ {J}, 0 < J → d.q g J 1 ≤ d.f (J/2) + d.a + d.K / J
  second : ∃ C, ∀ L, 0 < L → ∀ᶠ J in atTop,
    jet (L*J) (d.q g J L) (L*d.m + d.a) - jet (L*J) (L*d.f J) (L*d.m) ≤ L*b + C

variable {d} {g : ℝ → ℝ → ℝ} {b : ℝ}

namespace Regular

private lemma le_exp (d : Desk) {J : ℝ} (hJ : 0 < J) :
    d.f J ≤ J * (Real.exp (d.f J / J) - 1) := by
  cash [Real.add_one_le_exp (d.f J / J)]

lemma eventually_upper (h : d.Regular) :
    ∃ C, ∀ᶠ J in atTop, J * (Real.exp (d.f J / J) - 1) ≤ d.m + C / J := by
  obtain ⟨C, hC⟩ := h.upper
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with J hj hJ
  rw [← sub_le_iff_le_add', le_div_iff₀ hJ]
  refine Eq.trans_le ?_ hj
  unfold jet
  field_simp

lemma tendsto_scaled (h : d.Regular) :
    Tendsto (fun J => J * (Real.exp (d.f J / J) - 1)) atTop (𝓝 d.m) := by
  obtain ⟨C, hC⟩ := h.eventually_upper
  have hi := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_id).const_add d.m
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi _ hC
  exact (eventually_gt_atTop 0).mono fun _ hj => (h.lower hj).trans (le_exp d hj)

lemma tendsto_f (h : d.Regular) :
    Tendsto d.f atTop (𝓝 d.m) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tendsto_scaled
    ((eventually_gt_atTop 0).mono fun _ => h.lower)
    ((eventually_gt_atTop 0).mono fun _ => le_exp d)

lemma tendsto_exp (h : d.Regular) :
    Tendsto (fun J => Real.exp (d.f J / J)) atTop (𝓝 1) := by
  simpa only [Real.exp_zero] using! (h.tendsto_f.div_atTop tendsto_id).rexp

lemma tendsto_error (h : d.Regular) :
    Tendsto (Function.uncurry d.error) (atTop ×ˢ atTop) (𝓝 0) := by
  have tJ : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_fst
  have tL : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have t := tendsto_const_nhds (x := d.K) |>.div_atTop (tL.atTop_mul_atTop₀ tJ)
  simpa only [sub_self, add_zero, zero_mul] using!
    (tendsto_const_nhds (x := d.K) |>.div_atTop tL).add
      ((((h.tendsto_f.comp tJ).sub_const d.m).add
        ((t.const_add (2*d.B)).div_atTop tL)).mul_const (d.a + d.B))

lemma crude_le (h : d.Regular) : ∃ C, ∀ᶠ J in atTop, d.crude J ≤ C := by
  obtain ⟨C, hC⟩ := h.eventually_upper
  refine ⟨2 * C + d.K + d.m * d.a, ?_⟩
  have t : Tendsto (fun J : ℝ => J/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [t.eventually hC, eventually_gt_atTop 0] with J hj hJ
  have hi := (le_exp d (show 0 < J/2 by positivity)).trans hj
  cash only [hi, hJ] unfold [crude]

/-- Eventual bound uniform over all samples. -/
lemma eventually_bound (h : d.Regular) :
    ∃ C, ∀ᶠ p in atTop ×ˢ atTop, ∀ g b, d.Reads g b → |d.corrected g p.1 p.2| ≤ C := by
  obtain ⟨C, hC⟩ := h.crude_le
  refine ⟨max C (d.v * d.B + 1), ?_⟩
  filter_upwards [h.tendsto_error.eventually (ge_mem_nhds zero_lt_one),
    tendsto_fst.eventually hC, tendsto_fst.eventually (eventually_gt_atTop 0),
    tendsto_snd.eventually (eventually_ge_atTop 1)] with p he hc hJ hL g b r
  change d.error p.1 p.2 ≤ 1 at he
  cash only [he, (r.upper hJ hL).trans hc, r.lower hJ (zero_lt_one.trans_le hL), r.bound]

end Regular

namespace Single

lemma crude_bound (h : d.Single g b) {J L : ℝ} (hJ : 0 < J) (hL : 1 ≤ L) :
    d.corrected g J L ≤ d.crude J := by
  cash only [hJ, h.coarse hJ, h.antitone hJ zero_lt_one hL, h.regular.lower hJ]
    unfold [q, corrected, crude]

private lemma jet_sub_ge (q₁ q₀ μ₁ μ₀ : ℝ) {H : ℝ} (hH : 0 < H) :
    H * (Real.exp (q₀/H) * (q₁ - q₀) - (μ₁ - μ₀)) ≤ jet H q₁ μ₁ - jet H q₀ μ₀ := by
  have h := Real.add_one_le_exp (q₁/H - q₀/H)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  unfold jet
  field_simp at h ⊢
  cash

private lemma estimate {J L C : ℝ} (hJ : 0 < J) (hL : 0 < L)
    (h : jet (L*J) (d.q g J L) (L*d.m + d.a) - jet (L*J) (L*d.f J) (L*d.m) ≤ L*b + C) :
    d.corrected g J L ≤
      (b + C/L - (J * (Real.exp (d.f J/J) - 1))*d.a) / Real.exp (d.f J/J) + d.m*d.a := by
  have h := (jet_sub_ge _ _ _ _ (mul_pos hL hJ)).trans h
  rw [mul_div_mul_left _ _ hL.ne', q, add_sub_cancel_left, add_sub_cancel_left] at h
  rw [corrected, add_le_add_iff_right, le_div_iff₀ (Real.exp_pos _)]
  field_simp
  cash

lemma tendsto (h : d.Single g b) :
    Tendsto (Function.uncurry (d.corrected g)) (atTop ×ˢ atTop) (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [h.regular.tendsto_error.eventually
        (eventually_lt_nhds (sub_pos.mpr hc)),
      tendsto_fst.eventually (eventually_gt_atTop 0),
      tendsto_snd.eventually (eventually_gt_atTop 0)] with p he hJ hL
    exact lt_of_add_lt_add_right ((lt_sub_iff_add_lt'.mp he).trans_le (h.lower hJ hL))
  · intro c hc
    obtain ⟨C, hC⟩ := h.second
    have ht := ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).const_add b
    rw [add_zero] at ht
    obtain ⟨L, hLc, hL⟩ := ((ht.eventually (eventually_lt_nhds hc)).and
      (eventually_gt_atTop 0)).exists
    have ht := (((h.regular.tendsto_scaled.mul_const d.a).const_sub (b+C/L)).div
      h.regular.tendsto_exp one_ne_zero).add_const (d.m*d.a)
    rw [div_one, sub_add_cancel] at ht
    filter_upwards [tendsto_fst.eventually (hC L hL),
      tendsto_fst.eventually (ht.eventually (eventually_lt_nhds hLc)),
      tendsto_fst.eventually (eventually_gt_atTop 0),
      tendsto_snd.eventually (eventually_ge_atTop L)] with p hs he hJ hL'
    apply lt_of_le_of_lt _ ((estimate hJ hL hs).trans_lt he)
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub
      (h.antitone hJ hL hL') le_rfl) hJ.le) le_rfl

theorem reads (h : d.Single g b) : d.Reads g b :=
  ⟨h.regular, h.bound, h.lower, h.crude_bound, h.tendsto⟩

end Single
end Desk
end OAI.NumberTheory.BSD.C02.Transfer
