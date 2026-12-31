module

public import OAI.NumberTheory.Langlands.FuelShift
public import OAI.NumberTheory.Langlands.FuelPerturb
public import OAI.NumberTheory.Langlands.FuelPi
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! Scalar fuel calculus for directions of finite energy. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology

/-- Removing quadratic slack by convexity along rays. -/
lemma remove_slack (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ x, 0 < x → f 0 + x*s + x^2*c ≤ f x)
    (hseg : ∀ x, 0 < x → ∀ b ∈ Set.Ioo (0:ℝ) 1,
      f (b*x) ≤ (1-b) * f 0 + b * f x) :
    ∀ x, 0 < x → f 0 + x*s ≤ f x := by
  intro x hx
  have ht : Tendsto (fun b : ℝ => f 0 + x*s + b*(x^2*c)) (𝓝[>] 0)
      (𝓝 (f 0 + x*s)) := by
    have h0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.mul_const (x^2*c)).const_add (f 0 + x*s)
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
  apply (mul_le_mul_iff_right₀ hb.1).mp
  linear_combination h (b*x) (mul_pos hb.1 hx) + hseg x hx b hb

variable {L : Type*} [CompleteLattice L] [Ranked L]

structure Warm (p : L → Prop) (d : L → ℝ) : Prop where
  raw : GoodRaw p d
  finite : fuel p d ≠ ∞

variable [CutOK L] {p : L → Prop} {d f : L → ℝ} {a b : ℝ}

lemma real_fuel_smul (hd : IsRaw p d) (ha : 0 ≤ a) :
    (fuel p (a • d)).toReal = a^2 * (fuel p d).toReal := by
  change (fuel p (fun x => a * d x)).toReal = _
  rw [hd.fuel_mul ha, ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha]

namespace Warm

omit [CutOK L] in
lemma base (h : Warm p d) : IsRaw p d := h.raw.toIsRaw

lemma add (hd : Warm p d) (hf : Warm p f) : Warm p (d + f) where
  raw := hd.raw.add hf.raw
  finite := (hd.base.fuel_add_lt_top hf.base
    (lt_top_iff_ne_top.mpr hd.finite) (lt_top_iff_ne_top.mpr hf.finite)).ne

lemma smul (hd : Warm p d) (ha : 0 ≤ a) : Warm p (a • d) where
  raw := hd.raw.mul ha
  finite := by
    change fuel p (fun x => a * d x) ≠ ∞
    rw [hd.base.fuel_mul ha]
    exact ENNReal.mul_ne_top (by finiteness) hd.finite

lemma zero (hd : Warm p d) : Warm p 0 := by simpa using hd.smul (a:=0) le_rfl

lemma convex (hd : Warm p d) (hf : Warm p f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (fuel p (a • d + b • f)).toReal ≤
      a * (fuel p d).toReal + b * (fuel p f).toReal := by
  have h1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=a)) hd.finite
  have h2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=b)) hf.finite
  have h := ENNReal.toReal_mono (by finiteness)
    (hd.base.fuel_convex hf.base ha hb hab)
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h

lemma seg (hd : Warm p d) (hf : Warm p f)
    {x : ℝ} (hx : 0 ≤ x) {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    (fuel p (d + (b*x) • f)).toReal ≤
      (1-b)*(fuel p d).toReal + b*(fuel p (d + x • f)).toReal := by
  rw [show d + (b*x) • f = (1-b) • d + b • (d + x • f) by module]
  exact hd.convex (hd.add (hf.smul hx)) (sub_nonneg.mpr hb.2.le)
    hb.1.le (sub_add_cancel ..)

lemma shift (hd : Warm p d) (s : ℝ) : Warm p (fun x => d x + s * rk x) where
  raw := hd.raw.shift s
  finite := by
    have h : (fuel p (fun x => d x + s*rk x) : EReal) ≠ ⊤ := by
      rw [hd.base.fuel_shift]
      exact EReal.add_ne_top (by simpa using hd.finite) (by apply EReal.coe_ne_top)
    simpa using h

lemma real_shift (hd : Warm p d) (s : ℝ) :
    (fuel p (fun x => d x + s*rk x)).toReal =
      (fuel p d).toReal + (2*s*d ⊤ + s^2 * rk (⊤:L)) := by
  rw [←EReal.toReal_coe_ennreal, hd.base.fuel_shift,
    EReal.toReal_add (by simpa using hd.finite) (by simp)
      (by apply EReal.coe_ne_top) (by apply EReal.coe_ne_bot),
    EReal.toReal_coe_ennreal, EReal.toReal_coe]

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)] [∀ i, CutOK (M i)]
  {q : ∀ i, M i → Prop} {g : ∀ i, M i → ℝ}

lemma pi (h : ∀ i, Warm (q i) (g i)) :
    Warm (fun x : ∀ i, M i => ∀ i, q i (x i)) (fun x => ∑ i, g i (x i)) where
  raw := GoodRaw.pi (fun i => (h i).raw)
  finite := by
    rw [fuel_pi (fun i => (h i).base)]
    exact ENNReal.sum_ne_top.mpr (fun i _ => (h i).finite)

lemma real_pi (h : ∀ i, Warm (q i) (g i)) :
    (fuel (fun x : ∀ i, M i => ∀ i, q i (x i)) (fun x => ∑ i, g i (x i))).toReal =
      ∑ i, (fuel (q i) (g i)).toReal := by
  rw [fuel_pi (fun i => (h i).base), ENNReal.toReal_sum (fun i _ => (h i).finite)]

lemma liminf_ray (hd : IsRaw p d) (hf : IsRaw p f) :
    fuel p d ≤ liminf (fun t : ℝ => fuel p (d + t • f)) (𝓝[>] 0) := by
  apply fuel_le_liminf_pointwise_eventually hd
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hd.add (hf.mul ht.le)
  · intro x _
    change Tendsto (fun t => d x + t * f x) _ _
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).mul_const (f x)).const_add (d x)

lemma ray (hd : Warm p d) (hf : Warm p f) :
    Tendsto (fun t : ℝ => (fuel p (d + t • f)).toReal) (𝓝[>] 0)
      (𝓝 (fuel p d).toReal) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with h|h
    · exact Eventually.of_forall fun _ => h.trans_le ENNReal.toReal_nonneg
    have hb' := (ENNReal.ofReal_lt_iff_lt_toReal h hd.finite).mpr hb
    have he := eventually_lt_of_lt_liminf
      (hb'.trans_le (liminf_ray hd.base hf.base))
    filter_upwards [he,self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    exact (ENNReal.ofReal_lt_iff_lt_toReal h (hd.add (hf.smul ht0.le)).finite).mp ht
  · intro b hb
    have ht : Tendsto (fun t : ℝ => (1-t)*(fuel p d).toReal +
        t*(fuel p (d + (1:ℝ) • f)).toReal) (𝓝[>] 0) (𝓝 (fuel p d).toReal) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have h0 := tendsto_id (x:=𝓝 (0:ℝ))
      simpa using ((h0.const_sub 1).mul_const (fuel p d).toReal).add
        (h0.mul_const (fuel p (d + (1:ℝ) • f)).toReal)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, ht.eventually (gt_mem_nhds hb)] with t ht hb
    simpa using (hd.seg hf zero_le_one ht).trans_lt hb

lemma finite_of_ray (hd : IsRaw p d) (hf : IsRaw p f)
    {g : ℝ → ℝ} {c : ℝ} (ht : Tendsto g (𝓝[>] 0) (𝓝 c))
    (hle : ∀ᶠ t in 𝓝[>] (0:ℝ), fuel p (d + t • f) ≠ ∞ ∧
      (fuel p (d + t • f)).toReal ≤ g t) :
    fuel p d ≠ ∞ := by
  intro h
  have h0 := liminf_ray hd hf
  rw [h] at h0
  let b := |c|+1
  have hb : 0 ≤ b := by unfold b; positivity
  have he := eventually_lt_of_lt_liminf (lt_of_lt_of_le
    (show ENNReal.ofReal b < ∞ from ENNReal.ofReal_lt_top) h0)
  have hc : c < b := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  obtain ⟨t,⟨hf,hle⟩,he, ht⟩ :=
    (hle.and (he.and (ht.eventually (gt_mem_nhds hc)))).exists
  exact lt_asymm ((ENNReal.ofReal_lt_iff_lt_toReal hb hf).mp he)
    (lt_of_le_of_lt hle ht)
