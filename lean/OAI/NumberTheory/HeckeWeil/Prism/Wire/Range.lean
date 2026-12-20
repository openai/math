module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Focus

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T Filter Topology Real MeasureTheory

variable {R : Type}
variable (v : Studio R)

variable [WidthRules]

lemma w_min (J) : J ≤ v.w J := by
  calc
    J ≤ |J| := le_abs_self J
    _ = width {0, hub J} := by simp [width_pair, hub]
    _ ≤ _ := width_mono (by simp [Finset.insert_subset_iff, v.zero_grid, v.hub_grid])

lemma w_limit : Tendsto v.w atTop atTop :=
  tendsto_atTop_mono v.w_min tendsto_id

lemma ratio : Tendsto (fun J => J / v.w J) atTop (𝓝 1) := by
  let C := ∑ a ∈ v.C, ‖a‖
  have hl : Tendsto (fun J => 1 - C / v.w J) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := 1) |>.sub (v.w_limit.const_div_atTop C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hj
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hj.trans_le (v.w_min J)), one_mul]
    refine (width_le_sum _).trans ?_
    unfold grid
    by_cases h : hub J ∈ v.C
    · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left hj.le
    · rw [Finset.sum_insert h]; simp [hub, abs_of_pos hj, C]
  · filter_upwards [eventually_gt_atTop 0] with J hj
    exact (div_le_one (hj.trans_le (v.w_min J))).mpr (v.w_min J)

omit [WidthRules] in
private lemma slope {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    rexp (y / w) * (x - y) ≤ w * (rexp (x / w) - rexp (y / w)) := by
  rw [← div_le_iff₀' hw, mul_div_assoc, sub_div]
  have := Real.add_one_le_exp (x / w - y / w)
  rw [Real.exp_sub, le_div_iff₀ (exp_pos _)] at this
  linarith

lemma slopes {f g : ℝ → ℝ} {x y s : ℝ}
    (hf : Tendsto (fun J => f J - J * s) atTop (𝓝 x))
    (hg : Tendsto (fun J => g J - J * s) atTop (𝓝 y)) :
    Tendsto (fun J => v.w J * (rexp (f J / v.w J) - rexp (g J / v.w J))) atTop
      (𝓝 (rexp s * (x - y))) := by
  have side {k : ℝ → ℝ} {z} (hk : Tendsto (fun J => k J - J * s) atTop (𝓝 z)) :
      Tendsto (fun J => rexp (k J / v.w J)) atTop (𝓝 (rexp s)) := by
    have h := (hk.div_atTop v.w_limit).add (v.ratio.mul_const s)
    rw [zero_add, one_mul] at h
    exact (h.congr (fun J => by ring)).rexp
  have mid : Tendsto (fun J => f J - g J) atTop (𝓝 (x - y)) := by simpa using hf.sub hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((side hg).mul mid) ((side hf).mul mid) ?_ ?_ <;>
    filter_upwards [v.w_limit.eventually (eventually_gt_atTop 0)] with J hj
  · exact slope hj _ _
  · linarith [slope hj (g J) (f J)]

variable [Nonempty R]

variable [KernelAPI]

/-- Comparison integrand. -/
def fieldTest (x y) := v.signal x v.B - v.signal y (-v.B)

/-- Comparison integral. -/
def readout (x y) :=
  rexp (v.Rlog + v.δ) * ∫ z in v.cut, v.fieldTest x y z ∂bose 0

lemma throw_limit [Finite R] (x y) :
    Tendsto (fun J =>
      v.w J * (v.throw x v.B v.toll J - v.throw y (-v.B) (-v.toll) J)) atTop
      (𝓝 (v.ν * (v.readout x y + 12 * rexp v.Rlog * v.W))) := by
  have ang z c l :
      Tendsto (fun J => v.amount z J (v.t J + c) + l - J * v.Rlog) atTop
        (𝓝 (v.d * (∫ a in v.cut, v.signal z c a ∂bose 0) + l)) :=
    ((v.amount_limit z c).add_const l).congr fun J => by ring
  unfold throw
  convert v.slopes (ang x v.B v.toll) (ang y (-v.B) (-v.toll)) using 2
  unfold readout toll fieldTest
  have e : v.ν * rexp (v.Rlog + v.δ) = v.d * rexp v.Rlog := by
    rw [← v.density, mul_assoc, ← exp_add]; ring_nf
  simp only [PL.sub_apply]
  rw [integral_sub (v.integrableOn_cut _) (v.integrableOn_cut _), mul_add,
     ← mul_assoc, e]
  ring

variable [Fintype R]
variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [Law.VolRules]
variable (P : Price Site T)

/-- Switch volume. -/
def V (x) := P.vol v.r (v.dial K x)

omit [Nonempty R] [KernelAPI] in
lemma catch_limit (x y) (k l) :
    Tendsto (fun J => v.w J * (v.catchUp P x k J - v.catchUp P y l J)) atTop
      (𝓝 (v.ν * (v.V P x + k - (v.V P y + l)))) := by
  have h z a :
      Tendsto (fun J => P.hubReal v.r (v.dial K z) J + (v.t J + a) - J * (-v.D))
        atTop (𝓝 (v.V P z + a)) := by
    refine ((hub_limit P v.r (v.full K z)).add_const _).congr fun J => ?_
    unfold t δ L d; ring
  exact v.slopes (h x k) (h y l)

lemma range [SaleAPI] [Price.ScoreRules] [MaskAPI]
    (pos : 0 < v.W) {x y} (hx : v.Covers x) (hy : v.Covers y) :
    v.V P x - v.V P y + 2 * (v.B - v.b) ≤ v.readout x y + 12 * rexp v.Rlog * v.W := by
  have lim := le_of_tendsto_of_tendsto (v.catch_limit P x y (v.B - v.b) (-v.B - -v.b))
    (v.throw_limit x y) ?_
  · have := (mul_le_mul_iff_right₀ v.ν_pos).mp lim; linarith
  · filter_upwards [v.equation P pos hx hy, v.w_limit.eventually (eventually_gt_atTop 0)]
      with J h hj using mul_le_mul_of_nonneg_left (h hj) hj.le

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
