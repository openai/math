module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Saturate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Haar

/-!
# Density on +
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal

variable {x c : ℝ}

lemma tangent_bound {μ : Measure ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal (c/2) • volume ≤ zoom μ 0)
    (hx : 0 < x) (p : Spot μ x) : c/2 / x ≤ g μ x := by
  have t : Tendsto (fun r => c/2 / (x+r)) (𝓝[>] 0) (𝓝 (c/2 / x)) := by
    refine tendsto_const_nhds.div ?_ hx.ne'
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (show Continuous (x + ·) by fun_prop).tendsto (0:ℝ))
  refine le_of_tendsto_of_tendsto t p.lim ?_
  filter_upwards [p.finite, Ioo_mem_nhdsGT hx] with r hr rpos
  have rp := rpos.1
  have hm : 0 < x-r := sub_pos.mpr rpos.2
  have hp : 0 < x+r := by positivity
  have cmp := h (Icc (Real.log (x-r)) (Real.log (x+r)))
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc, zoom_Icc, zero_add, zero_add,
    Real.exp_log hm, Real.exp_log hp] at cmp
  rw [← ENNReal.ofReal_mul (by positivity)] at cmp
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    ((ENNReal.ofReal_le_iff_le_toReal hr.ne).mp cmp)
  have l := Real.log_le_sub_one_of_pos (div_pos hm hp)
  rw [Real.log_div hm.ne' hp.ne'] at l
  rw [show 2*r = x+r-(x-r) by ring, sub_div, div_self hp.ne']
  linarith

def w (x : ℝ) := 1 - Real.exp (-x)

lemma w_pos (hx : 0 < x) : 0 < w x := by simpa [w] using hx

lemma w_double : w x * (1 + Real.exp (-x)) = w (2*x) := by
  rw [w,w,two_mul, neg_add, Real.exp_add]; ring

lemma w_origin : Tendsto (fun x => w x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt w 1 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).neg.exp.const_sub 1)
  refine h.tendsto_slope.congr (fun x => ?_)
  simp [slope_def_field,w]

variable {M : Bool → Measure ℝ}

lemma plus_lower (hc : 0 ≤ c)
    (h : ENNReal.ofReal (c/2) • volume ≤ zoom (M false) 0)
    (f : Local (M false)) (b : Compose M) :
    ∀ᵐ x ∂volume, 0 < x → c * rate false x ≤ g (M false) x := by
  have regular (n : ℕ) : ∀ᵐ x ∂volume, Spot (M false) ((2^n)⁻¹ * x) :=
    (volume.quasiMeasurePreserving_smul (by positivity)).ae f.spot
  filter_upwards [ae_all_iff.mpr regular] with x p hx
  let y (n : ℕ) := (2^n)⁻¹ * x
  have pos n : 0 < y n := by unfold y; positivity
  have chain : Antitone (fun n => w (y n) * g (M false) (y n)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have e : y n = 2 * y (n+1) := by unfold y; rw [pow_succ]; field_simp
    have z : Spot (M false) (y n) := p n
    rw [e] at z ⊢
    rw [← w_double,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.double (p (n+1)) z) (w_pos (pos _)).le
  have lim : Tendsto y atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (pos n).ne'⟩
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 from one_lt_two)).inv_tendsto_atTop.mul_const x)
  rw [rate, idDensity_of_pos hx, ← mul_div_assoc, mul_one, ← div_div]
  change c/2 / w x ≤ _
  rw [div_le_iff₀' (w_pos hx), ← one_mul (c/2), show x = y 0 by simp [y]]
  refine le_of_tendsto ((w_origin.comp lim).mul_const _) (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (chain (Nat.zero_le n))
  rw [Function.comp_apply, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (tangent_bound hc h (pos n) (p n)) (w_pos (pos n)).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem Tint.plus (T : Tint P) :
    ∃ c, UnitPaid P c ∧ ∀ᵐ ω ∂P, Scaled T.clean false (T.μ ω false) (c ω) := by
  obtain ⟨c,hc,h⟩ := T.haar
  refine ⟨c,hc,T.fill hc ?_⟩
  filter_upwards [h,T.comp] with ω e b
  exact plus_lower (hc.nonneg ω) e (T.loc _ _) b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
