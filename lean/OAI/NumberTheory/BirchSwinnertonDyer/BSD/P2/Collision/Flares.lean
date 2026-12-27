module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Sun
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Sphere
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Recover all coefficients from simultaneous splittings. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Polynomial Filter Topology Metric

namespace BSD.P2.Collision
namespace Flares

variable {h : ℝ} (hh : 8 ≤ h)
include hh

lemma near_exp : exp (-h) ≤ h⁻¹ / 2 := by
  rw [exp_neg,inv_eq_one_div]
  have t : 2*h ≤ exp h := by
    have he := add_one_le_exp (h/2)
    nth_rw 2 [show h = h/2+h/2 by ring]
    rw [exp_add]
    nlinarith
  field_simp
  linarith

lemma gain {n k l : ℕ} {x y : ℂ} (hx : ‖x‖ ≤ 1 + (h^5)⁻¹)
    (hxy : ‖y-x‖ ≤ exp (-h)) {g : ℂ[X]} (hdeg : g.natDegree ≤ n) (hy : Vanish g y l)
    {r : ℝ} (hg : ∀ i, ‖g.coeff i‖ ≤ exp r)
    (i : ℕ) (hi : i ≤ k) :
    ‖(taylor x g).coeff i‖ ≤
      exp (r + log (n+1) + 3*n/h + l*(-h + 1 + log h) + k*h) := by
  obtain ⟨q,hq⟩ := vanish_iff.mp hy
  have ev (z : ℂ) : ‖g.eval z‖ = ‖z-y‖ ^ l * ‖q.eval z‖ := by simp [hq]
  let c := log (n+1) + n*(3*h⁻¹)
  have e := near_exp hh
  have hb (z : ℂ) (hz : ‖z-y‖ ≤ h⁻¹) : ‖q.eval z‖ ≤ exp (c + r + l*log h) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := closedBall y h⁻¹)
      isBounded_closedBall q.differentiable.diffContOnCl ?_
      (subset_closure (mem_closedBall.mpr (by rwa [dist_eq_norm])))
    rw [frontier_closedBall y (by positivity)]
    intro z hz
    rw [mem_sphere,dist_eq_norm] at hz
    have h₅ : (h^5)⁻¹ ≤ h⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact le_self_pow₀ (by linarith) (by decide)
    have H := norm_eval_exp hdeg hg (u := 3*h⁻¹) (by positivity)
      (z := z) (by
        apply le_trans _ (add_one_le_exp _)
        linarith [show 0 < h⁻¹ by positivity,norm_le_norm_sub_add z y, norm_le_norm_sub_add y x])
    rw [ev,hz,← exp_add, inv_pow, inv_mul_le_iff₀ (by positivity)] at H
    refine H.trans ?_
    rw [exp_add (c+r),exp_nat_mul,exp_log (by positivity),mul_comm]
  have hm (z : ℂ) (hz : ‖z‖ = exp (-h)) :
      ‖(taylor x g).eval z‖ ≤ exp (l*(-h + 1) + (c + r + l*log h)) := by
    have hz' : ‖z+x-y‖ ≤ 2 * exp (-h) := by
      rw [show z+x-y = z-(y-x) by ring]
      exact (norm_sub_le ..).trans (by linarith)
    rw [taylor_eval,ev, exp_add,exp_nat_mul]
    refine mul_le_mul ?_ (hb _ (hz'.trans (by linarith))) (by positivity) (by positivity)
    gcongr
    exact hz'.trans (by rw [exp_add,mul_comm]; gcongr; linarith [add_one_le_exp 1])
  apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-h)) i)
  refine (cauchy (exp_pos _) hm i).trans ?_
  rw [← exp_nat_mul, ← exp_add,exp_le_exp]
  unfold c
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (show 0 ≤ h by positivity)]

lemma flare {n k l : ℕ} {x y ζ : ℂ}
    (hx : ‖x‖ ≤ 1 + (h^5)⁻¹) (hxy : ‖y-x‖ ≤ exp (-h)) (hζ : ‖ζ-x‖ ≤ (h^5)⁻¹)
    {f g : ℂ[X]} (hdeg : f.natDegree ≤ n) (hdg : g.natDegree ≤ n)
    (hfx : Vanish (f-g) x k) (hy : Vanish g y l)
    {r : ℝ} (hg : ∀ i, ‖g.coeff i‖ ≤ exp r)
    (hf : ∀ i, ‖f.coeff i‖ ≤ ‖f.eval ζ‖)
    (small : 2 * log (n+1) + 2*n*(h^4)⁻¹ < k*log h) :
    ‖f.eval ζ‖ ≤ exp (r + 2 * log (n+1) + 3*n/h + l*(-h + 1 + log h) + k*h) := by
  let M := ‖f.eval ζ‖
  let A := r + log (n+1) + 3*n/h + l*(-h + 1 + log h) + k*h
  let B := log (n+1) + n*(2*(h^4)⁻¹)
  have hM : 0 ≤ M := norm_nonneg _
  have hb (z : ℂ) (hz : ‖z‖ = (h^4)⁻¹) :
      ‖(taylor x f).eval z‖ ≤ exp B * M := by
    rw [taylor_eval]
    apply norm_eval_exp hdeg hf (by positivity)
    apply (norm_add_le ..).trans
    apply le_trans _ (add_one_le_exp _)
    have : (h^5)⁻¹ ≤ (h^4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      gcongr <;> linarith
    linarith
  have hi (i : ℕ) : ‖(taylor x f).coeff i‖ * ‖ζ-x‖ ^ i ≤
      max (exp A) (exp (B-k*log h)*M) := by
    rcases lt_or_ge i k with hi|hi
    · apply le_max_of_le_left
      rw [Vanish,map_sub,X_pow_dvd_iff] at hfx
      have := hfx i hi
      rw [coeff_sub,sub_eq_zero] at this
      rw [this]
      apply le_trans _ (gain hh hx hxy hdg hy hg i hi.le)
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (by positivity)
      exact hζ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    · apply le_max_of_le_right
      rw [exp_sub,exp_nat_mul,exp_log (by positivity),div_mul_eq_mul_div,
        le_div_iff₀ (by positivity),mul_assoc]
      apply le_trans _ (cauchy (by positivity) hb i)
      gcongr
      calc
        _ ≤ ((h^5)⁻¹)^i * h^i := by gcongr; linarith
        _ = _ := by rw [← mul_pow]; congr 1; field_simp
  have ht := norm_eval_deg (by simpa using hdeg) (fun i (_ : i ≤ n) => hi i)
  rw [taylor_eval,sub_add_cancel,mul_max_of_nonneg _ _ (by positivity)] at ht
  rcases le_max_iff.mp ht with hlo|hhi
  · refine hlo.trans ?_
    convert le_refl (exp (log (n+1) + A)) using 1
    · rw [exp_add _ A,exp_log (by positivity)]
    · congr 1; unfold A; ring
  · rcases hM.eq_or_lt with h0|pos
    · exact h0.ge.trans (by positivity)
    rw [← mul_assoc] at hhi
    have hh : (n+1 : ℝ) * exp (B-k*log h) < 1 := by
      nth_rw 1 [← exp_log (show (0:ℝ) < n+1 by positivity)]
      rw [← exp_add,exp_lt_one_iff]
      unfold B
      linarith only [small]
    exact False.elim (not_lt_of_ge hhi (mul_lt_of_lt_one_left pos hh))

end Flares

variable {F : Level} (v : IPlace F)
variable {a : ℝ} (ha : 0 < a) {B ε : ℝ} (hε : 0 < ε)
include ha

public lemma tiny_degree_log {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∀ᶠ K : ℕ in atTop, 2 * log (K*a+1) + c < K*δ := by
  have k : Tendsto (fun K : ℕ => (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t : Tendsto (fun K : ℕ => (K:ℝ)*a+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (k.atTop_mul_const ha)
  let h := ((((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t).mul
    ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop k))).const_mul 2).add
    ((tendsto_const_nhds (x := c)).div_atTop k))
  simp only [id_eq,zero_mul,mul_zero,add_zero,Function.comp_def] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds hδ)] with K hK h
  rw [show a + 1 / K = (K*a+1)/(K:ℝ) by field_simp,
    ← mul_div_assoc,div_mul_cancel₀ _ (by positivity),← mul_div_assoc,← add_div] at h
  exact (div_lt_iff₀' (by positivity)).mp h

lemma tail_param :
    ∀ᶠ h : ℝ in atTop, ∀ᶠ K : ℕ in atTop,
      2 * log (K*a+1) + 2*(K*a)*(h^4)⁻¹ < ⌊K*(h^2)⁻¹⌋₊*log h := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_gt_atTop (2*a))] with h hh hlog
  have hδ : 0 < (h^2)⁻¹ * log h - 2*a*(h^4)⁻¹ := by
    field_simp
    nlinarith [one_le_pow₀ (n := 2) hh.le]
  filter_upwards [tiny_degree_log ha hδ (log h)] with K hk
  linarith only [hk,mul_lt_mul_of_pos_right
    (Nat.lt_floor_add_one ((K:ℝ)*(h^2)⁻¹)) (log_pos hh)]

include hε

lemma gain_param :
    ∀ᶠ h : ℝ in atTop, ∀ᶠ K : ℕ in atTop, ∀ d ∈ Set.Icc (0:ℝ) B,
      2 * log (K*a+1) + 3*(K*a)/h +
        ⌊K*((d+ε/2)/h)⌋₊ * (-h + 1 + log h) + ⌊K*(h^2)⁻¹⌋₊ * h ≤ -(K*d) := by
  have f (x : ℝ) : Tendsto (fun h : ℝ => x/h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have t := (f (3*a+1)).add (((f 1).add
    isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (B+ε/2))
  simp only [add_zero,mul_zero,id_eq,← add_div] at t
  filter_upwards [eventually_gt_atTop 1,t.eventually (gt_mem_nhds
    (by positivity : 0 < ε/4))] with h hh ht
  filter_upwards [tiny_degree_log ha (by positivity : 0 < ε/4) h]
    with K hk d hd
  have hs : ⌊K*((d+ε/2)/h)⌋₊ * (1 + log h) ≤ K*((B+ε/2)*((1+log h)/h)) := by
    have := log_pos hh
    have := hd.1
    calc
      _ ≤ K*((d+ε/2)/h) * (1 + log h) := by gcongr; exact Nat.floor_le (by positivity)
      _ = K*((d+ε/2)*((1+log h)/h)) := by ring
      _ ≤ _ := by gcongr; exact hd.2
  have hu := mul_lt_mul_of_pos_right
    (Nat.lt_floor_add_one ((K:ℝ)*((d+ε/2)/h))) (show 0 < h by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)] at hu
  have he : (⌊K*(h^2)⁻¹⌋₊ : ℝ) * h ≤ K/h := by
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
    field_simp
    exact le_rfl
  have hx := mul_le_mul_of_nonneg_left ht.le (show (0:ℝ) ≤ K by positivity)
  linear_combination hu+hk+hs+he+hx

public lemma local_recover :
    ∀ᶠ h : ℝ in atTop, ∀ᶠ K : ℕ in atTop,
      ∀ (n : ℕ) (d : ℝ), (n:ℝ) = K*a → d ∈ Set.Icc (0:ℝ) B →
      ∀ s, Mesh v h s → ∀ (f : F[X]), f.natDegree ≤ n →
      ∀ w : ℝ,
        (∀ c ∈ s, ∃ g, Shape n ⌊K*(h^2)⁻¹⌋₊ ⌊K*((d+ε/2)/h)⌋₊ c.x c.y f g ∧
          ∀ i, (ag F v).av (g.coeff i) ≤ exp (K*w)) →
        ∀ i, (ag F v).av (f.coeff i) ≤ exp (K*(w-d)) := by
  filter_upwards [eventually_ge_atTop 8,tail_param ha,gain_param ha (B := B) hε] with h hh ht hp
  filter_upwards [ht,hp] with K ht hp n d hn hd s hm f hf w hsplit i
  let e := embed F v
  obtain ⟨ζ,hζ,hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1,by simp⟩
    ((f.map e).continuous.norm.continuousOn)
  obtain ⟨c,hc,hx⟩ := hm.net ζ (by simpa using hζ)
  have o := hm.outline c hc
  have hw := o.x_win.2
  have hn' := o.near hh
  rw [arch_norm] at hw hn'
  rw [map_sub] at hn'
  obtain ⟨g,⟨hgd,hfx,hy⟩,hg⟩ := hsplit c hc
  have coeff (i) : ‖(f.map e).coeff i‖ ≤ ‖(f.map e).eval ζ‖ := by
    simpa only [one_pow,mul_one] using cauchy (f := f.map e) one_pos
      (fun z hz => hmax (show z ∈ _ from by simpa)) i
  have fx := (vanish_map_iff e).mpr hfx
  rw [Polynomial.map_sub] at fx
  rw [← hn] at ht hp
  have E (j) : ‖(g.map e).coeff j‖ ≤ exp (K*w) := by simpa [arch_norm,e] using hg j
  have hi := (coeff i).trans (Flares.flare hh hw hn' hx
    (natDegree_map_le.trans hf) (natDegree_map_le.trans hgd)
    fx ((vanish_map_iff e).mpr hy) E coeff ht)
  rw [coeff_map] at hi
  rw [arch_norm]
  exact hi.trans (exp_le_exp.mpr (by linear_combination hp d hd))

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
