module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Stage
public import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors

/-!
# Controlling the displacement of t
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands RingTheory.Langlands

open FF FF.B Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma decay : Tendsto (fun h : ℕ ↦ ((p : ℝ)^h)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (pone p))

private lemma fast_decay :
    Tendsto (fun h : ℕ ↦ ((p : ℝ) ^ (p ^ h : ℕ))⁻¹) atTop (𝓝 0) :=
  decay.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)

lemma E_eps (n : ℕ) : E p n ^ p ^ n = eps p (Cp p) := by rw [eps_cp, E_pow_eps]

lemma Twist.Small.near {ψ : Twist p} {h} (hψ : ψ.Small h)
    (n k : ℕ) (le : n+k ≤ h) :
    ‖ψ.f (E p n) - E p n‖ ≤ ((p : ℝ) ^ (p ^ k : ℕ))⁻¹ := by
  have hpos := ppos p
  refine le_of_pow_le_pow_left₀ (pow_pos hp.out.pos n).ne' (by positivity) ?_
  rw [← norm_pow, sub_pow_char_pow, ← map_pow, E_eps, inv_pow, ← pow_mul,
    mul_comm (p^k), ← pow_add]
  exact le_trans hψ (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (pone p).le (Nat.pow_le_pow_right hp.out.pos le)))

variable [Theory]

lemma eventually_Y (I : Region) [Good I] (n : ℕ)
    {s : Set (A p I)} (hs : s ∈ 𝓝 (Y p I n)) :
    ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h → ψ.map I (Y p I n) ∈ s := by
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_te p I).tendsto (E p n)).eventually hs)
  obtain ⟨k, hk⟩ := (fast_decay (p := p) |>.eventually (gt_mem_nhds hd)).exists
  filter_upwards [eventually_ge_atTop (n+k)] with h le ψ hψ
  rw [show ψ.map I (Y p I n) = te p I (ψ.f (E p n)) from map_teich _ (vac I)]
  exact hδ (by rw [dist_eq_norm]; exact (hψ.near n k le).trans_lt hk)

lemma delta_bound (I : Region) [Good I] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h →
      ‖ψ.delta I‖ ≤ C * ((p : ℝ) ^ h)⁻¹ := by
  have ht : Tendsto (fun x : Flat p ↦ ‖logTeich p I x‖) (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_logTeich (p := p) (I := I) (x := (1 : Flat p))
      (by simp)).tendsto.norm
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨k, hk⟩ := (fast_decay (p := p) |>.eventually
    (gt_mem_nhds (lt_min hd zero_lt_one))).exists
  have hp' := ppos p
  refine ⟨p^k, pow_pos hp' _, ?_⟩
  filter_upwards [eventually_ge_atTop k] with h le ψ hψ
  let n := h-k
  have hn : n + k = h := Nat.sub_add_cancel le
  let r := ψ.f (E p n) / E p n
  have ne : E p n ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_E])
  have hr : ‖r - 1‖ < min δ 1 := by
    rw [show r-1 = _ from div_sub_one ne, norm_div, norm_E, div_one]
    exact (hψ.near n k hn.le).trans_lt hk
  have small : ‖logTeich p I r‖ ≤ 1 := hδ (by rw [dist_eq_norm]; exact (lt_min_iff.mp hr).1)
  have near := (lt_min_iff.mp hr).2
  have e : ψ.f (eps p (Cp p)) = r ^ (p^n) * eps p (Cp p) := by
    rw [← E_eps n, map_pow, ← mul_pow, div_mul_cancel₀ _ ne]
  rw [Twist.delta, ← logTeich_eps, Twist.map, map_logTeich eps_near, e,
    logTeich_mul (norm_pow_sub_one_lt_one near _) eps_near, add_sub_cancel_right,
    logTeich_pow near, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul,
    Nat.cast_pow, norm_pow, Padic.norm_p]
  refine (mul_le_of_le_one_right (by positivity) small).trans ?_
  rw [← hn, pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    inv_pow]

theorem boundary [Theta] [Divisors] (b : Band p) : Boundary b where
  unit := by
    refine isUnit_t Region.full_Icc (fun i h ↦ ?_)
    have e := Region.mem_circle.mp h
    have mono : Monotone (fun i : ℤ ↦ (p : ℝ)^i) := zpow_right_mono₀ (pone p).le
    by_cases hi : 0 ≤ i
    · have := mono hi
      beta_reduce at this
      rw [zpow_zero, e] at this
      exact b.lt.not_ge this
    · have := mono (show i ≤ -1 by omega)
      beta_reduce at this
      rw [e, zpow_neg, zpow_one, ← one_div, le_div_iff₀ (ppos p)] at this
      exact b.gt.not_ge this
  bound := by
    obtain ⟨C, hc, hC⟩ := delta_bound (p := p) b.I
    obtain ⟨D, -, hD⟩ := delta_bound (p := p) b.J
    let r := ‖Ring.inverse (t p (Cp p) b.J)‖
    refine ⟨max C (D*r), lt_max_of_lt_left hc, ?_⟩
    filter_upwards [hC, hD] with h hi hj ψ hψ
    have hp' := ppos p
    have hh : 0 ≤ ((p : ℝ)^h)⁻¹ := by positivity
    refine ⟨(hi ψ hψ).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hh),
      (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (hj ψ hψ) (norm_nonneg _)).trans ?_)⟩
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hh

lemma Boundary.eventually {b : Band p} (hb : Boundary b) {s : Set b.S}
    (hs : s ∈ 𝓝 0) :
    ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h → ψ.z b ∈ s := by
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨C, -, hC⟩ := hb.bound
  have ht := decay (p := p) |>.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hC, ht.eventually (gt_mem_nhds hd)] with h hh hlt ψ hψ
  apply hδ
  rw [Metric.mem_ball, dist_zero_right]
  exact (hh ψ hψ).2.trans_lt hlt

variable (p) (I : Region) [Good I] (n : ℕ)

def y : stage p I n := ⟨Y p I n, Y_mem ..⟩

def ti : stage p I n := ⟨Ring.inverse (T p I n), Ti_mem ..⟩

/-- The copy of t on the stage. -/
def τ : stage p I n := ((p^n : ℕ) : ℚ_[p]) • pLog (y p I n)

lemma stage_top (S : Subalgebra ℚ_[p] (stage p I n))
    (hc : IsClosed (S : Set (stage p I n))) (hy : y p I n ∈ S) (hi : ti p I n ∈ S)
    (x : stage p I n) : x ∈ S := by
  let f := (stage p I n).val
  have closed : IsClosedMap f := (stage_closed ..).isClosedEmbedding_subtypeVal.isClosedMap
  have h : stage p I n ≤ S.map f :=
    stage_le _ (closed _ hc)
      ⟨_, S.sub_mem hy S.one_mem, rfl⟩ ⟨_, hi, rfl⟩
  obtain ⟨x', hx, e⟩ := h x.property
  exact (show x' = x from Subtype.ext e) ▸ hx

namespace High
variable {p I n} [Estimates] (h : High p I n)
include h

lemma near_y : ‖y p I n - 1‖ < 1 := h.norm_T

lemma val_τ : (τ p I n).val = t p (Cp p) I := by
  change (stage ..).val (τ ..) = _
  rw [τ, map_smul, Nat.cast_smul_eq_nsmul,
    map_pLog p _ continuous_subtype_val h.near_y]
  rw [← logTeich_eps, ← E_eps n, logTeich_pow (show ‖E p n - 1‖ < 1 from wt_lt _ _),
    nsmul_eq_mul]
  rfl

lemma ti_rel : (y p I n - 1) * ti p I n = 1 :=
  Subtype.ext (Ring.mul_inverse_cancel _ h.unit)

lemma y_ext {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S] [Algebra ℚ_[p] S]
    {f g : (stage p I n) →ₐ[ℚ_[p]] S} (hf : Continuous f) (hg : Continuous g)
    (hy : f (y p I n) = g (y p I n)) (x) : f x = g x := by
  refine stage_top p I n (f.equalizer g) (isClosed_eq hf hg) hy ?_ x
  change f _ = g _
  have hti (a : (stage p I n) →ₐ[ℚ_[p]] S) : Ring.inverse (a (y p I n) - 1) = a (ti p I n) :=
    inverse_eq _ (by rw [← map_one a, ← map_sub, ← map_mul, h.ti_rel])
  rw [← hti, ← hti, hy]

omit h [Theory] [Estimates] in
private lemma log_inj {S : Type*} [NormedCommRing S] [NormOneClass S]
    [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]
    {x y : S} (hy : ‖y - 1‖ < 1) (h : ‖x-y‖ < pExpRadius p)
    (he : pLog x = pLog y) : x = y := by
  have yu : IsUnit y := ⟨Units.ofNearby 1 y (by simpa using hy), rfl⟩
  let r := x * Ring.inverse y
  have e : r * y = x := by rw [mul_comm, mul_left_comm y, Ring.mul_inverse_cancel _ yu, mul_one]
  suffices r = 1 by rw [← e, this, one_mul]
  by_contra hn
  have pos : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have lt := (norm_mul_le (r-1) (y-1)).trans_lt (mul_lt_of_lt_one_right pos hy)
  rw [← e, ← sub_one_mul, show (r-1)*y = (r-1)*(y-1)+(r-1) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le] at h
  rw [← e, pLog_mul p (h.trans (pExpRadius_lt_one p)) hy,
    add_eq_right] at he
  rw [← norm_pLog p h, he, norm_zero] at pos
  exact lt_irrefl _ pos

lemma τ_ext {f g : (stage p I n) →ₐ[ℚ_[p]] A p I} (hf : Continuous f) (hg : Continuous g)
    (nf : ‖f (y p I n) - Y p I n‖ < pExpRadius p)
    (ng : ‖g (y p I n) - Y p I n‖ < pExpRadius p)
    (ht : f (τ p I n) = g (τ p I n)) (x) : f x = g x := by
  refine h.y_ext hf hg (log_inj (p := p) ?_ ?_ ?_) x
  · rw [← sub_add_sub_cancel _ (Y p I n)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (ng.trans (pExpRadius_lt_one p)) h.norm_T)
  · rw [← sub_add_sub_cancel _ (Y p I n)]
    rw [norm_sub_rev] at ng
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt nf ng)
  · rw [τ, map_smul, map_smul, map_pLog p _ hf h.near_y, map_pLog p _ hg h.near_y] at ht
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)) ht

end High
end OAI.ArithmeticGeometry.Langlands.Sen.CC
