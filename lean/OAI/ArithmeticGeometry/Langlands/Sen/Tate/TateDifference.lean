module

public import OAI.ArithmeticGeometry.Langlands.Sen.Tate.TateGap
import OAI.ArithmeticGeometry.Langlands.Sen.Iterate

/-!
# Tate difference equations

Invert `a g - 1` modulo constants, by perturbation around `g - 1`.
-/

namespace OAI.ArithmeticGeometry.Langlands.Sen.Tate

open NumberTheory.Langlands

open IsUltrametricDist Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Gp p)}

private lemma norm_act' (g : H) (x : Cp p) : ‖g • x‖ = ‖x‖ := norm_act g.val x

private lemma periodic (g : H) (y : QpBar p) :
    ∃ n : ℕ, 0 < n ∧ g ^ n • algebraMap _ (Cp p) y = algebraMap _ (Cp p) y := by
  let U := MulAction.stabilizer (Gp p) y
  have : Finite (Gp p ⧸ U) := U.quotient_finite_of_isOpen
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y)
  have hu : U.index ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n, hn, _, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hu g.val
  refine ⟨n, hn, ?_⟩
  change (g^n).val • algebraMap _ (Cp p) y = _
  rw [Cp.smul_algebraMap]
  exact congrArg _ (show g.val^n • y = y from he)

private lemma algebraic_decomp (g : H) {y : Cp p} (hy : y ∈ fixed H)
    (n : ℕ) (hn : 0 < n) (he : g ^ n • y = y) :
    ∃ x ∈ fixed H, ∃ c ∈ fixed H, g • c = c ∧ y = g • x - x - c := by
  let t (m : ℕ) := ∑ i ∈ Finset.range m, g ^ i • y
  have ht (m : ℕ) : g • t m - t m = g ^ m • y - y := by
    unfold t
    simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← mul_smul, ← pow_succ']
    simpa using Finset.sum_range_sub (fun i ↦ g ^ i • y) m
  have hm (m : ℕ) : t m ∈ fixed H := sum_mem fun _ _ ↦ fixed_action hy _
  let z := ∑ i ∈ Finset.range n, t i
  have hz : g • z - z = t n - (n : ℚ_[p]) • y := by
    unfold z
    simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ht]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have e : g • t n = t n := sub_eq_zero.mp (by rw [ht, he, sub_self])
  let b := -(n : ℚ_[p])⁻¹
  refine ⟨b • z, fixed_smul (sum_mem fun i _ ↦ hm i) _, b • t n, fixed_smul (hm n) _, ?_, ?_⟩
  · rw [smul_comm, e]
  rw [smul_comm, ← smul_sub, hz, ← smul_sub, sub_right_comm, sub_self, zero_sub]
  unfold b
  rw [neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (show (n : ℚ_[p]) ≠ 0 by exact_mod_cast hn.ne')]

variable [AxAPI]

private lemma fixed_approx (g : H) {x : Cp p} (hx : x ∈ fixed H) :
    ∃ z ∈ fixed H, g • z = z ∧ ‖x - z‖ ≤ p^2 * ‖g • x - x‖ := by
  by_cases h : g • x = x
  · exact ⟨_, hx, h, by simp [h]⟩
  obtain ⟨z, hz, he⟩ := approx_stabilizer x (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  refine ⟨_, mem_fixed.mpr (fun k hk ↦ he k ?_), he g le_rfl, hz⟩
  have : k.val • x = x := mem_fixed.mp hx k hk
  simp [this]

variable {g : H} {B : ℝ}

/-- Approximate step, including the small perturbation. -/
private lemma step (hb : 1 ≤ B) (hg : Gap g B) {a : ℚ_[p]}
    (ha : ‖a - 1‖ * (p^2 * B) ≤ 1/2)
    {r : ℝ} (hr : 0 < r) {y : Cp p} (hy : y ∈ fixed H) (hyr : ‖y‖ ≤ r) :
    ∃ x ∈ fixed H, ∃ c ∈ fixed H, g • c = c ∧
      ‖y - (a • g • x - x - c)‖ ≤ 1/2 * r ∧
      max ‖x‖ ‖c‖ ≤ p^2 * B * r := by
  have hp' : 1 ≤ (p : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  have hr' : 0 < (1/2 * r) / (p : ℝ)^2 := by positivity
  obtain ⟨w, hw, he⟩ := approx_stabilizer y hr'
  let v := algebraMap _ (Cp p) w
  have hv : v ∈ fixed H := by
    refine mem_fixed.mpr fun k h ↦ he k ?_
    have : k.val • y = y := mem_fixed.mp hy k h
    rw [this, sub_self, norm_zero]; exact hr'.le
  have hyvi : ‖y - v‖ ≤ 1/2 * r := by
    rwa [mul_div_cancel₀ _ (by positivity)] at hw
  have hvr : ‖v‖ ≤ r := by
    rw [← sub_add_cancel v y]
    refine (norm_add_le_max ..).trans (max_le ?_ hyr)
    rw [norm_sub_rev]; exact hyvi.trans (by linarith)
  obtain ⟨n, hn, hne⟩ := periodic g w
  obtain ⟨x, hx, c, hc, hgc, hvx⟩ := algebraic_decomp g hv n hn hne
  have hdx := hg x hx c hc hgc
  rw [← hvx] at hdx
  have hdx' := hdx.trans (mul_le_mul_of_nonneg_left hvr (by positivity))
  obtain ⟨z, hz, hgz, hxz⟩ := fixed_approx g hx
  have hxz' : ‖x-z‖ ≤ p^2 * B * r := by
    rw [mul_assoc]; exact hxz.trans (mul_le_mul_of_nonneg_left hdx' (by positivity))
  refine ⟨x-z, sub_mem hx hz, c, hc, hgc, ?_, max_le hxz' ?_⟩
  · have he : y - (a • g • (x-z) - (x-z) - c) =
        y - v + (1-a) • g • (x-z) := by
      rw [hvx, sub_smul, one_smul, smul_sub g, hgz]
      abel
    rw [he]
    refine (norm_add_le_max ..).trans (max_le hyvi ?_)
    rw [norm_smul, norm_act', norm_sub_rev 1 a]
    apply (mul_le_mul_of_nonneg_left hxz' (norm_nonneg _)).trans
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hr.le
  · rw [mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hp')
    have he : c = (g • x - x) + -v := by rw [hvx]; abel
    rw [he]
    refine (norm_add_le_max ..).trans (max_le hdx' ?_)
    rw [norm_neg]; exact hvr.trans (le_mul_of_one_le_left hr.le hb)

public lemma Gap.decomp (hg : Gap g B) (hb : 1 ≤ B) {a : ℚ_[p]}
    (ha : ‖a - 1‖ * (p^2 * B) ≤ 1/2) {y : Cp p} (hy : y ∈ fixed H) :
    ∃ x ∈ fixed H, ∃ c ∈ fixed H, g • c = c ∧ y = a • g • x - x - c := by
  let P (z : Cp p × Cp p) (r : ℝ) :=
    z.1 ∈ fixed H ∧ z.2 ∈ fixed H ∧ g • z.2 = z.2 ∧
      ‖y - (a • g • z.1 - z.1 - z.2)‖ ≤ r
  have init : P (0, 0) ‖y‖ := by simp [P]
  have : IsUltrametricDist (Cp p × Cp p) := by
    constructor
    intro x y z
    simp only [Prod.dist_eq]
    rw [max_max_max_comm]
    exact max_le_max (IsUltrametricDist.dist_triangle_max ..)
      (IsUltrametricDist.dist_triangle_max ..)
  suffices hs : ∃ z, P z 0 ∧ dist (0, 0) z ≤ p^2 * B * ‖y‖ by
    obtain ⟨⟨x, c⟩, ⟨hx, hc, hgc, h⟩, -⟩ := hs
    exact ⟨x, hx, c, hc, hgc, sub_eq_zero.mp (norm_le_zero_iff.mp h)⟩
  refine iterate P (c := 1/2) (by norm_num) (by norm_num)
    (norm_nonneg _) ?_ _ init ?_
  · unfold P
    exact (closed_fixed.preimage continuous_fst.fst).inter
      ((closed_fixed.preimage continuous_fst.snd).inter
        ((isClosed_eq (continuous_const.smul continuous_fst.snd) continuous_fst.snd).inter
          (isClosed_le (by fun_prop) continuous_snd)))
  · rintro ⟨x, c⟩ r hr - ⟨hx, hc, hgc, h⟩
    have hmem : y - (a • g • x - x - c) ∈ fixed H :=
      sub_mem hy (sub_mem (sub_mem (fixed_smul (fixed_action hx _) _) hx) hc)
    obtain ⟨z, hz, d, hd, hgd, e, b⟩ := step hb hg ha hr hmem h
    change g • c = c at hgc
    refine ⟨(x+z, c+d), ⟨add_mem hx hz, add_mem hc hd, ?_, ?_⟩, ?_⟩
    · change g • (c+d) = _
      rw [smul_add, hgc, hgd]
    · dsimp only
      rw [smul_add, smul_add, add_sub_add_comm, add_sub_add_comm, ← sub_sub]
      exact e
    · rw [dist_comm, Prod.dist_eq]
      simp only [dist_eq_norm, add_sub_cancel_left]
      exact b

public lemma Gap.twist_kernel (hg : Gap g B) (hb : 1 ≤ B) {a : ℚ_[p]}
    (ha : ‖a - 1‖ * (p^2 * B) ≤ 1/2) (hne : a ≠ 1)
    {x : Cp p} (hx : x ∈ fixed H) (he : a • g • x = x) : x = 0 := by
  have h : g • x - x = (1-a) • g • x := by rw [sub_smul, one_smul, he]
  by_contra hx0
  have ha0 : 0 < ‖a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdx : 0 < ‖g • x - x‖ := by
    rw [h, norm_smul, norm_sub_rev 1 a, norm_act']
    exact mul_pos ha0 (norm_pos_iff.mpr hx0)
  obtain ⟨z, hz, hgz, hxz⟩ := fixed_approx g hx
  have hfix : g • (1-a) • g • z = (1-a) • g • z := by rw [smul_comm g, hgz, hgz]
  have hbound := hg x hx _ (fixed_smul (fixed_action hz g) _) hfix
  have e : ‖g • x - x - (1-a) • g • z‖ = ‖a-1‖ * ‖x-z‖ := by
    rw [h, ← smul_sub, ← smul_sub, norm_smul, norm_act', norm_sub_rev 1 a]
  rw [e] at hbound
  apply hbound.not_gt
  calc
    _ ≤ B * (‖a-1‖ * (p^2 * ‖g • x - x‖)) := by gcongr
    _ = (‖a-1‖ * (p^2 * B)) * ‖g • x - x‖ := by ring
    _ < _ := mul_lt_of_lt_one_left hdx (ha.trans_lt (by norm_num))

public lemma Gap.twist_solve (hg : Gap g B) (hb : 1 ≤ B) {a : ℚ_[p]}
    (ha : ‖a - 1‖ * (p^2 * B) ≤ 1/2) (hne : a ≠ 1)
    {y : Cp p} (hy : y ∈ fixed H) :
    ∃ x ∈ fixed H, y = a • g • x - x := by
  obtain ⟨x, hx, c, hc, hgc, rfl⟩ := hg.decomp hb ha hy
  let z := (a-1)⁻¹ • c
  have hz : g • z = z := by unfold z; rw [smul_comm, hgc]
  have he : a • z - z = c := by
    simpa [sub_smul] using smul_inv_smul₀ (sub_ne_zero.mpr hne) c
  refine ⟨x-z, sub_mem hx (fixed_smul hc _), ?_⟩
  rw [smul_sub, hz, smul_sub, sub_sub_sub_comm, he]

end OAI.ArithmeticGeometry.Langlands.Sen.Tate
