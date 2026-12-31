module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Complex power traces

Elementary growth lemmas by simultaneous alignment of phases.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands.Extensions

open Filter Topology

set_option autoImplicit false
open NumberTheory.Langlands.Extensions.Multiset (powerSum)

/-- Grow to ∞ along exponents aligning phases. -/
def align : Filter ℕ :=
  atTop ⊓ comap (fun n : ℕ => (id : Circle → Circle)^n) (𝓝 1)

theorem align_atTop : align ≤ atTop := inf_le_left

instance : align.NeBot :=
  by rw [align, neBot_inf_comap_iff_map, inf_comm]; exact mapClusterPt_one_atTop_pow _

theorem tendsto_align {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n => z^n) align (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (id : Circle → Circle)^n) align (𝓝 1) :=
    tendsto_iff_comap.mpr inf_le_right
  let w : Circle := ⟨z, by change dist z 0 = 1; simpa⟩
  have hw : Tendsto (fun n => w ^ n) align (𝓝 1) := by
    simpa using tendsto_pi_nhds.mp h w
  have hc : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  simpa [Function.comp_def, w] using! (hc.tendsto 1).comp hw


theorem eventually_aligned (z : ℂ) :
    ∀ᶠ n in align, ‖z‖ ^ n ≤ 2 * (z ^ n).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · filter_upwards [align_atTop (eventually_gt_atTop 0)] with n hn
    simp [zero_pow hn.ne']
  have h := tendsto_align (z := z / ‖z‖) (by simp [hz])
  have h' := (Complex.continuous_re.tendsto _).comp h
  filter_upwards [h'.eventually (le_mem_nhds (show (1:ℝ)/2 < (1:ℂ).re by norm_num))] with n hn
  rw [Function.comp_apply, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re] at hn
  have := (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) n)).mp hn
  linarith

variable {s : Multiset ℂ} {z : ℂ} {C R : ℝ}

theorem powerSum_align (s : Multiset ℂ) : ∀ᶠ n in align, 0 ≤ (powerSum s n).re := by
  induction s using Multiset.induction with
  | empty => simp [Multiset.zero_powerSum]
  | cons z s ih =>
    filter_upwards [ih, eventually_aligned z] with n h hn
    rw [Multiset.cons_powerSum, Complex.add_re]
    linarith [show 0 ≤ ‖z‖^n by positivity]

theorem le_powerSum (hz : z ∈ s) :
    ∀ᶠ n in align, ‖z‖ ^ n ≤ 2 * (powerSum s n).re := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  filter_upwards [powerSum_align s, eventually_aligned z] with n h hn
  rw [Multiset.cons_powerSum, Complex.add_re]
  linarith

theorem norm_powerSum (h : ∀ z ∈ s, ‖z‖ ≤ R) (n : ℕ) :
    ‖powerSum s n‖ ≤ s.card * R ^ n := by
  induction s using Multiset.induction with
  | empty => simp [Multiset.zero_powerSum]
  | cons z s ih =>
    rw [Multiset.cons_powerSum, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm (_ * _)]
    refine (norm_add_le ..).trans (add_le_add ?_ (ih (fun a ha => h _ (by simp [ha]))))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ (by simp)) _


theorem le_of_pow_bound {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᶠ n in align, a ^ n ≤ C * b ^ n) : a ≤ b := by
  by_contra! hba
  have ha := hb.trans_lt hba
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hb ha.le) ((div_lt_one ha).mpr hba)).mono_left align_atTop
  have : 1 ≤ C * 0 := by
    refine ge_of_tendsto (ht.const_mul C) ?_
    filter_upwards [h] with n hn
    rwa [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
  norm_num at this

theorem norm_le_of_powerSum (hR : 0 ≤ R)
    (h : ∀ᶠ n in align, (powerSum s n).re ≤ C * R ^ n)
    (hz : z ∈ s) : ‖z‖ ≤ R := by
  refine le_of_pow_bound (C := 2*C) hR ?_
  filter_upwards [h, le_powerSum hz] with n hn hn'
  rw [mul_assoc]
  exact hn'.trans (by gcongr)

open Classical in
theorem tendsto_powerSum (hR : 0 < R) (h : ∀ z ∈ s, ‖z‖ ≤ R) (k : ℕ) :
    Tendsto (fun n => powerSum s (n+k) / (R:ℂ)^n) align
      (𝓝 (powerSum (s.filter fun z => ‖z‖ = R) k)) := by
  induction s using Multiset.induction with
  | empty => simp [Multiset.zero_powerSum]

  | cons z s ih =>
    have ht : Tendsto (fun n => (z/(R:ℂ))^n) align (𝓝 (if ‖z‖ = R then 1 else 0)) := by
      split
      · apply tendsto_align
        simp [*, abs_of_pos hR, hR.ne']
      · rename_i hne
        refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).mono_left align_atTop
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
        exact (h z (by simp)).lt_of_ne hne
    have hh := (ht.mul_const (z^k)).add (ih (fun a ha => h _ (by simp [ha])))
    by_cases hz : ‖z‖ = R <;>
      simpa [Multiset.cons_powerSum, pow_add, add_div, div_pow, div_mul_eq_mul_div,
        Multiset.filter_cons, hz] using hh


/-- A nonnegative difference of power traces, with positive terms all of
one radius, cannot have smaller growth unless identically zero. -/
theorem powerSum_cancel {t : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B) (hBR : B < R)
    (hs : ∀ z ∈ s, ‖z‖ = R)
    (hn : ∀ k : ℕ, 0 < k → (powerSum t k).re ≤ (powerSum s k).re)
    (hb : ∀ k : ℕ, 0 < k → ‖powerSum s k - powerSum t k‖ ≤ C * B ^ k)
    (k : ℕ) (hk : 0 < k) :
    powerSum s k = powerSum t k := by
  classical
  have hR := hB.trans_lt hBR
  have hs' : ∀ z ∈ s, ‖z‖ ≤ R := fun _ h => (hs _ h).le
  have ht (z) (hz : z ∈ t) : ‖z‖ ≤ R := by
    refine norm_le_of_powerSum (C := s.card) hR.le ?_ hz
    filter_upwards [align_atTop (eventually_gt_atTop 0)] with n h
    exact (hn n h).trans ((Complex.re_le_norm _).trans (norm_powerSum hs' n))
  let u := t.filter fun z => ‖z‖ = R
  have he (m : ℕ) (hm : 0 < m) : powerSum s m = powerSum u m := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hR.le)
      ((div_lt_one hR).mpr hBR)).mono_left align_atTop

    have lim' := lim.const_mul (C*B^m)
    rw [mul_zero] at lim'
    have hsub := (tendsto_powerSum hR hs' m).sub (tendsto_powerSum hR ht m)
    rw [Multiset.filter_eq_self.mpr hs] at hsub
    refine sub_eq_zero.mp (tendsto_nhds_unique hsub (squeeze_zero_norm (fun n => ?_) lim'))
    rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, div_pow,
      ← mul_div_assoc, mul_assoc, ← pow_add, add_comm m]
    exact div_le_div_of_nonneg_right (hb _ (by omega)) (pow_nonneg hR.le _)
  obtain ⟨v, hv⟩ : ∃ v, t = u + v := exists_add_of_le (Multiset.filter_le ..)
  have hv0 (z) (hz : z ∈ v) : ‖z‖ ≤ 0 := by
    refine norm_le_of_powerSum (C := 0) le_rfl ?_ hz
    filter_upwards [align_atTop (eventually_gt_atTop 0)] with n h
    have := hn n h
    rw [he n h, hv, Multiset.add_powerSum, Complex.add_re, add_le_iff_nonpos_right] at this
    simpa using this
  have : powerSum v k = 0 := norm_le_zero_iff.mp
    ((norm_powerSum hv0 k).trans_eq (by rw [zero_pow hk.ne', mul_zero]))
  rw [he k hk, hv, Multiset.add_powerSum, this, add_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
