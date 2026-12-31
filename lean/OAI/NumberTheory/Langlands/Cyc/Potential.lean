module

public import OAI.NumberTheory.Langlands.Cyc.Sample
import OAI.NumberTheory.Langlands.Cyc.Action
import OAI.NumberTheory.Langlands.Cyc.Evaluate

/-!
# The finite contact potential

Evaluate the geometric sum for z at the untilt of a nonzero disk point a.
In that untilt it factors as a product of differences of sharps; the
sharp chart formula computes their norms to any desired cap by a finite
pole list in the tilt. Thus we get the contact potential with the same cap.

This implements the cyclotomic factorization argument of P5
`axes:contact`, skipping the Haar and explicit growth formulas.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {a z : K p}

/-- A finite list of poles indexed by unit exponents. -/
@[expose] public def pole (a : K p) (j : Fin (p-1)) (i : ℕ) :=
  (1 + a) ^ (p * i + (j.val + 1)) - 1

public lemma pole_norm (ha : Disk a) (j : Fin (p-1)) (i : ℕ) :
    ‖pole a j i‖ = ‖a‖ := by
  let k := p * i + (j.val + 1)
  have hp := (Fact.out : p.Prime)
  have h : IsUnit (k : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
    intro hk
    have hd := (Nat.dvd_add_right (Nat.dvd_mul_right p i)).mp hk
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [pole, ← action_nat _ ha]
  exact pow_norm h.unit _

private lemma cap_prod {ι : Type*} [Fintype ι] {c r : ℝ} (hc : c ≤ 1) (hr : c ≤ r)
    (f g : ι → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) (hf : ∀ i, f i ≤ 1)
    (h : ∀ i, max c (f i) = max c (g i)) :
    ∏ i, f i ≤ r ↔ ∏ i, g i ≤ r := by
  classical
  by_cases hm : ∀ i, c < f i
  · have e (i) : f i = g i := by
      have hi := (max_eq_right (hm i).le).symm.trans (h i)
      exact (max_choice _ _).imp (fun he => hi.trans he) (fun he => hi.trans he)
        |>.resolve_left (hm i).ne'
    simp_rw [e]
  obtain ⟨i, hi⟩ := not_forall.mp hm
  replace hi := le_of_not_gt hi
  have hg (j) : g j ≤ 1 := (le_max_right c _).trans (by rw [← h]; exact max_le hc (hf _))
  have aux (F : ι → ℝ) (F0 : ∀ j, 0 ≤ F j) (F1 : ∀ j, F j ≤ 1)
      (Fi : F i ≤ c) : ∏ j, F j ≤ r := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine (mul_le_of_le_one_right (F0 _) ?_).trans (Fi.trans hr)
    exact Finset.prod_le_one₀ (fun _ _ => F0 _) (fun _ _ => F1 _)
  exact iff_of_true (aux _ hf0 hf hi) (aux _ hg0 hg ((le_max_right c _).trans (by
    rw [← h]; exact max_le le_rfl hi)))

public theorem contact_iff_prod (ha : Good a) (hz : Disk z) {q : ℝ} (N : ℕ)
    (hq : q ≤ (N+1) * v a) :
    Contact q z a ↔
      ∏ j, ∏ i : Fin (p^N), dist z (pole a j i.val) ≤ Real.exp (-q) ^ (p^N) := by
  let F (j : Fin (p-1)) := ‖ev ha.1 (E z) - ev ha.1 (E a) ^ (j.val + 1)‖
  let d (j) := ∏ i : Fin (p^N), dist z (pole a j i.val)
  have d0 (j) : 0 ≤ d j := Finset.prod_nonneg fun _ _ => dist_nonneg
  let G (j) := d j ^ (((p^N : ℕ) : ℝ))⁻¹
  let c := ‖(p : Fiber ha.1)‖ ^ (N+1)
  have c1 : c ≤ 1 := pow_le_one₀ (norm_nonneg _) (Witt.Untilt.norm_p_lt_one _).le
  have cr : c ≤ Real.exp (-q) := by
    unfold c
    rw [fiber_norm_p ha, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    push_cast
    exact hq
  have F1 (j) : F j ≤ 1 := by
    unfold F
    rw [← map_pow, ← map_sub]
    exact ((chart ha.1).eval _).prop
  have h (j) : max c (F j) = max c (G j) := by
    have he (i : ℕ) :
        ‖1 + clip z - ((1 + clip a)^p)^i * (1 + clip a)^(j.val+1)‖ =
          dist z (pole a j i) := by
      rw [← pow_mul, ← pow_add, pole, dist_eq_norm, sub_sub_eq_add_sub, add_comm z]
      change ‖(1 + (clip z).val - (1 + (clip a).val)^_)‖ = _
      rw [hz.clip_val, ha.1.clip_val]
    unfold c F G d
    rw [ev_E, ev_E, ← map_pow, SharpChart.max_norm_sub _ (epsilon ha)]
    simp_rw [he, Nat.cast_pow]
  have G0 (j) : 0 ≤ G j := Real.rpow_nonneg (d0 _) _
  have hp : p^N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [contact_iff_norm hz ha.1, norm_ev_B ha,
    cap_prod c1 cr F G (fun _ => norm_nonneg _) G0 F1 h,
    ← pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ => G0 _) (Real.exp_pos _).le hp,
    ← Finset.prod_pow]
  simp only [G, Real.rpow_inv_natCast_pow (d0 _) hp]
  rfl

public lemma exists_multiple (q : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, q ≤ (N + 1) * r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (q / r)
  exact ⟨N, (div_le_iff₀ hr).mp (hN.le.trans (le_add_of_nonneg_right zero_le_one))⟩

public lemma rad_pow (q : ℝ) : (scale p).rad q ^ (p-1) = Real.exp (-q) := by
  rw [BLine.Scale.rad, ← Real.exp_nat_mul, cast_psub]
  exact congrArg _ (mul_div_cancel₀ _ (psub p).ne')

public theorem potentialLaw (p : ℕ) [Fact p.Prime] : PotentialLaw p where
  potential {a} ha {L} hL := by
    obtain ⟨N, hN⟩ := exists_multiple L ha.vpos
    have hp : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
    let P := fun i : Fin (p-1) × Fin (p^N) => pole a i.1 i.2.val
    have h (i) : ‖P i‖ = (scale p).rad (v a) := (pole_norm ha.disk ..).trans ha.rad.symm
    refine ⟨(scale p).poles P h hL, ?_⟩
    intro z hz q hq
    rw [contact_iff_prod ha hz N (hq.trans hN), BLine.Scale.le_poles_iff _ _ _ _ _ hq,
      Fintype.prod_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      pow_mul, rad_pow]
    rfl

end OAI.NumberTheory.Langlands.Cyc
