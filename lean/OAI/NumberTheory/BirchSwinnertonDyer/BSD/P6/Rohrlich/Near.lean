module
import Mathlib.Analysis.PSeries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Pulse

/-! Pulse estimate at seat. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Function.Periodic Filter Topology
open scoped UpperHalfPlane Real Classical

structure Standard (F : ℍ → ℂ) (a : ℕ → ℂ) (C : ℝ) : Prop where
  qs : QSeries 1 F a
  norm : a 1 = 1
  nn : 0 ≤ C
  bd (n : ℕ) (hn : 0 < n) : ‖a n‖ ≤ C * (n:ℝ)^(-0.49:ℝ)

variable {q : ℕ} [NeZero q] {F : ℍ → ℂ} {a : ℕ → ℂ} {C : ℝ}


private lemma decay {x : ℝ} (hx : 0 < x) :
    Real.exp (-(2*π*x)) ≤ x ^ (-0.53:ℝ) := by
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  gcongr
  apply le_trans _ (Real.add_one_le_exp _)
  rcases le_total x 1 with h|h
  · apply (Real.rpow_le_one hx.le h (by norm_num)).trans
    exact le_add_of_nonneg_left (by positivity)
  · apply (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (0.53:ℝ) ≤ 1)).trans
    rw [Real.rpow_one]
    nlinarith [Real.two_le_pi]

private lemma term (h : Standard F a C) {j n : ℕ} (hj : 0 < j) (hn : q*j ≤ n) :
    ‖a n * qParam 1 (seat q)^n‖ ≤
      C * (q:ℝ)^(-0.02625:ℝ) * (j:ℝ)^(-1.02:ℝ) := by
  have hq := NeZero.pos q
  have hy := cut_pos q
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hC := h.nn
  rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul, div_one,
    show (seat q : ℂ).im = cut q by simp [seat, point]]
  calc
    _ ≤ C * (n:ℝ)^(-0.49:ℝ) * (n*cut q)^(-0.53:ℝ) :=
      mul_le_mul (h.bd n hn')
        (by rw [show (n:ℝ) * (-2*π*cut q) = -(2*π*(n*cut q)) by ring]; exact decay (by positivity))
        (by positivity) (by positivity)
    _ = C * (n:ℝ)^(-1.02:ℝ) * (cut q)^(-0.53:ℝ) := by
      rw [Real.mul_rpow (by positivity) hy.le, mul_assoc, ← mul_assoc ((n:ℝ)^_),
        ← Real.rpow_add (by positivity), show (-0.49:ℝ) + -0.53 = -1.02 by norm_num, mul_assoc]
    _ ≤ C * ((q:ℝ)*j)^(-1.02:ℝ) * (cut q)^(-0.53:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), cut, ← Real.rpow_mul (by positivity),
        show (-0.02625:ℝ) = -1.02 + (-15/8)*(-0.53) by norm_num, Real.rpow_add (by positivity)]
      ring

private def fee (C : ℝ) (q : ℕ) :=
  C * (q:ℝ)^(-0.02625:ℝ) * ∑' j : ℕ, ((j+1 : ℕ):ℝ)^(-1.02:ℝ)

private lemma slice_term (h : Standard F a C) (t : ZMod q) :
    ‖slice 1 t F (seat q) - a t.val * qParam 1 (seat q)^t.val‖ ≤ fee C q := by
  let g (j : ℕ) := t.val + q*j
  have inj : Function.Injective g := fun i j e =>
    mul_left_cancel₀ (NeZero.ne q) (Nat.add_left_cancel e)
  have S : HasSum (fun j => a (g j) * qParam 1 (seat q)^g j) (slice 1 t F (seat q)) := by
    have s := h.qs.slice one_ne_zero t (seat q)
    rw [← inj.hasSum_iff] at s
    · convert s using 1
      funext j
      simp [g]
    · intro n hn
      dsimp only
      rw [_root_.ite_eq_right, zero_mul]
      intro e
      apply hn
      use n/q
      unfold g
      rw [← e, ZMod.val_natCast, Nat.mod_add_div]
  have S' := (hasSum_nat_add_iff' 1).mpr S
  rw [Finset.sum_range_one, show g 0 = t.val by simp [g]] at S'
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-1.02:ℝ) < -1))
  exact S'.norm_le_of_bounded (hs.hasSum.mul_left _) (fun j => term h (Nat.succ_pos j)
    (Nat.le_add_left _ _))

private lemma clear (H : Subgroup (ZMod q)ˣ) (D M : ℕ) (hM : 0 < M)
    (hD : Nat.card H ≤ D) (large : M^D < q)
    (t : H) (hne : t ≠ 1) : M ≤ t.val.val.val := by
  by_contra! h
  let x := t.val.val.val
  have e : (x : ZMod q) = t.val.val := ZMod.natCast_zmod_val _
  have P : x ^ Nat.card H < q := lt_of_le_of_lt (calc
    _ ≤ M ^ Nat.card H := Nat.pow_le_pow_left h.le _
    _ ≤ _ := Nat.pow_le_pow_right hM hD) large
  have hq : 1 < q := lt_of_le_of_lt (Nat.one_le_pow _ _ hM) large
  have z : (↑(x ^ Nat.card H) : ZMod q) = ((1:ℕ) : ZMod q) := by
    rw [Nat.cast_pow, Nat.cast_one, e]
    have hp : t ^ Nat.card H = 1 := pow_card_eq_one'
    exact congrArg (fun u : H => u.val.val) hp
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt P, Nat.mod_eq_of_lt hq] at z
  have ox : x = 1 := (Nat.pow_left_inj Nat.card_pos.ne').mp (z.trans (one_pow _).symm)
  rw [ox, Nat.cast_one] at e
  exact hne (Subtype.ext (Units.ext e.symm))

private lemma pulse_fee (h : Standard F a C) (χ : DirichletCharacter ℂ q)
    (B D M : ℕ) (hM : 0 < M) (hD : Nat.card (band χ B) ≤ D) (large : M^D < q) :
    ‖pulse χ B F (seat q) - qParam 1 (seat q)‖ ≤
      D * (fee C q + C * (M:ℝ)^(-0.49:ℝ)) := by
  have hq : Fact (1 < q) := ⟨lt_of_le_of_lt (Nat.one_le_pow _ _ hM) large⟩
  have hC := h.nn
  rw [show qParam 1 (seat q) = ∑ t : band χ B, if t = 1 then qParam 1 (seat q) else 0 by simp,
    pulse, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => fee C q + C * (M:ℝ)^(-0.49:ℝ)) ?_).trans ?_
  · intro t _
    rw [Pi.smul_apply, smul_eq_mul]
    have h₀ := slice_term h t.val.val
    split_ifs with ht
    · subst t
      simp only [Subgroup.coe_one, Units.val_one, ZMod.val_one, h.norm, pow_one,
        map_one, one_mul] at h₀ ⊢
      exact h₀.trans (le_add_of_nonneg_right (by positivity))
    rw [sub_zero, norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    refine (norm_le_norm_sub_add _ _).trans (add_le_add h₀ ?_)
    rw [norm_mul, norm_pow]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_))
    · have hc := clear _ _ _ hM hD large t ht
      apply (h.bd _ (lt_of_lt_of_le hM hc)).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast hc) (by norm_num)) hC
    · rw [norm_qParam, Real.exp_le_one_iff, div_one]
      have : 0 < (seat q : ℂ).im := (seat q).2
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hD)
    unfold fee
    positivity

lemma pulse_lower (p : ℕ) [Fact p.Prime] (h : Standard F a C) (B : ℕ) (hB : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (p^k), χ.IsPrimitive →
      1/2 < ‖pulse χ B F (seat (p^k))‖ := by
  let D := p^2 * B
  have T (r : ℝ) (hr : 0 < r) : Tendsto (fun n : ℕ => (n:ℝ)^(-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM,hsmall⟩ : ∃ M : ℕ, 0 < M ∧ D * (C * (M:ℝ)^(-0.49:ℝ)) < 1/4 :=
    ((eventually_gt_atTop 0).and
      ((((T 0.49 (by norm_num)).const_mul C).const_mul (D:ℝ)).eventually
        (gt_mem_nhds (by norm_num : (D:ℝ)*(C*0) < 1/4)))).exists
  have Tf : Tendsto (fun q => D * fee C q) atTop (𝓝 0) := by
    unfold fee
    simpa using ((((T 0.02625 (by norm_num)).const_mul C).mul_const
      (∑' j : ℕ, ((j+1 : ℕ):ℝ)^(-1.02:ℝ))).const_mul (D:ℝ))
  have Ty : Tendsto cut atTop (𝓝 0) := by
    unfold cut
    simpa only [← neg_div] using T (15/8) (by norm_num)
  have Tm : Tendsto (fun q => Real.exp (-2*π*cut q) - D * fee C q) atTop (𝓝 1) := by
    simpa using (Ty.const_mul (-2*π)).rexp.sub Tf
  have Tp := tendsto_pow_atTop_atTop_of_one_lt (Fact.out (p := p.Prime)).one_lt
  filter_upwards [eventually_ge_atTop 3, Tp.eventually (eventually_gt_atTop (M^D)),
    Tp.eventually (Tm.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)))]
    with k hk hl hm χ hχ
  change 3/4 < Real.exp (-2*π*cut (p^k)) - D*fee C (p^k) at hm
  have hf := pulse_fee h χ B D M hM (card_band p k hk χ hχ B hB) hl
  rw [norm_sub_rev] at hf
  have hc := (norm_le_norm_sub_add _ _).trans (add_le_add hf le_rfl)
  rw [norm_qParam, div_one, show (seat (p^k) : ℂ).im = cut (p^k) by simp [seat, point]] at hc
  linarith only [hc,hm,hsmall]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
