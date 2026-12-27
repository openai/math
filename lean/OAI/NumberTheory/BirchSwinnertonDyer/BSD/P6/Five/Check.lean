module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Hints
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.FiveTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Form
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped Real

lemma sf : Squarefree (5:ℕ) := (by decide : Nat.Prime 5).squarefree

lemma level : A.conductor = 800 ∧ A.rootNumber = -1 := by
  have ⟨l, r, _⟩ := level_twist (c:=1) (d:=5) (n:=5) rfl (by decide) sf
    (by rw [CAL.L.conductor_one]; decide)
  rw [CAL.L.conductor_one] at l r
  refine ⟨l, r.trans ?_⟩
  rw [CAL.L.root_one, one_mul]
  have := TwistMoment.nchi_cast 5 (-32)
  norm_num at this ⊢
  rw [this]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff, IsSquare]
  decide

lemma denom {P : A.pts ℚ} {m n : ℕ} (a : Abscissa P m n) : 12 ∣ n := by
  obtain ⟨x, h⟩ := a.plus
  obtain ⟨y, g⟩ := a.minus
  have ⟨k, hk⟩ := a.odd_num sf
  apply (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd
  · have test : ∀ m n x y : ZMod 3,
        m ^ 2+5 * n ^ 2=x ^ 2 → m ^ 2=5 * n ^ 2+y ^ 2 → n=0 := by decide
    exact (ZMod.natCast_eq_zero_iff _ _).mp (test m n x y
      (by norm_cast; rw [h]) (by norm_cast; rw [g]))
  · have test : ∀ k n x : ZMod 8, (2 * k+1) ^ 2+5 * n ^ 2=x ^ 2 → 2 * n=0 := by decide
    rw [hk] at h
    have f := test k n x (by norm_cast; rw [h])
    have : 8 ∣ 2 * n := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa)
    omega

lemma lower_reg : 9/10 < A.regulator := by
  obtain ⟨w, b⟩ := A.exists_isMWBasis_of_rank rank_five
  rw [A.regulator_eq_det b, Matrix.det_fin_one]
  have dn : w 0 + w 0 ≠ 0 := by
    rw [Ne, ← tors_iff sf, ← Submodule.Quotient.mk_eq_zero]
    have := b.basis.ne_zero 0
    rw [b.basis_apply] at this
    exact this
  obtain ⟨m, n, a⟩ := exists_abscissa dn
  have h720 : 720 < m ^ 2 := by
    refine lt_of_le_of_lt ?_ (a.lt sf)
    have := Nat.le_of_dvd a.den_pos (denom a)
    nlinarith
  apply lt_of_lt_of_le _ (a.bounds sf).1
  have : 2 < Real.log m := by
    rw [Real.lt_log_iff_exp_lt (by have := a.num_pos; positivity),
      show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    have hl : (9:ℝ) < m := by exact_mod_cast show 9 < m by nlinarith
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  linarith

public lemma product_lower : 3/2 < A.period * A.regulator := by
  have hp : 5/3 < A.period := by
    apply lt_trans _ (CM23.period_beta (minimal 5 sf)).1
    rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  nlinarith [lower_reg]

public lemma leading (hs : A.analyticRank = 1) :
    A.leadingCoeff = deriv A.entireL 1 := by
  simp [EC.leadingCoeff, hs]

lemma simple (h : Hints) : A.analyticRank = 1 := by
  obtain ⟨k, o, e⟩ := h.oddSquare
  have k0 : (k:ℝ) ≠ 0 := by obtain ⟨_, h⟩ := o; rw [h]; positivity
  have hr : 0 < ratio := e.symm ▸ sq_pos_of_ne_zero k0
  have hr0 : A.analyticRank ≠ 0 := by
    intro he
    have : A.rootNumber = (-1) ^ A.analyticRank := A.page_rootNumber
    rw [he, level.2] at this; norm_num at this
  by_contra hh
  have van := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (A.entireL_differentiable.analyticAt _)).mp A.analyticOrderAt_one).1 1 (by omega)
  simp at van
  simp [ratio, van] at hr

/-- The odd square from the parity input is actually 1. -/
lemma ratio_one (h : Hints) : ratio = 1 := by
  have hd : ‖deriv A.entireL 1‖ < 5 := by
    rw [← leading (simple h)]
    apply lt_trans (A.norm_leadingCoeff_additive (by rw [level.1]; decide))
    rw [Three89.Split.A, Three89.Split.root, level.1, Nat.cast_ofNat,
      div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 800)]
  have sm : ratio < 9 := by
    have := product_lower
    rw [ratio, div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨k, o, e⟩ := h.oddSquare
  have lt : k < 3 := by exact_mod_cast show (k:ℝ) < 3 by nlinarith
  obtain ⟨_, _⟩ := o
  simp [e, show k=1 by omega]

public lemma B_formula :
    A.B = A.period * A.regulator * Nat.card A.Sha / 2 := by
  have tam : ∏ᶠ v, A.tamagawa v = 8 := by
    let s : Finset Nat.Primes := {⟨2, Nat.prime_two⟩, ⟨5, by decide⟩}
    rw [total_tamagawa 5 sf s]
    · decide +revert
    intro p hp
    rw [p.property.dvd_mul,
      Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq p.property (by decide)] at hp
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hp.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  rw [AV.B, A.dual_torsCount, tors_count sf, tam]
  push_cast
  ring

public theorem checked (h : Hints) :
    Interpolation.Goal A ∧ Nat.card A.Sha = 1 := by
  have s := simple h
  have r := ratio_one h
  obtain ⟨_, g⟩ := h.good s
  have card : Nat.card A.Sha = 1 := by
    by_contra ne
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd ne
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, ord⟩ := exists_prime_addOrderOf_dvd_card' p d
    have hc : p • c = 0 := by rw [← ord, addOrderOf_nsmul_eq_zero]
    have nc : c ≠ 0 := fun he => hp.ne_one (by rw [← ord, he, addOrderOf_zero])
    have p2 : p ≠ 2 := by rintro rfl; exact nc (sha_five_two c hc)
    have p5 : p ≠ 5 := by rintro rfl; exact nc (sha_five c hc)
    have eg := g 1 (by simpa) ⟨p, hp⟩ p2 p5
    exact (hp.factorization_pos_of_dvd Nat.card_pos.ne' d).ne' (eg.trans (by simp))
  refine ⟨⟨s.trans rank_five.symm, ?_⟩, card⟩
  rw [leading s, B_formula, card, Nat.cast_one, mul_one]
  rw [ratio, div_eq_one_iff_eq (by linarith [product_lower])] at r
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five
