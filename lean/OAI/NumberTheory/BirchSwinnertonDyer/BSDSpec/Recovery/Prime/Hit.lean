module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Pair.Powers
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Completion

/-!
# Explicit hits

Apply Weil positivity to the opposed boxes. Two forms
of the conclusion: a finite search range; quantitative
density in the asymptotic regime.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

open BSD P1 Common Real Filter

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

variable (K) in
/-- M positive, K unramified outside M. -/
public structure Clear (M : ℕ) : Prop where
  pos : 0 < M
  only : ∀ p : Nat.Primes, (p : ℤ) ∣ NumberField.discr K → p.val ∣ M

local notation "nK" => (Nat.card Gal(K/ℚ) : ℝ)

private lemma disc {M : ℕ} (h : Clear K M) :
    log |(NumberField.discr K : ℝ)| / nK ≤ log (nK * M) := by
  have hd := natAbs_discr_dvd_pow K M h.only
  rw [← IsGalois.card_aut_eq_finrank] at hd
  rw [div_le_iff₀ size_pos,mul_comm (log _),← log_pow]
  apply log_le_log (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K))
  have hc : 0 < Nat.card Gal(K/ℚ) := Nat.card_pos
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast Nat.le_of_dvd (pow_pos (mul_pos hc h.pos) _) hd

private lemma positive (f : Gal(K/ℚ) → ℝ → ℝ) : 0 ≤ weil K f := by
  rw [weil_of_location K f (fun _ _ => signedOrder_location)]
  refine div_nonneg (Finset.sum_nonneg (fun r _ => tsum_nonneg fun y => ?_)) (by norm_num)
  exact mul_nonneg (by exact_mod_cast signedOrder_nonneg ..) (sq_nonneg _)

variable [Places K]

private lemma budget (b : Pair) {M : ℕ} (h : Clear K M) (g : Gal(K/ℚ)) :
    b.credit * b.W / nK ≤
      b.a * log (nK * M) + 1 + 4.5*b.a +
      3*b.a/b.W * log M + 3*b.a/b.W * b.J M g := by
  have v := positive (b.test g)
  rw [(b.bv g).weil_eq] at v
  rw [← b.masses g]
  have y := (b.completion g).trans
    (add_le_add (mul_le_mul_of_nonneg_left (disc h) b.pos.le) le_rfl)
  have p := b.powers g h.pos
  have e : 3*b.a/b.W * (1.5*b.W) = 4.5*b.a := by
    have := b.W_pos; field_simp; ring
  linarith [mul_nonneg (show 0 ≤ nK from size_pos.le) v]

private lemma budget' (b : Pair) {M : ℕ} (h : Clear K M) (g : Gal(K/ℚ)) :
    b.credit * b.W / nK ≤
      1.001*b.a * log (nK * M) + 1 + 4.5*b.a + 3*b.a/b.W * b.J M g := by
  have w : 3*b.a/b.W ≤ 0.001*b.a := by
    rw [div_le_iff₀ b.W_pos]
    nlinarith [b.pos,show 4000 ≤ b.W from b.big]
  have m : 1 ≤ (M : ℝ) := by exact_mod_cast h.pos
  have lm : log M ≤ log (nK * M) := log_le_log (by linarith)
    (le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.card_pos))
  linarith [budget b h g, mul_le_mul w lm (log_nonneg m) (by have := b.pos; positivity)]

private lemma hit_J (b : Pair) {M : ℕ} (h : Clear K M) (g : Gal(K/ℚ))
    (ha : b.a = 2)
    (L : ℝ) (hl : log (nK*M) ≤ L) (hl' : 6 ≤ L)
    (hw : 2*(L+2)*nK ≤ b.W) :
    0 < b.J M g := by
  by_contra! he
  have c : 1.59*(2*(L+2)) ≤ b.credit * b.W / nK := by
    rw [le_div_iff₀ size_pos,mul_assoc]
    exact mul_le_mul (b.credit_big ha) hw (mul_nonneg (by linarith) size_pos.le)
      (by linarith [b.credit_big ha])
  have bud := budget' b h g
  rw [ha] at bud
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (by have := b.W_pos; positivity : 0 ≤ 3*2/b.W) he]

/-- A hit in the finite range. -/
public lemma hit {N : ℕ} (h : Clear K (2*N))
    (D : ℝ) (hd : 512 ≤ D) (hn : 2*nK ≤ D) (g : Gal(K/ℚ)) :
    ∃ p : Nat.Primes, ¬ p.val ∣ 2*N ∧
      p ≤ (D*(log (D*N)+2))^2 ∧ frobLaw K p 1 g ≠ 0 := by
  let L := log (D*N)
  have n : 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left h.pos)
  have hl : 6 ≤ L := calc
    _ ≤ 9*log 2 := by linarith [log_two_gt_d9]
    _ = log 512 := by
      convert (log_pow 2 9).symm using 1
      norm_num
    _ ≤ L := log_le_log (by norm_num) (hd.trans (le_mul_of_one_le_right (by linarith) n))
  have hi : log (nK*(↑(2*N) : ℝ)) ≤ L := by
    push_cast
    refine log_le_log (mul_pos size_pos (by linarith)) ?_
    rw [← mul_assoc, mul_comm nK]
    exact mul_le_mul_of_nonneg_right hn (by linarith)
  have w : 4000 ≤ D*(L+2) := by nlinarith
  let t := 2*log (D*(L+2))
  have et : exp (t/2) = D*(L+2) := by
    rw [show t/2 = log (D*(L+2)) by unfold t; ring, exp_log (by linarith)]
  let b : Pair := ⟨t,2,by norm_num,le_rfl,by rwa [et]⟩
  have bw : b.W = D*(L+2) := et
  have hj := hit_J b h g rfl L hi hl (by rw [bw]; nlinarith)
  obtain ⟨p,hp,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.ne'
  obtain ⟨ht,hp⟩ := (b.mem_primes).mp hp
  refine ⟨p,hp,?_, (mul_ne_zero_iff.mp hc).2⟩
  calc
    _ ≤ exp b.T := (log_le_iff_le_exp (by exact_mod_cast p.2.pos)).mp ht.2.le
    _ = b.W^2 := by rw [Pair.W,sq, ← exp_add]; ring_nf
    _ = _ := by rw [bw]

private lemma eventual_size {r : ℝ} (hr : r < 1/2) :
    ∀ᶠ v : ℝ in atTop, v * exp (r*v) ≤ 0.05 * exp ((v+1)/2) := by
  have hp := sub_pos.mpr hr
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const hp)
  filter_upwards [ht.eventually (ge_mem_nhds (show 0 < 0.05*(1/2-r) by positivity))] with v hv
  change (v*(1/2-r))^1 * exp (-(v*(1/2-r))) ≤ _ at hv
  have h : v * exp (-(v*(1/2-r))) ≤ 0.05 := by
    rw [← mul_le_mul_iff_left₀ hp]
    linarith
  calc
    _ = v * exp (-(v*(1/2-r))) * exp (v/2) := by rw [mul_assoc,← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul h (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by norm_num)

private lemma short_J (b : Pair) {M : ℕ} (h : Clear K M) (g : Gal(K/ℚ))
    (ha : b.a = 1/2) (v : ℝ) (hv : 10 ≤ v)
    (hl : log (nK*M) ≤ v)
    (hw : v*nK ≤ 0.05*b.W) :
    0.02*b.W^2/nK ≤ b.J M g := by
  have c : 0.1*b.W/nK ≤ b.credit*b.W/nK := by
    have hn : 0 < nK := size_pos
    have := b.W_pos
    gcongr
    exact b.credit_short ha
  have u := (le_div_iff₀ size_pos).mpr hw
  have bud := budget' b h g
  rw [ha] at bud
  have j : 0.03*b.W/nK ≤ 3*(1/2)/b.W * b.J M g := by
    simp only [div_eq_mul_inv] at c u bud ⊢
    linarith
  have := b.W_pos
  rw [← mul_le_mul_iff_right₀ (show 0 < 3*(1/2)/b.W by positivity)]
  refine le_trans (le_of_eq ?_) j
  field_simp; ring

/-- Many hits in unit intervals (log scale). -/
public lemma hits (M : ℕ) {r : ℝ} (hr : r < 1/2) :
    ∀ᶠ v : ℝ in atTop, ∃ s : Finset Nat.Primes,
      (∀ p ∈ s, log p ∈ Set.Ioo v (v+1) ∧ ¬ p.val ∣ M) ∧
      ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Places F],
        Clear F M → Nat.card Gal(F/ℚ) ≤ exp (r*v) →
        ∀ g : Gal(F/ℚ), 0.02 * exp (v+1) / Nat.card Gal(F/ℚ) ≤
          ∑ p ∈ s, log p * frobLaw F p 1 g := by
  filter_upwards [eventually_ge_atTop 8000, eventually_ge_atTop (2*log M), eventual_size hr]
    with v hv hM hw
  let b : Pair := ⟨v+1,1/2,by norm_num, by norm_num, by linarith [add_one_le_exp ((v+1)/2)]⟩
  have e : b.window = Set.Ioo v (v+1) := by
    simp [Pair.window,b]
  refine ⟨b.primes M,fun p hp => by rw [← e]; exact b.mem_primes.mp hp,?_⟩
  intro F _ _ _ _ h hn g
  rw [show exp (v+1) = b.W^2 by simp [b,Pair.W,sq,← exp_add]]
  refine short_J b h g rfl v (by linarith) ?_
    ((mul_le_mul_of_nonneg_left hn (by linarith)).trans hw)
  rw [log_mul size_pos.ne' (by exact_mod_cast h.pos.ne')]
  nlinarith [(log_le_iff_le_exp size_pos).mpr hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
