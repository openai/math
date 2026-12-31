module

public import OAI.AlgebraicGeometry.Langlands.Betti.Reverse
public import OAI.AlgebraicGeometry.Langlands.Betti.Phase

/-!
Inner product in terms of top wedge (Mukai pairing).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
variable {n : ℕ}
open Complex (I)
open scoped ComplexConjugate

lemma cons_eq (l k : Letter) (u w : Word n) :
    cons l u = cons k w ↔ l=k ∧ u=w := by
  constructor
  · intro h
    exact ⟨congrFun h 0, funext fun i => by simpa [cons] using congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma inner_put (l k : Letter) (a b : Blade n) :
    inner ℂ (put l a) (put k b) = if l=k then inner ℂ a b else 0 := by
  induction a using induction_word with
  | add _ _ h g =>
    rw [map_add, inner_add_left, h, g, inner_add_left]; split <;> simp
  | smul _ _ h =>
    rw [map_smul, inner_smul_left, h, inner_smul_left]; split <;> simp
  | word u =>
    induction b using induction_word with
    | add _ _ h g =>
      rw [map_add, inner_add_right, h, g, inner_add_right]; split <;> simp
    | smul _ _ h =>
      rw [map_smul, inner_smul_right, h, inner_smul_right]; split <;> simp
    | word w =>
      rw [put_word, put_word, inner_word, inner_word, coeff_word, coeff_word]
      simp only [cons_eq, ite_and]

lemma top_put (l : Letter) (a : Blade n) :
    top (put l a) = if l = .v then top a else 0 := by
  induction a using induction_word with
  | word u =>
    have he : full (n+1) = cons .v (full n) := by
      funext i; cases i using Fin.cases <;> simp [full, cons]
    rw [put_word, top_word, top_word, he]
    simp only [cons_eq, ite_and, eq_comm (a := Letter.v)]
  | add _ _ h g => rw [map_add, map_add, h, g, map_add]; split <;> simp
  | smul _ _ h => rw [map_smul, map_smul, h, map_smul]; split <;> simp

lemma top_shift (a : Blade n) : top (shift a) = 0 := by
  simpa [put_apply, slot] using top_put .e a

lemma top_sandwich_v (a b : Blade n) :
    top (shift a * (vol 0 * shift b)) = top (a*b) := by
  rw [← mul_assoc, ← vol_mul, mul_assoc, ← map_mul]
  exact top_put .v (a*b)

lemma top_sandwich_z (a b : Blade n) :
    top (shift a * (dz 0 * shift b)) = 0 := by
  have he : flip (shift (flip a)) = shift a := by
    rw [show shift (flip a) = flip (shift a) from pull_flip .., flip_flip]
  rw [← mul_assoc, ← he, ← dz_mul, mul_assoc, ← map_mul]
  exact top_put .z _

lemma top_sandwich_b (a b : Blade n) :
    top (shift a * (db 0 * shift b)) = 0 := by
  have he : flip (shift (flip a)) = shift a := by
    rw [show shift (flip a) = flip (shift a) from pull_flip .., flip_flip]
  rw [← mul_assoc, ← he, ← db_mul, mul_assoc, ← map_mul]
  exact top_put .b _

lemma rev_vol (i : Fin n) : rev (vol i) = -vol i := by
  nth_rw 1 [vol]
  have hrz : rev (dz i) = dz i := rev_cov _
  have hrb : rev (db i) = db i := rev_cov _
  rw [map_smul, rev_mul, hrz, hrb, db_dz, smul_smul, Complex.I_mul_I, neg_smul, one_smul]

lemma rev_shift (a : Blade n) : rev (shift a) = shift (rev a) := paint_total_pull ..

lemma top_pair_put (l k : Letter) (a b : Blade n) :
    top (rev (cc (put l a)) * J (put k b)) =
      if l = k then top (rev (cc a) * J b) else 0 := by
  rw [J_put, put_apply, put_apply, mul_smul_comm, map_smul,
    map_mul cc, cc_slot, ← shift_cc, rev_mul, rev_shift, mul_assoc,
    ← mul_assoc (rev (slot _ _))]
  have rz : rev (dz (0 : Fin (n+1))) = dz 0 := rev_cov _
  have rb : rev (db (0 : Fin (n+1))) = db 0 := rev_cov _
  have vz : vol (0 : Fin (n+1)) * dz 0 = 0 := by rw [vol_mul, dz_vol]
  have vb : vol (0 : Fin (n+1)) * db 0 = 0 := by rw [vol_mul, db_vol]
  have h (a b : Blade n) : top (shift a * shift b) = 0 := by rw [← map_mul, top_shift]
  cases l <;> cases k <;>
    simp [slot, Letter.cc, Letter.turn, rev_one, rz, rb, rev_vol, dz_db, db_dz,
      dz_sq, db_sq, dz_vol, db_vol, vz, vb, vol_sq, top_sandwich_z,
      top_sandwich_b, top_sandwich_v, Letter.p, Letter.q, Letter.sign,
      phase, h]
  all_goals rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

lemma top_pair_word (u w : Word n) :
    top (rev (cc (word u)) * J (word w)) = inner ℂ (word u) (word w) := by
  induction n with
  | zero =>
    have hj : J (1 : Blade 0) = 1 := by simp [J_apply, Ci, paint_one, phase, W_zero]
    rw [inner_word, coeff_word, ite_eq_left (Subsingleton.elim ..), word, word,
      hj, map_one, rev_one, mul_one]
    exact top_volumeBlade 0
  | succ n ih =>
    obtain ⟨l,u,rfl⟩ := cons_exists u
    obtain ⟨k,w,rfl⟩ := cons_exists w
    rw [← put_word, ← put_word, top_pair_put, inner_put, ih]

lemma top_pair (a b : Blade n) :
    top (rev (cc a) * J b) = inner ℂ a b := by
  induction b using induction_word with
  | add _ _ h g => rw [map_add, mul_add, map_add, h, g, inner_add_right]
  | smul _ _ h =>
    rw [map_smul, mul_smul_comm, map_smul, h, inner_smul_right, smul_eq_mul]
  | word w =>
    induction a using induction_word with
    | word u => exact top_pair_word ..
    | add _ _ h g => rw [map_add, map_add, add_mul, map_add, h, g, inner_add_left]
    | smul _ _ h =>
      rw [cc_smul, map_smul, smul_mul_assoc, map_smul, h, inner_smul_left, smul_eq_mul]

lemma inner_cc (a b : Blade n) :
    inner ℂ (cc a) (cc b) = conj (inner ℂ a b) := by
  rw [← top_pair, ← top_pair, ← top_cc, map_mul cc, J_cc, ← rev_cc]

lemma inner_J (a b : Blade n) : inner ℂ (J a) (J b) = inner ℂ a b := by
  calc
    _ = top (rev (J (cc a)) * ((-1 : ℂ)^n • b)) := by rw [← top_pair, J_J, J_cc]
    _ = top (rev b * J (cc a)) := by
      rw [mul_smul_comm, map_smul, smul_eq_mul, ← top_rev, rev_mul, rev_rev]
    _ = _ := by
      have h := top_pair (cc b) (cc a)
      rw [cc_cc, inner_cc, inner_conj_symm] at h
      exact h

lemma norm_J (a : Blade n) : ‖J a‖ = ‖a‖ := by
  have h := congrArg Complex.re (inner_J a a)
  simp [inner_self_eq_norm_sq_to_K, pow_two] at h
  nlinarith [norm_nonneg a, norm_nonneg (J a)]

lemma norm_cc (a : Blade n) : ‖cc a‖ = ‖a‖ := by
  have h := congrArg Complex.re (inner_cc a a)
  simp [inner_self_eq_norm_sq_to_K, pow_two] at h
  nlinarith [norm_nonneg a, norm_nonneg (cc a)]

lemma norm_one : ‖(1 : Blade n)‖ = 1 := by
  have h : inner ℂ (1 : Blade n) 1 = 1 := by
    rw [← word_e, inner_word, coeff_word, ite_eq_left rfl]
  have h' := congrArg Complex.re h
  simp [inner_self_eq_norm_sq_to_K, pow_two] at h'
  nlinarith [norm_nonneg (1 : Blade n)]

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
