module

public import OAI.AlgebraicGeometry.Langlands.Betti.Jac

/-!
Reversion (reverse exterior monomials), for Mukai pairing.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open scoped ComplexConjugate

def revSign (k : ℕ) : ℂ := (-1)^(k/2)

lemma revSign_succ (k) : revSign (k+1) = (-1)^k * revSign k := by
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow, one_mul]
    unfold revSign; obtain ⟨m,rfl⟩ := h; congr 1; omega
  · rw [h.neg_one_pow]
    unfold revSign; obtain ⟨m,rfl⟩ := h
    rw [show (2*m+1+1)/2 = (2*m+1)/2+1 by omega, pow_succ']

lemma revSign_sq (k) : revSign k * revSign k = 1 := by
  rw [revSign, ← mul_pow]; simp

namespace Blade
variable {n : ℕ}

def rev : Blade n →ₗ[ℂ] Blade n := paint fun p q => revSign (p+q)

lemma rev_cc (a : Blade n) : rev (cc a) = cc (rev a) := by
  unfold rev
  rw [paint_cc]
  simp [revSign, add_comm]

lemma rev_rev (a : Blade n) : rev (rev a) = a := by
  simp [rev, paint_paint, revSign_sq, paint_const]

lemma rev_one : rev (1 : Blade n) = 1 := by
  simp [rev, paint_one, revSign]

lemma rev_cov_mul (u : Cot n) (a) : rev (cov u * a) = rev a * cov u := by
  unfold rev
  rw [paint_total_cov]
  simp_rw [revSign_succ]
  rw [← paint_paint, ← flip_eq, cov_mul, flip_flip]

lemma rev_cov (u : Cot n) : rev (cov u) = cov u := by
  simpa [rev_one] using rev_cov_mul u 1

lemma rev_mul (a b : Blade n) : rev (a*b) = rev b * rev a := by
  induction a using induction with
  | one => rw [one_mul, rev_one, mul_one]
  | add _ _ h g => rw [add_mul, map_add, h, g, map_add, mul_add]
  | smul _ _ h => rw [smul_mul_assoc, map_smul, h, map_smul, mul_smul_comm]
  | cov _ _ h => rw [mul_assoc, rev_cov_mul, h, rev_cov_mul, mul_assoc]

lemma top_rev (a : Blade n) :
    top (rev a) = (-1)^n * top a := by
  rw [rev, top_paint, revSign, show (n+n)/2 = n by omega]

lemma top_rev_swap (a b : Blade n) : top (rev a * b) = (-1)^n * top (rev b * a) := by
  rw [← top_rev, rev_mul, rev_rev]

end Blade

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]

def rev : Form X →ₗ[ℂ] Form X := paint fun p q => revSign (p+q)

lemma ev_rev (a : Form X) {n} (p : V n → X) (z) :
    (rev a).ev p z = Blade.rev (a.ev p z) :=
  ev_paint ..

lemma rev_cc (a : Form X) : rev (cc a) = cc (rev a) := by
  apply ext
  intros
  rw [ev_rev, ev_cc, Blade.rev_cc, ev_cc, ev_rev]

lemma rev_rev (a : Form X) : rev (rev a) = a := by
  apply ext; intros; rw [ev_rev, ev_rev, Blade.rev_rev]

lemma rev_grade {a : Form X} {k} (ha : a ∈ grade X k) :
    rev a = revSign k • a :=
  paint_eq_of_mem_band ha (fun _ _ => congrArg revSign)

lemma rev_zero {a : Form X} (ha : a ∈ grade X 0) : rev a = a := by
  simp [rev_grade ha, revSign]

lemma rev_mul (a b : Form X) : rev (a*b) = rev b * rev a := by
  apply ext; intros
  rw [ev_rev, ev_mul, Blade.rev_mul, ev_mul, ev_rev, ev_rev]

lemma rev_d (a : Form X) : rev (d a) = d (flip (rev a)) := by
  unfold rev flip
  rw [paint_total_d, paint_paint]
  simp_rw [revSign_succ]

lemma mukai_d (a b : Form X) :
    rev (d a) * b + rev a * d b = d (flip (rev a) * b) := by
  rw [d_mul, flip_flip, rev_d]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
