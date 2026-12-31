module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Reduced linear ribbon of an Artin-Schreier polynomial. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial

variable {K : Type} [Field K]
variable (p : ℕ)

def Neat (f : K[X]) : Prop :=
  ∀ i : ℕ, p ∣ i → 0 < i → f.coeff i = 0

/-- Visible exponential slope coefficients at (p^n) and lower powers. -/
def ribbon (f : K[X]) : ℕ → K[X]
  | 0 => hasseDeriv 1 f
  | n+1 => (ribbon f n)^p + hasseDeriv (p^(n+1)) f

lemma ribbon_translate [Infinite K] (z : K) (f : K[X]) (n : ℕ) :
    ribbon p (taylor z f) n = taylor z (ribbon p f n) := by
  have c k : hasseDeriv k (taylor z f) = taylor z (hasseDeriv k f) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, taylor_taylor, taylor_eval, taylor_coeff]
  induction n with
  | zero => exact c _
  | succ n ih =>
    rw [ribbon,ribbon,map_add,taylor_pow,c,ih]

variable [Fact p.Prime] [CharP K p]

lemma red_coeff (f : K[X]) (i : ℕ) :
    (f ^ p).coeff (p*i) = (f.coeff i)^p := by
  rw [← map_frobenius_expand,coeff_map,coeff_expand_mul' (Fact.out : p.Prime).pos]
  exact frobenius_def _ _

lemma Neat.ribbon_coeff {f : K[X]} (hf : Neat p f) (n i : ℕ) :
    (ribbon p f n).coeff (p^n*i) = (f.coeff (i+1) * ↑(i+1 : ℕ))^(p^n) := by
  induction n with
  | zero => simp [ribbon,hasseDeriv_one,coeff_derivative]
  | succ n ih =>
    rw [ribbon,coeff_add,hasseDeriv_coeff,hf,mul_zero,add_zero,pow_succ',mul_assoc,
      red_coeff,ih, ← pow_mul,mul_comm p]
    · rw [pow_succ']
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_right ..)
    · have := (Fact.out : p.Prime).pos
      positivity

lemma ribbon_add (f g : K[X]) (n : ℕ) :
    ribbon p (f+g) n = ribbon p f n + ribbon p g n := by
  induction n with
  | zero => exact map_add _ _ _
  | succ n ih =>
    rw [ribbon,ribbon,ribbon,map_add,ih,add_pow_char]
    abel

lemma ribbon_as [Infinite K] (f : K[X]) (n : ℕ) :
    ribbon p (f^p-f) n = -hasseDeriv (p^n) f := by
  have c k : hasseDeriv (p*k) (f^p) = (hasseDeriv k f)^p := by
    apply Polynomial.funext
    intro z
    rw [← taylor_coeff,taylor_pow,red_coeff,taylor_coeff,eval_pow]
  induction n with
  | zero =>
    rw [ribbon,pow_zero,map_sub,hasseDeriv_one]
    simp [derivative_pow,CharP.cast_eq_zero]
  | succ n ih =>
    rw [ribbon,ih,map_sub,pow_succ',c, ← zero_sub (hasseDeriv _ f), sub_pow_char,
      zero_pow (Fact.out : p.Prime).ne_zero]
    abel

lemma trim [IsAlgClosed K] (n : ℕ) (f : K[X]) (hf : f.natDegree < p^n) :
    ∃ g h : K[X], Neat p g ∧ f = g + (h^p-h) ∧ ribbon p f n = ribbon p g n := by
  have hp := Fact.out (p := p.Prime)
  suffices S : ∀ m < p^n, ∀ f : K[X], (∀ i > m, p ∣ i → f.coeff i = 0) →
      ∃ g h : K[X], Neat p g ∧ f = g + (h^p-h) ∧ ribbon p f n = ribbon p g n from
    S _ hf _ (fun _ hi _ => coeff_eq_zero_of_natDegree_lt hi)
  intro m
  induction m with
  | zero =>
    exact fun _ f z => ⟨f,0, fun i hi t => z i t hi, by rw [zero_pow hp.ne_zero,sub_zero,add_zero],
      rfl⟩
  | succ m ih =>
    intro lt f z
    have l : m < p^n := by omega
    by_cases d : p ∣ m.succ
    swap
    · exact ih l f (fun i t k => z i (lt_of_le_of_ne t (by rintro rfl; contradiction)) k)
    obtain ⟨j,hj⟩ := d
    have lj : j < m.succ := by
      have : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
      rw [hj]
      exact lt_mul_of_one_lt_left this hp.one_lt
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff m.succ) hp.pos
    let u := C b * X^j
    have du : u.natDegree < m.succ := by
      unfold u
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simpa using lj)
    have eu : u^p = C (f.coeff m.succ) * X^m.succ := by
      unfold u
      rw [mul_pow, ← map_pow,hb, ← pow_mul,mul_comm j, ← hj]
    let q := f - (u^p-u)
    have w : ∀ i > m, p ∣ i → q.coeff i = 0 := by
      intro i t k
      rw [show q = _ from rfl,coeff_sub,coeff_sub,
        coeff_eq_zero_of_natDegree_lt (du.trans_le t),sub_zero,eu,coeff_C_mul_X_pow]
      split_ifs with e
      · subst i
        rw [sub_self]
      · rw [sub_zero,z _ (by omega) k]
    obtain ⟨g,h,N,e,t⟩ := ih l q w
    have eq : f = q + (u^p-u) := sub_add_cancel .. |>.symm
    refine ⟨g,h+u,N,?_,?_⟩
    · rw [add_pow_char,eq,e]
      abel
    · rw [eq,ribbon_add,t,ribbon_as,hasseDeriv_eq_zero_of_lt_natDegree _ _ (du.trans lt),
        neg_zero,add_zero]

end OAI.AlgebraicGeometry.Langlands.Stability
