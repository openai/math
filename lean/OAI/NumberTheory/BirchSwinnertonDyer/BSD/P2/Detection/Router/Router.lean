module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Prefix
public import Mathlib.Data.Matrix.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Sphere
import Mathlib.Algebra.Order.Ring.IsNonarchimedean


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Real Polynomial

namespace BSD.P2.Detection.Router
open Collision

variable {K : Type*} [Field K] {k b : ℕ}

/-- Numerator prepared in the input basis: the quotient's prefix
is the identity. -/
def seed (l : ℕ) (i : Fin k) : K[X] :=
  low k ((1 + X)^l * X^i.val)

/-- Take the quotient prefix by `(1+y+X)^l`. -/
def divide (n l : ℕ) (y : K) (p : K[X]) : K[X] :=
  solve n l (1 + C (1+y)⁻¹ * X) (C ((1+y)⁻¹ ^ l) * p)

/-- Taylor prefix of the quotient at `y`. -/
def lift (n l : ℕ) (y : K) (i : Fin k) :=
  divide n l y (taylor y (seed l i))

abbrev Sq (k : ℕ) (K : Type*) := Matrix (Fin k) (Fin k) K

/-- Transpose Taylor block. -/
def reply (k l : ℕ) (y : K) : Sq k K :=
  .of fun i j => (lift k l y i).coeff j

def slot (c : Fin b) (j : Fin k) := c.val * k + j.val

/-- First stage of Taylor routing (transposed):
shift center to `x`, keep the first `b*k` terms. Block `c`. -/
def branch (k l : ℕ) (x : K) (c : Fin b) : Sq k K :=
  .of fun i j => (lift (b*k) l x i).coeff (slot c j)

/-- Completing the shift (transposed). -/
def exitMat (k : ℕ) (z : K) (c : Fin b) : Sq k K :=
  .of fun i j => (taylor z (X^(slot c i))).coeff j

def residue (k l b : ℕ) (x z : K) : Sq k K :=
  reply k l (z+x) - ∑ c : Fin b, branch k l x c * exitMat k z c

variable {l n : ℕ} (v : Gauge K) {x y z : K} {t s : ℝ}

lemma slot_lt (c : Fin b) (i : Fin k) : slot c i < b*k := calc
  _ < (c.val+1)*k := by simp [slot, add_mul]
  _ ≤ _ := Nat.mul_le_mul_right _ c.isLt

lemma slot_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b k : ℕ) :
    ∑ i ∈ range (b*k), f i = ∑ c : Fin b, ∑ j : Fin k, f (slot c j) := by
  unfold slot
  rw [Fin.sum_univ_eq_sum_range (fun c => ∑ j : Fin k, f (c*k+j))]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih,
      Fin.sum_univ_eq_sum_range (fun j => f (b*k+j))]

@[simp] lemma reply_zero : reply k l (0 : K) = 1 := by
  ext i j
  simp [reply,lift,divide,seed, solve_low, solve_mul (g := (1 + X : K[X])) (by simp),
    coeff_X_pow, Matrix.one_apply, Fin.ext_iff,eq_comm]

lemma normalize (h : 1+y ≠ 0) :
    C ((1+y)⁻¹ ^ l) * taylor y ((1+X)^l) = (1 + C (1+y)⁻¹ * X)^l := by
  rw [C_pow,taylor_pow,map_add,taylor_one,C_1,taylor_X,
    show 1 + (X + C y) = C (1+y) + X by rw [map_add,map_one]; abel,
    ← mul_pow,mul_add,← map_mul,inv_mul_cancel₀ h,map_one]

lemma divide_mul (h : 1+y ≠ 0) (p : K[X]) :
    divide n l y (taylor y ((1+X)^l) * p) = low n p := by
  rw [divide, ← mul_assoc, normalize h, solve_mul (by simp)]

def err (n l : ℕ) (y : K) (i : Fin k) :=
  taylor y (seed l i) - taylor y ((1+X)^l) * lift n l y i

lemma approx (h : 1+y ≠ 0) (i : Fin k) : X^n ∣ err n l y i := by
  let a : K := (1+y)⁻¹ ^ l
  have h' : X^n ∣ C a * err n l y i := by
    rw [err,mul_sub, ← mul_assoc, normalize h,← low_eq_low]
    exact (low_patched (g := 1 + C (1+y)⁻¹ * X) (by simp)).symm
  have := dvd_mul_of_dvd_right h' (C a⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (inv_ne_zero h)),map_one,one_mul] at this

lemma divide_sub (p q : K[X]) :
    divide n l y (p-q) = divide n l y p - divide n l y q := by
  simp [divide,mul_sub,solve_sub]

lemma residue_entry (h : 1+(z+x) ≠ 0) (i j : Fin k) :
    residue k l b x z i j =
      (divide k l (z+x) (taylor z (err (b*k) l x i))).coeff j := by
  rw [err,map_sub,taylor_taylor,taylor_mul,taylor_taylor,divide_sub,divide_mul h,
    coeff_sub,coeff_low,_root_.ite_eq_left j.isLt,residue,Matrix.sub_apply]
  congr 1
  let p := lift (b*k) l x i
  have hd : p.degree < (↑(b*k : ℕ) : WithBot ℕ) := degree_solve
  change _ = (taylor z p).coeff j
  rw [Matrix.sum_apply,← low_self hd, low, slot_sum, map_sum, finsetSum_coeff]
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply,map_sum,finsetSum_coeff]
  refine sum_congr rfl fun r _ => ?_
  rw [← C_mul_X_pow_eq_monomial, taylor_mul,taylor_C,coeff_C_mul]; rfl

lemma seed_fit (i : Fin k) : v.Fits (seed l i) (l*v.H) := by
  unfold seed
  simpa using (((v.one_fit.add v.X_fit).pow l).mul (v.X_fit.pow i.val)).low_bound (k := k)

lemma exit_bound (hz : v.av z ≤ exp t) (ht : 0 ≤ t)
    (c : Fin b) (j i : Fin k) :
    v.av (exitMat k z c i j) ≤ exp (b*k*(t + 2*v.H)) := by
  have hd : (X^(slot c i) : K[X]).natDegree ≤ b*k := by simpa using (slot_lt c i).le
  simpa [exitMat] using ((v.X_fit.pow _).taylor_bound hd ht hz).coeff j

lemma y_bound (ht : v.av (1+y) = exp t) :
    v.av y ≤ exp (t⁺+v.H) := by
  have h := (((v.C_fit ht.le).mono (le_posPart t)).sub (v.one_fit.mono (posPart_nonneg t))).coeff 0
  simpa using h

section Finite

variable (hv : v.H = 0)
include hv

lemma divide_fit (ht : v.av (1+y) = exp t) {p : K[X]} (hp : v.Fits (low n p) s) :
    v.Fits (divide n l y p) (s - l*t + n*t⁻) := by
  have h : v.av ((1+y)⁻¹) ≤ exp (-t) := by rw [map_inv₀,ht,exp_neg]
  have h1 := v.C_fit h
  have h2 : v.Fits (C (1+y)⁻¹ * X) (t⁻) := (h1.mul v.X_fit).mono (by
    rw [add_zero]; exact le_posPart _)
  unfold divide
  rw [← solve_low, ← low_mul low_low, solve_low, C_pow]
  apply (Gauge.solve_fit (((h1.pow l).mul hp).low_bound)
    ((v.one_fit.mono (negPart_nonneg t)).add h2)
    (add_nonneg (negPart_nonneg t) v.H_nn)).mono
  exact le_of_eq (by rw [hv]; ring)

lemma translated (ht : v.av (1+y) = exp t) (i : Fin k) :
    v.Fits (taylor y (seed l i)) (k*t⁺) := by
  simpa [hv] using ((seed_fit (l := l) v i).taylor_bound natDegree_low
    (add_nonneg (posPart_nonneg t) v.H_nn) (y_bound v ht))

lemma lift_finite (ht : v.av (1+y) = exp t) (i : Fin k) :
    v.Fits (lift n l y i) (k*t⁺ - l*t + n*t⁻) :=
  divide_fit v hv ht (translated v hv ht i).low_bound

lemma err_fit (ht : v.av (1+x) = exp 0) (i : Fin k) :
    v.Fits (err n l x i) 0 := by
  have h : v.Fits (taylor x ((1+X)^l) * lift n l x i) 0 := by
    rw [taylor_pow,map_add,taylor_X,taylor_one,add_left_comm,← map_add]
    simpa [hv] using (((v.X_fit.add (v.C_fit ht.le)).pow l).mul
      (lift_finite (l := l) (n := n) v hv ht i))
  have g := translated (l := l) v hv ht i
  simp at g
  simpa [err,hv] using g.sub h

lemma residue_bound (hs : 0 < s) (hx : v.av x ≤ exp (-s)) (hz : v.av z ≤ exp (-s)) (i j : Fin k) :
    v.av (residue k l b x z i j) ≤ exp (-((b*k-k)*s)) := by
  have eq (y) (hy : v.av y ≤ exp (-s)) : v.av (1+y) = exp 0 := by
    rw [(v.ultra hv).add_eq_left_of_lt v.av.map_neg,map_one,exp_zero]
    rw [map_one]; exact hy.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have f := eq (z+x) ((v.ultra hv z x).trans (max_le hz hx))
  rw [residue_entry (v.av.pos_iff.mp (f.symm ▸ exp_pos _))]
  have hx' : 1+x ≠ 0 := v.av.pos_iff.mp ((eq x hx).symm ▸ exp_pos _)
  simpa [hv] using
    (divide_fit (l := l) (n := k) v hv f
      (v.close_low (err_fit (n := b*k) (l := l) v hv (eq _ hx) i)
        le_rfl (approx hx' i) hs.le hz)).coeff j

end Finite

section Infinite

variable (hv : v.H = 1) (σ : K →+* ℂ) (hσ : ∀ x, v.av x = ‖σ x‖)

include hv hσ in
lemma seed_circle (i : Fin k) (ht : 0 ≤ t) {w : ℂ} (hw : ‖w‖ ≤ exp t) :
    ‖((seed l i).map σ).eval w‖ ≤ exp (l+k*t) := by
  let p := (seed l i).map σ
  have hd : p.natDegree ≤ k := natDegree_map_le.trans natDegree_low
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),exp_add,exp_nat_mul]
  have h := (seed_fit (l := l) v i).total hv (range (k+1))
  rw [hv,mul_one] at h
  apply (norm_sum_le ..).trans
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg (exp_pos t).le k)).trans' ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  dsimp only [p]
  rw [norm_mul,norm_pow,coeff_map,hσ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hw j).trans
    (pow_le_pow_right₀ (one_le_exp ht) (Nat.lt_succ_iff.mp (mem_range.mp hj)))

include hv hσ in
lemma lift_arch (ht : v.av (1+y) = exp t) (hb : 2 ≤ exp t) {j : ℕ} (hj : j < n)
    (i : Fin k) :
    v.av ((lift n l y i).coeff j) ≤ exp (l + k*(t+1) - l*(t-1)) := by
  have nn : 0 ≤ t := one_le_exp_iff.mp (by linarith only [hb])
  have h := Polynomial.map_dvd σ (approx (l := l) (n := n)
    (v.av.pos_iff.mp (ht.symm ▸ exp_pos _)) i)
  rw [err,Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_mul] at h
  rw [hσ,map_add,map_one] at ht
  have den (z : ℂ) (hz : ‖z‖ ≤ 1) :
      exp (l*(t-1)) ≤ ‖((taylor y ((1+X)^l)).map σ).eval z‖ := by
    rw [exp_nat_mul,map_taylor,taylor_eval,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_one,map_X,eval_pow,eval_add,eval_one,eval_X,norm_pow]
    apply pow_le_pow_left₀ (exp_pos _).le
    have h := norm_sub_le (1+(z+σ y)) z
    rw [show 1+(z+σ y)-z = 1+σ y by abel,ht] at h
    rw [exp_sub]
    exact (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) Gauge.two_exp).trans
      (by linarith only [h,hb,hz])
  rw [hσ,← coeff_map,← mul_one ‖_‖]
  nth_rw 1 [← one_pow j]
  apply cauchy_quotient zero_lt_one h (fun z hz =>
    norm_pos_iff.mp ((exp_pos _).trans_le (den z hz))) _ hj
  intro z hz
  rw [exp_sub]
  refine div_le_div₀ (exp_pos _).le ?_ (exp_pos _) (den z hz.le)
  rw [map_taylor,taylor_eval]
  apply seed_circle v hv σ hσ i (by positivity)
  have h := norm_sub_le (1+σ y) 1
  rw [add_sub_cancel_left,ht,norm_one] at h
  apply (norm_add_le ..).trans
  rw [exp_add,hz]
  linarith only [h,hb,mul_le_mul_of_nonneg_left Gauge.two_exp (exp_pos t).le]

end Infinite

lemma lift_bound (ht : v.av (1+y) = exp t)
    (ha : v.H = 1 → 2 ≤ exp t ∧ ∃ σ : K →+* ℂ, ∀ x, v.av x = ‖σ x‖)
    {j : ℕ} (hj : j < n) (i : Fin k) :
    v.av ((lift n l y i).coeff j) ≤ exp (k*t⁺ - l*t + n*t⁻ + (k+2*l)*v.H) := by
  rcases v.cases with hv|hv
  · rw [hv,mul_zero,add_zero]
    exact (lift_finite v hv ht i).coeff j
  obtain ⟨hh,σ,hσ⟩ := ha hv
  have nn : 0 ≤ t := one_le_exp_iff.mp (by linarith only [hh])
  rw [hv,posPart_eq_self.mpr nn,negPart_eq_zero.mpr nn]
  exact (lift_arch v hv σ hσ ht hh hj i).trans_eq (by ring_nf)

end BSD.P2.Detection.Router

end OAI.NumberTheory.BirchSwinnertonDyer
