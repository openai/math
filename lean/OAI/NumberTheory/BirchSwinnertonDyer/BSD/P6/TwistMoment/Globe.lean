module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Breeze

/-!
# Weight two global data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open scoped Classical ComplexConjugate

/-- Information used to continue the completed L-series
and prove convexity for a primitive twist.
Normalization: a(n) = classical coefficient / √n. -/
structure Globe where
  N : ℕ+
  a : ℕ+ → ℂ
  det : Nat.Primes → ℂ
  one : a 1 = 1
  mult {m n : ℕ+} (h : m.Coprime n) : a (m*n) = a m * a n
  hecke (p : Nat.Primes) (k : ℕ) :
    a (pp p ^ (k+2)) =
      a (pp p) * a (pp p ^ (k+1)) - det p * a (pp p ^ k)
  growth : ∃ C, ∀ n, Tab (a n) (C + ht n / 2)
  root : ℂ
  root_norm : ‖root‖ = 1
  f : ℝ → ℂ
  qexp {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => a n * cexp (ht n/2) * cexp (-2*π*n*y)) (f y)
  fricke {y : ℝ} (hy : 0 < y) :
    f (1 / (N*y)) = root * N * y^2 * conj (f y)

namespace Setup

variable (s : Setup)

/-- Twist data. -/
structure Spins (q : ℕ+) (t : Setup) : Prop where
  level : t.N = s.N * q^2
  coeff (n) : t.L n = s.L n * chi q n
  sign : (t.root : ℂ) = s.root * chi q (-s.N)

/-- Good-prime indicator. -/
def bright (p : Nat.Primes) : ℂ := if (pp p).Coprime s.N then 1 else 0

variable (p : Nat.Primes)
lemma recBoth' (k r : ℕ) :
    s.L (pp p ^ (k+1) * pp p ^ (r+1)) =
      s.L (pp p ^ (k+1)) * s.L (pp p ^ (r+1)) -
      s.bright p * (s.L (pp p ^ k) * s.L (pp p ^ r)) := by
  let i : Fork (pp p ^ (k+1)) (pp p ^ (r+1)) :=
    ⟨1,_,_,one_mul _,one_mul _⟩
  let j : Fork (pp p ^ (k+1)) (pp p ^ (r+1)) :=
    ⟨pp p,_,_, (pow_succ' _ _).symm, (pow_succ' _ _).symm⟩
  have h : i ≠ j := fun e => p.prop.ne_one
    (congrArg PNat.val (congrArg Fork.d e.symm))
  have mobp : mob (pp p) = -1 := by
    simp [mob, pp, ArithmeticFunction.moebius_apply_prime p.prop]
  rw [← (s.inverted ..).tsum_eq, tsum_eq_sum (s := {i,j})]
  · rw [Finset.sum_pair h]
    simp [i,j,mobp,bright,sub_eq_add_neg,ite_mul]
    split <;> simp
  · intro l hl
    by_cases hm : mob l.d = 0
    · rw [hm,zero_mul]
    exfalso
    have hd : l.d.val ∣ p.val := ((mob_squarefree hm).dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp
      (PNat.dvd_iff.mp (dv l.fst))
    apply hl
    rcases (Nat.dvd_prime p.prop).mp hd with hd|hd
    · have eq : l = i := Fork.ext (PNat.coe_inj.mp hd)
      simp [eq]
    · have eq : l = j := Fork.ext (PNat.coe_inj.mp hd)
      simp [eq]

lemma recOne' (k : ℕ) :
    s.L (pp p ^ (k+2)) = s.L (pp p ^ (k+1)) * s.L (pp p) - s.bright p * s.L (pp p ^ k) := by
  have h := s.recBoth' p k 0
  rw [← pow_add] at h
  simpa [s.one] using h

lemma ray_qexp {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => s.L n * cexp (ht n/2) * cexp (-2*π*n*y)) (s.f (Complex.I*y)) := by
  refine (s.qexp (by simpa)).congr_fun fun n => ?_
  congr 2
  linear_combination -2*(π : ℂ)*n*y * Complex.I_sq

lemma ray_real {y : ℝ} (hy : 0 < y) : conj (s.f (Complex.I*y)) = s.f (Complex.I*y) := by
  have h := s.ray_qexp hy
  refine (h.map (starRingEnd ℂ) (by fun_prop)).unique (h.congr_fun ?_)
  intro n
  have real : conj (s.L n) = s.L n := Complex.ext (by simp) (by simp [s.real])
  simp [real, ← Complex.exp_conj,map_ofNat]

def globe : Globe where
  N := s.N
  a := s.L
  det := s.bright
  one := s.one
  mult := s.mult
  hecke p k := (s.recOne' p k).trans (by ring)
  growth := by
    obtain ⟨C,h⟩ := s.growth (1/2) (by norm_num)
    exact ⟨C,fun n => (h n).mono (by linarith)⟩
  root := s.root
  root_norm := by rcases s.root_pm with h|h <;> simp [h]
  f y := s.f (Complex.I*y)
  qexp := s.ray_qexp
  fricke {y} hy := by
    rw [s.ray_real hy, s.fricke (z := Complex.I*y) (by simpa) ?_, mul_pow,Complex.I_sq]
    · ring
    · push_cast
      field_simp
      rw [Complex.I_sq, neg_div]


@[simp] lemma globe_N : s.globe.N = s.N := rfl
@[simp] lemma globe_a : s.globe.a = s.L := rfl
@[simp] lemma globe_root : s.globe.root = s.root := rfl
@[simp] lemma globe_det : s.globe.det = s.bright := rfl

end Setup


namespace Globe

variable (G : Globe) (p : Nat.Primes) {r : ℝ}

/-- Pointwise growth with an arbitrary epsilon loss. -/
def TypeAt (r : ℝ) :=
  ∀ q : ℝ, r < q → ∃ C, ∀ n, Tab (G.a n) (C + q * ht n)

lemma crude : G.TypeAt (1/2) := by
  obtain ⟨C,h⟩ := G.growth
  exact fun q hq => ⟨C,fun n => (h n).mono
    (by linarith [mul_le_mul_of_nonneg_right hq.le (ht_nonneg n)])⟩

/-! ## Local parameters -/

structure Pair where
  α : ℂ
  β : ℂ
  trace : G.a (pp p) = α + β
  det : G.det p = α*β

def pair : G.Pair p :=
  let t := G.a (pp p)/2
  let d := (t^2-G.det p)^(1/2 : ℂ)
  have hd : d^2 = t^2-G.det p := by
    unfold d
    rw [← Complex.cpow_mul_nat]
    norm_num
  ⟨t+d,t-d,by unfold t; ring,by linear_combination hd⟩

variable {G p}

lemma Pair.eqn (P : G.Pair p) (k : ℕ) :
    G.a (pp p ^ (k+1)) = P.α ^ (k+1) + P.β * G.a (pp p ^ k) := by
  induction k with
  | zero => simp [P.trace,G.one]
  | succ k ih =>
    rw [G.hecke,P.trace,P.det]
    linear_combination P.α * ih


lemma Pair.tab_α (P : G.Pair p) (h : G.TypeAt r) : Tab P.α (r * ht (pp p)) := by
  by_contra bad
  have hp := pp_growth p
  have pos : 0 < ‖P.α‖ := (Real.exp_pos _).trans (lt_of_not_ge bad)
  obtain ⟨q,hq,hq'⟩ := exists_between (show r < Real.log ‖P.α‖ / ht (pp p) from
    (lt_div_iff₀ hp).mpr ((Real.lt_log_iff_exp_lt pos).mpr (lt_of_not_ge bad)))
  obtain ⟨C,hC⟩ := h q hq
  have gap : 0 < Real.log ‖P.α‖ - q * ht (pp p) :=
    sub_pos.mpr ((lt_div_iff₀ hp).mp hq')
  let D := max (C + q * ht (pp p)) (C + ‖P.β‖)
  obtain ⟨k,hk⟩ := exists_nat_gt
    ((Real.log 2 + D - Real.log ‖P.α‖)/(Real.log ‖P.α‖ - q * ht (pp p)))
  have w : Tab (P.α ^ (k+1)) (Real.log 2 + (D + (k:ℝ)*q*ht (pp p))) := by
    rw [eq_sub_of_add_eq (P.eqn k).symm]
    rw [sub_eq_add_neg]
    refine ((hC _).mono ?_).add ((((tab_self _).mul (hC _)).neg).mono ?_)
    · rw [ht_pow]; push_cast
      linarith [show C + q * ht (pp p) ≤ D from le_max_left ..]
    · rw [ht_pow]
      linarith [show C + ‖P.β‖ ≤ D from le_max_right ..]
  rw [Tab,norm_pow,← Real.log_le_iff_le_exp (by positivity),Real.log_pow] at w
  push_cast at w
  linarith [(div_lt_iff₀ gap).mp hk]

lemma Pair.tab_β (P : G.Pair p) (h : G.TypeAt r) : Tab P.β (r * ht (pp p)) :=
  Pair.tab_α ⟨P.β,P.α,by rw [add_comm,P.trace],by rw [mul_comm,P.det]⟩ h

lemma divisor (h : G.TypeAt r) (n : ℕ+) :
    ‖G.a n‖ ≤ dd n * rexp (r * ht n) := by
  induction n using on_prime_parts with
  | one => simp [G.one,dd_one]
  | mult a b hc u v =>
    rw [G.mult hc, norm_mul, dd_mult hc, ht_mul, mul_add,Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul u v (norm_nonneg _) (mul_nonneg (dd_nonneg _) (Real.exp_nonneg _))
  | prime p k hk =>
    rw [dd_prime, ht_pow, mul_left_comm, Real.exp_nat_mul]
    clear hk
    let P := G.pair p
    induction k with
    | zero => simp [G.one]
    | succ k ih =>
      rw [P.eqn]
      refine (norm_add_le ..).trans ?_
      rw [norm_pow,norm_mul]
      refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (P.tab_α h).le _)
        (mul_le_mul (P.tab_β h).le ih (norm_nonneg _) (Real.exp_nonneg _))).trans ?_
      push_cast
      exact le_of_eq (by ring)


lemma uniform_growth {q : ℝ} (hq : 1/2 < q) :
    ∃ C, ∀ (G : Globe) n, Tab (G.a n) (C + q * ht n) := by
  obtain ⟨C,h⟩ := tau_exp (sub_pos.mpr hq)
  refine ⟨C,fun G n => (divisor G.crude n).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (h n) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]; exact le_of_eq (by ring_nf)

end Globe

lemma Setup.globe_type (s : Setup) : s.globe.TypeAt 0 :=
  fun q h => s.growth q h

lemma Setup.divisor (s : Setup) (n : ℕ+) : ‖s.L n‖ ≤ dd n := by
  simpa using Globe.divisor s.globe_type n

/-- Primes dividing M left aside, diagonal family. -/
def Globe.Shadows (G : Globe) (s : Setup) :=
  ∀ n : ℕ+, n.Coprime s.M0 → ‖G.a n‖ ≤ ‖s.L n‖

lemma Setup.Spins.shadows {s t : Setup} {q} (h : s.Spins q t) : t.globe.Shadows s := by
  intro n _
  change ‖t.L n‖ ≤ _
  rw [h.coeff,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using (tab_chi q n).le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
