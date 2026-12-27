module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Gauge
public import Mathlib.Algebra.Polynomial.Div

/-!
# A finite kernel for solving a prefix equation

To divide by `g^l` through the first `k` coefficients (with
`g(0)=1`), use the binomial split of `((1-g)+g)^(l+k)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Polynomial Real

namespace BSD.P2.Collision

variable {K L : Type*} [Field K] [Field L] {p q g : K[X]} {k : ℕ}

def low (k : ℕ) (p : K[X]) : K[X] := ∑ i ∈ range k, monomial i (p.coeff i)

@[simp] lemma coeff_low (p : K[X]) (i) : (low k p).coeff i = if i < k then p.coeff i else 0 := by
  simp [low, finsetSum_coeff, coeff_monomial]

lemma low_eq_low : low k p = low k q ↔ X^k ∣ p-q := by
  rw [X_pow_dvd_iff]
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have := congrArg (fun f : K[X] => f.coeff i) h
    rw [coeff_sub, sub_eq_zero]
    simpa [hi] using this
  · ext i
    rw [coeff_low,coeff_low]
    split
    · simpa [sub_eq_zero] using h i ‹_›
    · rfl

@[simp] lemma low_sub (p q : K[X]) : low k (p-q) = low k p - low k q := by
  ext; simp only [coeff_sub, coeff_low]; split <;> simp

@[simp] lemma low_zero : low k (0 : K[X]) = 0 := by ext; simp

lemma degree_low : (low k p).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi; simp [hi.not_gt]

lemma natDegree_low : (low k p).natDegree ≤ k :=
  natDegree_le_iff_degree_le.mpr degree_low.le

lemma low_self (h : p.degree < k) : low k p = p := by
  rw [degree_lt_iff_coeff_zero] at h
  ext i
  rw [coeff_low]
  split
  · rfl
  · exact (h i (not_lt.mp ‹_›)).symm

@[simp] lemma low_low : low k (low k p) = low k p := low_self degree_low

lemma low_mul (h : low k p = low k q) (g : K[X]) :
    low k (g*p) = low k (g*q) := by
  rw [low_eq_low, ← mul_sub]; exact dvd_mul_of_dvd_right (low_eq_low.mp h) _

@[simp] lemma map_low (φ : K →+* L) (p : K[X]) :
    (low k p).map φ = low k (p.map φ) := by
  ext; simp [coeff_map, apply_ite φ]

def splitter (k l : ℕ) (g : K[X]) :=
  ∑ i ∈ range k, (1-g)^i * g^(k-i) * ((k+l).choose i : K[X])

@[simp] lemma map_splitter (φ : K →+* L) (l : ℕ) (g : K[X]) :
    (splitter k l g).map φ = splitter k l (g.map φ) := by simp [splitter,Polynomial.map_sum]

lemma low_splitter (k l : ℕ) (hg : g.coeff 0 = 1) :
    low k (g^l * splitter k l g) = low k 1 := by
  let f (i : ℕ) := (1-g)^i * g^(k+l-i) * ((k+l).choose i : K[X])
  have all : 1 = ∑ i ∈ range k, f i + ∑ i ∈ range (l+1), f (k+i) := by
    rw [← sum_range_add, ← add_assoc]
    simpa only [sub_add_cancel, one_pow] using add_pow (1-g) g (k+l)
  have low : g^l * splitter k l g = ∑ i ∈ range k, f i := by
    rw [splitter,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [f]
    rw [show k+l-i = k-i+l by omega, pow_add]
    ac_rfl
  symm
  rw [low_eq_low, all, low, add_sub_cancel_left]
  refine dvd_sum fun i hi => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  rw [pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hg])) _) _

/-- Truncated solution of `g^l*q = p` modulo `X^k`. -/
def solve (k l : ℕ) (g p : K[X]) := low k (splitter k l g * p)

/-- A multiple of `g^l` with the same prefix as `p`. -/
def patched (k l : ℕ) (g p : K[X]) := g^l * solve k l g p

variable {l : ℕ}

lemma degree_solve : (solve k l g p).degree < k := degree_low

lemma solve_low : solve k l g (low k p) = solve k l g p := low_mul low_low _

lemma low_patched (hg : g.coeff 0 = 1) : low k (patched k l g p) = low k p := by
  rw [patched, solve, low_mul low_low, ← mul_assoc, mul_comm _ p,
    low_mul (low_splitter k l hg), mul_one]

lemma solve_mul (hg : g.coeff 0 = 1) : solve k l g (g^l * p) = low k p := by
  rw [solve, ← mul_assoc, mul_comm _ (g^l), mul_comm _ p, low_mul (low_splitter k l hg), mul_one]

lemma solve_sub : solve k l g (p-q) = solve k l g p - solve k l g q := by simp [solve, mul_sub]

lemma degree_patched {d : ℕ} (hg : g.natDegree ≤ d) :
    (patched k l g p).degree < (↑(l*d+k) : WithBot ℕ) := by
  rw [patched]
  by_cases hz : solve k l g p = 0
  · rw [hz,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
  apply lt_of_le_of_lt degree_le_natDegree
  gcongr
  apply lt_of_le_of_lt natDegree_mul_le
  exact Nat.add_lt_add_of_le_of_lt
    (natDegree_pow_le_of_le l hg) ((natDegree_lt_iff_degree_lt hz).mpr degree_solve)

@[simp] lemma map_patched (φ : K →+* L) :
    (patched k l g p).map φ = patched k l (g.map φ) (p.map φ) := by simp [patched,solve]

namespace Gauge

variable {v : Gauge K} {r s : ℝ}

lemma Fits.low_bound (hp : v.Fits p r) : v.Fits (low k p) r := by
  apply hp.dominated; intro i
  rw [coeff_low]
  split
  · exact le_rfl
  · rw [map_zero]; exact v.av.nonneg _

lemma splitter_fit (hg : v.Fits g s) (hs : 0 ≤ s) :
    v.Fits (splitter k l g) (k*s + (3*k+l)*v.H) := by
  have h1 := (v.one_fit.mono hs).sub hg
  have h2 := hg.mono (le_add_of_nonneg_right v.H_nn)
  rw [show k*s + (3*k+l)*v.H = (k*(s+v.H)+(k+l)*v.H)+k*v.H by ring]
  unfold splitter
  apply v.sum_fit _ (by simp)
  intro i hi
  have ha := (h1.pow i).mul (h2.pow (k-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (mem_range.mp hi).le] at ha
  apply ha.mul
  simpa using v.C_fit (v.av_choose (k+l) i)

lemma solve_fit (hp : v.Fits (low k p) r) (hg : v.Fits g s) (hs : 0 ≤ s) :
    v.Fits (solve k l g p) (r + k*s + (3*k+l)*v.H) := by
  rw [← solve_low, add_assoc, add_comm r]
  exact ((splitter_fit hg hs).mul hp).low_bound

lemma patched_fit (hp : v.Fits (low k p) r) (hg : v.Fits g s) (hs : 0 ≤ s) :
    v.Fits (patched k l g p) (r + (k+l)*s + (3*k+l)*v.H) := by
  unfold patched
  convert (hg.pow l).mul (solve_fit (l := l) hp hg hs) using 1
  ring

lemma low_fit (v : Gauge K) (h : ∀ i < k, v.av (p.coeff i) ≤ exp r) :
    v.Fits (low k p) (r + k*v.H) := by
  apply v.of_coeff _ natDegree_low
  intro i
  rw [coeff_low]
  split
  · exact h i ‹_›
  · rw [map_zero]; exact (exp_pos _).le

lemma close_low (v : Gauge K) (hp : v.Fits p r) {d : ℕ} (hd : p.natDegree ≤ d)
    (hz : X^l ∣ p) (hs : 0 ≤ s) {a : K} (ha : v.av a ≤ exp (-s)) :
    v.Fits (low k (taylor a p)) (r - ((l:ℝ)-k)*s + 2*d*v.H + k*v.H) := by
  apply v.low_fit
  intro i hi
  refine (v.close hp.coeff hd (X_pow_dvd_iff.mp hz) hs ha i).trans (exp_le_exp.mpr ?_)
  gcongr

end Gauge
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
