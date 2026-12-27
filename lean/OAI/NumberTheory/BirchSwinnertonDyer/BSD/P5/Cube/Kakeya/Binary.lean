module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Patches

/-!
Affine binary strip family (adapted from Keich).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

def σ : ℝ := 1/32768
lemma σ_pos : 0 < σ := by unfold σ; norm_num

namespace Fan

def depth (N : ℕ) := 2*N+1
def size (N : ℕ) := 2^(depth N)
def thickness (N : ℕ) := σ / size N

lemma size_pos (N : ℕ) : 0 < size N := by unfold size; positivity

lemma thickness_pos (N : ℕ) : 0 < thickness N := div_pos σ_pos (by exact_mod_cast size_pos N)

def digits (q : ℕ → Line) : ℕ → ℕ → ℕ → Line
| 0, _, _ => 0
| n+1, j, i => if i < 2^n then (1/2:ℝ) • digits q n (j+1) i
  else (1/2:ℝ) • (q j + digits q n (j+1) (i-2^n))

section
variable {q : ℕ → Line} {z : ℝ}

private lemma max_digits (hq : ∀ j, σ ≤ q j z) (down : ∀ j, q (j+1) z ≤ q j z)
    (n j i : ℕ) :
    0 ≤ digits q n j i z ∧ digits q n j i z ≤ q j z - σ / 2^n := by
  induction n generalizing j i with
  | zero => simpa [digits] using hq j
  | succ n ih =>
    rw [digits,pow_succ, ← div_div]
    split <;> simp <;> constructor <;>
      linarith only [ih (j+1) i, ih (j+1) (i-2^n), hq j, down j, σ_pos]

private lemma ordered_digits (hq : ∀ j, σ ≤ q j z) (down : ∀ j, q (j+1) z ≤ q j z)
    (n j : ℕ) {i k : ℕ} (hi : i < k) (hk : k < 2^n) :
    digits q n j i z + σ / 2^n ≤ digits q n j k z := by
  induction n generalizing i k j with
  | zero => simp at hk; omega
  | succ n ih =>
    rw [pow_succ] at hk
    rw [digits,digits,pow_succ, ← div_div]
    split_ifs with a b b <;> simp
    · linarith only [ih (j+1) hi b]
    · linarith only [(max_digits hq down n (j+1) i).2, down j,
        (max_digits hq down n (j+1) (k-2^n)).1]
    · omega
    · linarith only [ih (j+1) (show i-2^n < k-2^n by omega) (by omega)]

private lemma tail_digits {r : ℝ} (hr : 0 ≤ r)
    (step : ∀ j, |q (j+1) z| ≤ |q j z| + r)
    (n j i : ℕ) : |digits q n j i z| ≤ |q j z| + r := by
  induction n generalizing j i with
  | zero => simp [digits]; positivity
  | succ n ih =>
    rw [digits]
    split <;> simp
    · linarith only [ih (j+1) i, step j, abs_nonneg (q j z)]
    · rw [← mul_add, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
      linarith only [ih (j+1) (i-2^n), step j,
        abs_add_le (q j z) (digits q n (j+1) (i-2^n) z)]

private def swarm (q : ℕ → Line) (z : ℝ) (n j : ℕ) (p A : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range (2^n),
    Ioc (p + A * digits q n j i z) (p + A * (digits q n j i z + σ / 2^n))

private lemma scatter (n j : ℕ) (p A : ℝ) :
    swarm q z (n+1) j p A ⊆
      swarm q z n (j+1) p (A/2) ∪ swarm q z n (j+1) (p+A/2*q j z) (A/2) := by
  apply iUnion₂_subset
  intro i hi
  rw [Finset.mem_range,pow_succ] at hi
  rw [digits,pow_succ, ← div_div]
  split
  next h =>
    apply Subset.trans _ subset_union_left
    refine Subset.trans ?_ (subset_biUnion_of_mem (Finset.mem_range.mpr h))
    apply Eq.subset
    congr 1 <;> simp <;> ring
  next h =>
    apply Subset.trans _ subset_union_right
    refine Subset.trans ?_ (subset_biUnion_of_mem (Finset.mem_range.mpr
      (show i-2^n < 2^n by omega)))
    apply Eq.subset
    congr 1 <;> simp <;> ring

private lemma leak_digits {r : ℝ} (hr : 0 ≤ r)
    (step : ∀ j, |q (j+1) z| ≤ |q j z| + r)
    {k n j : ℕ} (hk : k ≤ n) (near : |q (j+k) z| ≤ r)
    (p A : ℝ) (hA : 0 ≤ A) :
    volume (swarm q z n j p A) ≤ ENNReal.ofReal (A * (4*r + σ/2^(n-k))) := by
  induction k generalizing n j p A with
  | zero =>
    rw [Nat.add_zero] at near
    have h : swarm q z n j p A ⊆ Ioc (p+A*(-(2*r))) (p+A*(2*r+σ/2^n)) := by
      apply iUnion₂_subset
      intro i _
      have d := abs_le.mp (tail_digits hr step n j i)
      exact Ioc_subset_Ioc (by gcongr; linarith) (by gcongr; linarith)
    rw [Nat.sub_zero]
    refine (measure_mono h (μ := volume)).trans_eq ?_
    rw [Real.volume_Ioc]
    congr 1
    ring
  | succ k ih =>
    obtain _|n := n
    · omega
    rw [show j + (k+1) = j+1+k by omega] at near
    have price (p) := ih (Nat.le_of_succ_le_succ hk) near p (A/2) (by positivity)
    refine (measure_mono (scatter ..)).trans ((measure_union_le ..).trans
      ((add_le_add (price _) (price _)).trans_eq ?_))
    have := σ_pos
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Nat.succ_sub_succ]
    congr 1
    ring

end

def first : Line :=
  (1/4:ℝ) • (AffineMap.id ℝ ℝ + constant (1/32))

def last : Line :=
  (1/256:ℝ) • (constant (33/32) - AffineMap.id ℝ ℝ)

def ladder (N j : ℕ) :=
  first + (((min j N:ℕ) : ℝ) / N) • (last - first)

def floor (N : ℕ) := digits (ladder N) (depth N) 0

variable {N : ℕ} {z : ℝ}

private lemma first_eq (z : ℝ) : first z = (z+1/32)/4 := by simp [first]; ring
private lemma last_eq (z : ℝ) : last z = (33/32-z)/256 := by simp [last]; ring

private lemma at_zero (N) : ladder N 0 z = first z := by simp [ladder]

private lemma to_last (hN : 0 < N) (j : ℕ) (hj : N ≤ j) :
    ladder N j z = last z := by
  have : (N:ℝ) ≠ 0 := by positivity
  rw [ladder,min_eq_right hj, div_self this, one_smul, add_sub_cancel]

private lemma diff (N j : ℕ) :
    ladder N (j+1) z = ladder N j z +
      if j < N then (last z-first z)/N else 0 := by
  unfold ladder
  split
  next h =>
    rw [min_eq_left h, min_eq_left h.le]
    simp
    ring
  next h =>
    rw [min_eq_right (by omega),min_eq_right (by omega),add_zero]

lemma pack (hN : 0 < N) (hz : z ∈ Icc (0:ℝ) 1) :
    (∀ i, 0 ≤ floor N i z ∧ floor N i z + thickness N ≤ 1/2) ∧
    (∀ i k, i < k → k < size N → floor N i z + thickness N ≤ floor N k z) := by
  have down (j) : ladder N (j+1) z ≤ ladder N j z := by
    rw [diff]
    split
    · rw [last_eq,first_eq]
      apply add_le_of_nonpos_right
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) (by positivity)
    · simp
  have hq (j) : σ ≤ ladder N j z := by
    have mono : Antitone (fun i => ladder N i z) := antitone_nat_of_succ_le down
    have he : ladder N (max j N) z ≤ ladder N j z := mono (le_max_left ..)
    rw [to_last hN _ (le_max_right ..), last_eq] at he
    unfold σ
    linarith [hz.2]
  simp only [thickness, size, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro i
    have h := max_digits hq down (depth N) 0 i
    rw [at_zero,first_eq] at h
    unfold floor
    exact ⟨h.1,by linarith [hz.2]⟩
  · exact fun _ _ hi hk => ordered_digits hq down _ _ hi hk

variable {L : ℝ}

private lemma abs_step (N : ℕ) (hL : 1 ≤ L) (hz : |z| ≤ L) (j : ℕ) :
    |ladder N (j+1) z - ladder N j z| ≤ L/N := by
  have := abs_le.mp hz
  have : 0 ≤ L := by linarith
  rw [diff,add_sub_cancel_left]
  split
  · rw [first_eq,last_eq,abs_div, Nat.abs_cast]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    positivity

private lemma step (N : ℕ) (hL : 1 ≤ L) (hz : |z| ≤ L) (j : ℕ) :
    |ladder N (j+1) z| ≤ |ladder N j z| + L/N := by
  have := abs_le.mp (abs_step N hL hz j)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (le_refl |ladder N j z|)]

lemma width (hN : 0 < N) (hL : 1 ≤ L) (hz : |z| ≤ L) (i) :
    -(2*L) ≤ floor N i z ∧ floor N i z + thickness N ≤ 2*L := by
  have : 0 ≤ L := by linarith
  have h := tail_digits (by positivity) (step N hL hz) (depth N) 0 i
  rw [at_zero,first_eq] at h
  have : L/N ≤ L := div_le_self (by linarith) (by exact_mod_cast hN)
  have : thickness N ≤ σ := div_le_self σ_pos.le (by exact_mod_cast size_pos N)
  unfold σ at this
  have : |(z+1/32)/4| ≤ L/2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hz]
  unfold floor
  constructor <;> linarith [abs_le.mp h]

private lemma cross {r : ℝ} (hr : 0 ≤ r) (f : ℕ → ℝ) (N : ℕ)
    (step : ∀ j, |f (j+1) - f j| ≤ r)
    (h : (f 0 ≤ 0 ∧ 0 ≤ f N) ∨ (0 ≤ f 0 ∧ f N ≤ 0)) :
    ∃ k ≤ N, |f k| ≤ r := by
  induction N with
  | zero =>
    refine ⟨0,le_rfl, abs_le.mpr ?_⟩
    grind
  | succ N ih =>
    by_cases hn : (f 0 ≤ 0 ∧ 0 ≤ f N) ∨ (0 ≤ f 0 ∧ f N ≤ 0)
    · obtain ⟨k,hk,hk'⟩ := ih hn
      exact ⟨k,by omega,hk'⟩
    refine ⟨N+1,le_rfl,abs_le.mpr ?_⟩
    have := abs_le.mp (step N)
    grind

lemma leak (hN : 0 < N) (hL : 1 ≤ L) (hz : |z| ≤ L)
    (out : z ≤ -1/32 ∨ 33/32 ≤ z)
    (p A : ℝ) (hA : 0 ≤ A) :
    volume (⋃ i ∈ Finset.range (size N), Ioc (p+A*floor N i z)
      (p+A*(floor N i z + thickness N))) ≤ ENNReal.ofReal (A * (5*L/N)) := by
  have : 0 ≤ L := by linarith
  have hr : 0 ≤ L/N := by positivity
  obtain ⟨k,hk,h⟩ := cross hr (fun j => ladder N j z) N (abs_step N hL hz) (by
    rw [at_zero,to_last hN _ le_rfl,first_eq,last_eq]
    grind)
  have dep : N ≤ depth N-k := by unfold depth; omega
  have e : σ / 2^(depth N-k) ≤ L/N := by
    apply div_le_div₀ (by linarith) (by unfold σ; linarith) (by positivity)
    apply le_trans _ (pow_le_pow_right₀ (by norm_num) dep)
    exact_mod_cast Nat.lt_two_pow_self.le
  simp only [thickness,size,Nat.cast_pow,Nat.cast_ofNat]
  apply (leak_digits hr (step N hL hz) (show k ≤ depth N by omega) (j:=0) (by simpa)
     p A hA).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hA
  rw [mul_div_assoc]
  linarith only [e]

end Fan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
