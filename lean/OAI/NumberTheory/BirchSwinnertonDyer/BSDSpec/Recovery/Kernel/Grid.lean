module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
## The interpolation grid

All integer log times up to index T, both signs (log 1 once), each split
into equally spaced points for all differences of shifts.
`node b n T k` reads the kth, translated so the center target log n
with no shift lands at 0.

We also include one extra point per group to simplify indexing.
No points if shifts don't fit. Separated even on malformed input.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel


def slots (b T : ℕ) : ℕ := b / (8192 * T)

def shift (b i : ℕ) : ℝ := i * 512 / b

variable {b n T i : ℕ}

theorem slots_pos (hT : 0 < T) (hb : 8192 * T ≤ b) : 0 < slots b T :=
  Nat.div_pos hb (by positivity)

theorem slots_le (b T : ℕ) : slots b T * (8192 * T) ≤ b :=
  Nat.div_mul_le_self _ _

theorem slots_lower (hT : 0 < T) : b < (slots b T + 1) * (8192 * T) :=
  (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8192 * T)).mp (Nat.lt_succ_self _)

theorem slots_le_b (b T : ℕ) : slots b T ≤ b := Nat.div_le_self ..

theorem shift_nonneg (b i : ℕ) : 0 ≤ shift b i := by unfold shift; positivity

theorem shift_le (hT : 0 < T) (hi : i < slots b T) : shift b i ≤ 1 / (16 * T) := by
  have : 0 < b := Nat.zero_le i |>.trans_lt hi |>.trans_le (slots_le_b _ _)
  unfold shift
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  nlinarith [slots_le b T]

def run (b T : ℕ) := 2 * slots b T

def nodes (b T : ℕ) := (2 * T - 1) * run b T

/-- Increasing list of ±log m. -/
def clock (T q : ℕ) : ℝ :=
  Real.log (1 + ((q - (T-1) : ℕ) : ℝ)) - Real.log (1 + ((T - 1 - q : ℕ) : ℝ))

def node (b n T k : ℕ) : ℝ :=
  clock T (k / run b T) - Real.log n +
    shift b (k % run b T) - shift b (slots b T)

def center (b n T : ℕ) : ℕ :=
  (T - 1 + (n - 1)) * run b T + slots b T

private theorem clock_pos (m T : ℕ) (hm : 0 < m) :
    clock T (T - 1 + (m - 1)) = Real.log m := by
  unfold clock
  rw [show T - 1 - (T - 1 + (m - 1)) = 0 by omega,
    Nat.add_sub_cancel_left]
  rw [show 1 + ((m-1 : ℕ) : ℝ) = m by norm_cast; omega]
  simp

private theorem clock_neg (m T : ℕ) (hm : 0 < m) (h : m ≤ T) :
    clock T (T - m) = -Real.log m := by
  unfold clock
  rw [show T - m - (T - 1) = 0 by omega, show T - 1 - (T-m) = m-1 by omega,
    show 1 + ((m-1 : ℕ) : ℝ) = m by norm_cast; omega]
  simp

private theorem gap {s t T : ℝ} (hs : 0 < s) (hst : s ≤ t) (h : t ≤ T) :
    t - s ≤ T * (Real.log t - Real.log s) := by
  have ht := hs.trans_le hst
  rw [← Real.log_div ht.ne' hs.ne']
  have hg := Real.one_sub_inv_le_log_of_pos (show 0 < t / s by positivity)
  rw [inv_div] at hg
  calc
    t - s = t * (1 - s / t) := by field_simp
    _ ≤ T * Real.log (t/s) :=
      mul_le_mul h hg (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (ht.le.trans h)

private theorem clock_gap {q r : ℕ} (h : q ≤ r) (hr : r < 2*T - 1) :
    r - (q : ℝ) ≤ T * (clock T r - clock T q) := by
  have h₁ := gap (T := (T : ℝ)) (s := 1 + ((q - (T-1) : ℕ) : ℝ))
    (t := 1 + ((r - (T-1) : ℕ) : ℝ)) (by positivity) (by norm_cast; omega) (by norm_cast; omega)
  have h₂ := gap (T := (T : ℝ)) (s := 1 + ((T-1-r : ℕ) : ℝ))
    (t := 1 + ((T-1-q : ℕ) : ℝ)) (by positivity) (by norm_cast; omega) (by norm_cast; omega)
  have h₃ (k : ℕ) : (k : ℝ) + ((T-1-k : ℕ) : ℝ) = ((T-1 : ℕ) : ℝ) + ((k-(T-1) : ℕ) : ℝ) :=
    by norm_cast; omega
  unfold clock
  linarith [h₃ q, h₃ r]

/-- Nodes separated by at least step 512/b. -/
theorem node_gap {k l : ℕ} (h : k ≤ l) (hl : l < nodes b T) (n : ℕ) :
    512 * (l - (k : ℝ)) ≤ b * (node b n T l - node b n T k) := by
  let w := run b T
  have hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
    change l < _ * w at hl
    rw [hz, mul_zero] at hl; omega
  have hb : (0:ℝ) < b := by
    have := slots_le_b b T
    unfold w run at hw
    exact_mod_cast (show 0 < b by omega)
  let q := k / w
  let r := l / w
  have hqr : q ≤ r := Nat.div_le_div_right h
  have hr : r < 2*T - 1 := (Nat.div_lt_iff_lt_mul hw).mpr hl
  have hg := clock_gap hqr hr
  have hg0 : 0 ≤ clock T r - clock T q := by
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (by exact_mod_cast hqr)).trans hg)
      (by exact_mod_cast (show 0 < T by have := (Nat.zero_le _).trans_lt hr; omega))
  have c : 512 * (w : ℝ) * T ≤ b := by
    unfold w run
    norm_cast
    nlinarith only [slots_le b T]
  have cg := mul_le_mul_of_nonneg_right c hg0
  have rg := mul_le_mul_of_nonneg_left hg (show 0 ≤ 512 * (w : ℝ) by positivity)
  have split (k : ℕ) : (k:ℝ) * 512 = w * ((k/w : ℕ) : ℝ) * 512 + b * shift b (k%w) := by
    rw [shift, mul_div_cancel₀ _ hb.ne', ← add_mul]
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  unfold node
  linarith only [cg, rg, split k, split l]

private theorem hit {q i j : ℕ} (hq : q < 2*T - 1)
    (hi : i < slots b T) (hj : j < slots b T) (n : ℕ) :
    ∃ k < nodes b T, node b n T k =
      clock T q - (Real.log n + shift b i - shift b j) ∧
      (k = center b n T ↔ q = T - 1 + (n - 1) ∧ i = j) := by
  let d := slots b T + j - i
  have hd : d < run b T := by unfold d run; omega
  have hw : 0 < run b T := (Nat.zero_le _).trans_lt hd
  have quot (q a : ℕ) (ha : a < run b T) : (q * run b T + a) / run b T = q := by
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt ha, zero_add]
  refine ⟨q * run b T + d, (Nat.div_lt_iff_lt_mul hw).mp ?_, ?_, ?_⟩
  · rwa [quot _ _ hd]
  · rw [node, quot _ _ hd, mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd]
    unfold shift d
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  · rw [center]
    constructor
    · intro eq
      have h := congrArg (· / run b T) eq
      rw [quot _ _ hd, quot _ _ (by unfold run; omega)] at h
      refine ⟨h, ?_⟩
      rw [h] at eq
      unfold d at eq
      omega
    · rintro ⟨e, e'⟩
      rw [e]
      have : d = slots b T := by unfold d; omega
      rw [this]

theorem node_pos {m j : ℕ} (hn : 0 < n) (hm : 0 < m) (hmT : m ≤ T)
    (hi : i < slots b T) (hj : j < slots b T) :
    ∃ k < nodes b T, node b n T k =
      Real.log m - (Real.log n + shift b i - shift b j) ∧
      (k = center b n T ↔ m = n ∧ i = j) := by
  obtain ⟨k,hk,e,h⟩ := hit (q := T - 1 + (m - 1)) (by omega) hi hj n
  rw [clock_pos _ _ hm] at e
  exact ⟨k, hk, e, h.trans (by omega)⟩

theorem node_neg {m j : ℕ} (hm : 1 < m) (hmT : m ≤ T)
    (hi : i < slots b T) (hj : j < slots b T) (n : ℕ) :
    ∃ k < nodes b T, node b n T k =
      -Real.log m - (Real.log n + shift b i - shift b j) ∧ k ≠ center b n T := by
  obtain ⟨k,hk,e,h⟩ := hit (q := T - m) (by omega) hi hj n
  rw [clock_neg _ _ (by omega) hmT] at e
  exact ⟨k, hk, e, by omega⟩

private theorem log_le (k : ℕ) : |Real.log k| ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hk))]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

private theorem clock_abs (T q : ℕ) : |clock T q| ≤ q + (T:ℝ) + 2 := by
  unfold clock
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_add]
  refine (abs_sub _ _).trans ((add_le_add (log_le _) (log_le _)).trans ?_)
  norm_cast
  omega

private theorem shift_abs (b i : ℕ) : |shift b i| ≤ i * 512 := by
  rw [abs_of_nonneg (shift_nonneg _ _), shift]
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simp
  exact div_le_self (by positivity) (by exact_mod_cast hb)

theorem node_bound (b n T k : ℕ) :
    |node b n T k| ≤ ((k + T + 2 + n + k*512 + slots b T * 512 : ℕ) : ℝ) := by
  unfold node
  push_cast
  refine (abs_sub _ _).trans (add_le_add ?_ (shift_abs _ _))
  refine (abs_add_le _ _).trans (add_le_add ?_ ((shift_abs _ _).trans ?_))
  · refine (abs_sub _ _).trans (add_le_add ((clock_abs _ _).trans ?_) (log_le n))
    gcongr
    exact Nat.div_le_self ..
  · gcongr
    exact Nat.mod_le ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
