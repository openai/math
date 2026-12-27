module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Read

/-!
Sweep with target time log n. Sinc interpolation removes near unwanted
Euler times exactly (also the conductor term for n > 1), leaving a scalar
matrix. Read with the median of the corrected observation matrix.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

open Contour

namespace Detector

def scan (Y : ℝ) (b n : ℕ) : Sweep (Fin (slots b (2*n))) :=
  ⟨b, Y, J b n (2*n), Kernel.lift b n (2*n), Real.log n, fun i => shift b i⟩

def read (Y : ℝ) (b : ℕ) (obs : List (ℝ × ℝ)) (n : ℕ) : ℝ :=
  let s := scan Y b n
  median (measure obs s.sample - s.arch)

/-- Wanted log-conductor or spectral coefficient. -/
def goal (N : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 1 then Real.log N else a n

variable {Y : ℝ} {b n : ℕ}
local notation "D" => Fin (slots b (2*n))
local notation "S" => scan Y b n

private theorem good (hb : 100 ≤ b) : (S).Good :=
  ⟨(by exact_mod_cast hb : (100:ℝ) ≤ b), enhance ..⟩

private theorem delta (hn : 0 < n) (i : D) : shift b i ≤ 1/16 := by
  refine (shift_le (by omega) i.isLt).trans ?_
  gcongr
  norm_cast
  omega

theorem log_lower {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x := by
  refine le_trans (b := Real.log 2) ?_ (Real.log_le_log (by norm_num) hx)
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]

private theorem delay (hn : 0 < n) (i j : D) :
    |(S).d i j| + 1/10 ≤ Real.log (2*n) := by
  change |Real.log n + shift b i - shift b j| + 1/10 ≤ _
  rw [Real.log_mul (by norm_num) (by positivity), ← le_sub_iff_add_le, abs_le]
  have h := Sweep.logNat_nonneg n
  have k := log_lower (le_refl _)
  constructor
  · linarith [shift_nonneg b i, delta hn j]
  · linarith [shift_nonneg b j, delta hn i]

/-- Single-node identity including the sweep modulation. -/
private theorem hit (hn : 0 < n) (i j : D) (m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    (S).gain * (exp (-I*Y*Real.log m) *
      wave (S).B (S).J (Real.log m - (S).d i j)) =
    if m = n ∧ i = j then 1 else 0 := by
  rw [wave, show (S).J (Real.log m - (S).d i j) = _
    from J_pos hn hm h i.isLt j.isLt]
  simp only [Fin.val_inj]
  split
  · rename_i hij
    rcases hij with ⟨rfl,rfl⟩
    simp [Sweep.gain, Sweep.d, scan, maps.f_zero, ← exp_add]
  · simp

private theorem tone_sum (hn : 0 < n) (a : ℕ → ℝ) (i j : D) :
    (S).gain * (∑ m ∈ Finset.Icc 2 (2*n),
      tone a (wave (S).B (S).J) ((S).d i j) (S).Y m) =
      if n ≠ 1 ∧ i = j then (a n : ℂ) else 0 := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ m ∈ Finset.Icc 2 (2*n), if m = n then (if i = j then (a m : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h0,h⟩ := Finset.mem_Icc.mp hm
      have hz : wave (S).B (S).J (-Real.log m - (S).d i j) = 0 := by
        rw [wave]
        exact mul_eq_zero_of_right _ (J_neg h0 h i.isLt j.isLt (n := n))
      rw [tone, hz, mul_zero, add_zero, mul_left_comm,
        show (S).Y = Y from rfl, hit hn _ _ _ (by omega) h]
      simp [ite_and, mul_ite]
    _ = _ := by
      simp only [Finset.sum_ite_eq', Finset.mem_Icc, ite_and]
      simp only [_root_.ite_eq_left (show n ≤ 2*n by omega), show 2 ≤ n ↔ n ≠ 1 by omega]

private theorem predicts (hn : 0 < n) (hb : 2*n ≤ b) (N : ℕ) (a : ℕ → ℝ) :
    (S).Predicts N a (Finset.Icc 2 (2*n)) ((goal N a n : ℂ) • 1) where
  dim := by
    rw [Fintype.card_fin]
    change _ ≤ 2 * (b : ℝ)^2
    norm_cast
    exact (slots_le_b _ _).trans (by nlinarith)
  exp i j := by
    have h := delay (Y := Y) hn i j
    calc
      _ ≤ Real.exp (Real.log (2*n)) := by gcongr; linarith
      _ ≤ _ := by
        rw [Real.exp_log (by positivity)]
        exact (by exact_mod_cast hb : (2:ℝ)*n ≤ b)
  tail i j m hm ho := by
    have h : 2*n < m := lt_of_not_ge fun le => ho (Finset.mem_Icc.mpr ⟨hm,le⟩)
    exact (delay hn i j).trans
      (Real.log_le_log (by positivity) (by exact_mod_cast h.le))
  entry i j := by
    have cond := hit (Y := Y) hn i j 1 (by norm_num) (by omega)
    rw [Nat.cast_one, Real.log_one, zero_sub, ofReal_zero, mul_zero, exp_zero, one_mul] at cond
    rw [mul_add, tone_sum hn, mul_left_comm, cond,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, goal]
    by_cases n = 1 <;> simp [*, eq_comm (a := 1), mul_ite]

/-- Error on the median itself, including the conductor-dependent tail. -/
theorem error (hn : 0 < n) (hb : 16384*n ≤ b)
    {N : ℕ} {m : ℝ → ℝ} {a : ℕ → ℝ} (r : Report N m a)
    {obs : List (ℝ × ℝ)} {k β : ℝ} (f : Fits m (window Y (radius Y b)) k β obs)
    (hk : k ≤ slots b (2*n) / (4 : ℝ)) :
    |read Y b obs n - goal N a n| ≤
      4 * (Sweep.loss b N + β * (10^11*(1 + Real.log n)/b)) := by
  have g : (S).Good := good (by omega)
  rw [read, sub_eq_add_neg _ (S).arch]
  have hn' := Sweep.logNat_nonneg n
  refine median_read f (slots_pos (by omega) (by omega)) hk _ _
    (fun τ => ⟨_, fun P => (S).kill P τ⟩) (by positivity) ?_ ?_
  · intro P
    suffices Test (window Y (radius Y b))
        ((Fintype.card D:ℝ) * (10^11*(1 + Real.log n)/b))
        (fun τ => (P.peek ((S).sample τ)).re) by simpa using this
    refine g.test ?_ ?_ (by linarith) P
    · change |Real.log n| ≤ _
      rw [abs_of_nonneg hn']; linarith
    · intro i
      change |shift b i| ≤ _
      rw [abs_of_nonneg (shift_nonneg ..)]
      exact (delta hn i).trans (by linarith)
  · intro P
    rw [← neg_add', map_neg, ← sub_eq_add_neg]
    simpa only [Fintype.card_fin] using! g.read r (predicts hn (by omega) N a) P

/-- Convert to log conductor at n=1, and to trace at primes. -/
def factor (n : ℕ) : ℝ :=
  if n = 1 then 1 else -(n:ℝ) / Real.log n

def reading (Y : ℝ) (b : ℕ) (obs : List (ℝ × ℝ)) (n : ℕ) :=
  factor n * read Y b obs n

theorem factor_one (N : ℕ) (a : ℕ → ℝ) :
    factor 1 * goal N a 1 = Real.log N := by simp [factor, goal]

theorem factor_prime (T : Target) (N : ℕ) (hp : n.Prime) :
    factor n * goal N T.flux n = T.t n 1 := by
  rw [factor, goal, _root_.ite_eq_right hp.ne_one, _root_.ite_eq_right hp.ne_one, T.flux_prime hp]
  have hn : (1:ℝ) < n := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℝ) < n := by linarith
  have := Real.log_pos hn
  field_simp

private theorem factor_size (hn : 0 < n) :
    |factor n| * (1 + Real.log n) ≤ 3*n := by
  by_cases h : n = 1
  · subst n; norm_num [factor]
  have ht : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hp := log_lower ht
  have hp' : 0 < Real.log n := by linarith
  rw [factor, _root_.ite_eq_right h, abs_div, abs_neg, abs_of_pos hp', abs_of_nonneg (by positivity)]
  field_simp
  linarith

private theorem loss_bound {B : ℝ} (hb : 1 ≤ B) (N : ℕ) :
    Sweep.loss B N ≤ (10^41 / B) * (1 + Real.log N / B) := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  have hN := Sweep.logNat_nonneg N
  have hexp : Real.exp (-B) ≤ 2 / B^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg hp.le]
  calc
    _ ≤ 40 * (2 / B^2) * (1 + Real.log N) + 2 * 10^40 / B := by unfold Sweep.loss; gcongr
    _ ≤ _ := by field_simp; linarith

private theorem space {v : ℝ} (hn : 0 < n) (hv : 1 ≤ v)
    (hb : 10^45 * v * n ≤ b) :
    16384*n ≤ b ∧ v ≤ slots b (2*n) / (4 : ℝ) := by
  have hk := slots_lower (b := b) (show 0 < 2*n by omega)
  have hi : (b:ℝ) < (slots b (2*n) + 1 : ℝ) * (8192 * ↑(2*n)) := by exact_mod_cast hk
  push_cast at hi
  have hn' : (0:ℝ) < n := by positivity
  constructor
  · have hs : (16384:ℝ)*n ≤ b :=
      (mul_le_mul_of_nonneg_right (by linarith : (16384:ℝ) ≤ 10^45*v) hn'.le).trans hb
    exact_mod_cast hs
  · apply le_of_mul_le_mul_right _ hn'
    linarith [mul_le_mul_of_nonneg_right hv hn'.le]

private theorem score {β v : ℝ} (hn : 0 < n) (hv : 1 ≤ v) (hβ : β ≤ v)
    (h : 10^45 * v * n ≤ b) (hb : 0 < b) (N : ℕ) :
    |factor n| * (4 * (Sweep.loss b N + β * (10^11*(1 + Real.log n)/b))) ≤
      (1 + Real.log N / b)/32 := by
  let U := 1 + Real.log N / b
  let L := 1 + Real.log n
  have hu : 1 ≤ U := le_add_of_nonneg_right (div_nonneg (Sweep.logNat_nonneg N) (by positivity))
  have hl : 1 ≤ L := le_add_of_nonneg_right (Sweep.logNat_nonneg n)
  have hu' : 0 < U := zero_lt_one.trans_le hu
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have h₁ : Sweep.loss b N ≤ (10^41 / b)*U*(v*L) :=
    (loss_bound (by exact_mod_cast hb) _).trans (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le hv hl))
  have h₂ : β * (10^11*L/b) ≤ v * (10^41*L/b) * U :=
    (mul_le_mul hβ (by gcongr <;> norm_num) (by positivity) hv'.le).trans
      (le_mul_of_one_le_right (by positivity) hu)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num)) (abs_nonneg _)).trans ?_
  calc
    _ = (|factor n| * L) * (8*10^41*v/b) * U := by ring
    _ ≤ (3*n) * (8*10^41*v/b) * U := by gcongr 2; exact factor_size hn
    _ ≤ U/32 := by
      rw [div_eq_inv_mul U]
      refine mul_le_mul_of_nonneg_right ?_ hu'.le
      field_simp
      linarith

/-- No conductor prior. It is enough that `v` pays each of the sparse and
the bounded-Lipschitz errors individually. `x` can be an approximation. -/
theorem estimate [Reporter] {v : ℝ} {obs : List (ℝ × ℝ)} {T : Target} {N : ℕ}
    (c : Curve T N) (f : Compatible T Y b v v obs)
    (hn : 0 < n) (hv : 1 ≤ v) (h : 10^45 * v * n ≤ b)
    (x : ℝ) (hx : |x - reading Y b obs n| ≤ 1/64) :
    |x - factor n * goal N T.flux n| ≤ (1 + Real.log N / b)/16 := by
  obtain ⟨hb,hk⟩ := space hn hv h
  have hr := error hn hb (Reporter.report c.1 c.2) f hk
  have hq : |reading Y b obs n - factor n * goal N T.flux n| ≤
      (1 + Real.log N / b)/32 := by
    rw [reading, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans
      (score hn hv le_rfl h (by omega) _)
  refine (abs_sub_le _ (reading Y b obs n) _).trans ((add_le_add hx hq).trans ?_)
  linarith [div_nonneg (Sweep.logNat_nonneg N) (show (0:ℝ) ≤ b by positivity)]

end Detector
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
