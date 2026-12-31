module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# The activation-radius recurrence barrier (§46)

We use a time-dependent barrier; this file contains only
elementary scalar reasoning, to be applied to deficits of
horizontal envelopes at times exp(-ln) along a vertical
iteration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Barrier
open Real

def gain (δ : ℝ) := (1 - exp (-2*δ))/8

lemma gain_pos {δ} (hd : 0 < δ) : 0 < gain δ :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by norm_num)

structure Small (k δ θ n : ℝ) : Prop where
  many : 8 ≤ k
  d : 0 < δ
  sparse : δ*k ≤ 1/100
  theta : 0 ≤ θ
  tiny : θ ≤ 1
  long : 10 ≤ n
  error : 67 * exp (3*k) * θ ≤ gain δ

section
variable (k δ θ n : ℝ)

/-- Exponential barrier. -/
def cover (j l r : ℝ) :=
  exp (n/5 + 3*δ*l*n + δ*(2*k*n-r) + k*max 0 (20*n-r) +
    max 0 (2*k*n - gain δ * θ * j))

variable {k δ θ n} (s : Small k δ θ n)
include s

lemma floor {l r} (j) (hl : 8 ≤ l) (hr : r ≤ 2*k*n) :
    exp (n/5 + k*max 0 (20*n-r) + max 0 (2*k*n - gain δ * θ * j)) ≤ cover k δ θ n j l r := by
  have l0 : 0 ≤ l := by linarith
  have n0 : 0 ≤ n := by linarith [s.long]
  have := s.d
  apply exp_le_exp.mpr
  have : 0 ≤ 2*k*n-r := by linarith
  linarith [show 0 ≤ 3*δ*l*n by positivity, show 0 ≤ δ*(2*k*n-r) by positivity]

lemma base {l r} (j) (hl : 8 ≤ l) (hr : r ≤ 2*k*n) :
    exp (n/5) ≤ cover k δ θ n j l r := by
  have k0 : 0 ≤ k := by linarith [s.many]
  refine le_trans (exp_le_exp.mpr ?_) (floor s j hl hr)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ k*max 0 (20*n-r))).trans
    (le_add_of_nonneg_right (le_max_left ..))

lemma early {l r} (hl : 8 ≤ l) (hr : r ≤ 2*k*n) :
    exp (2*k*n) ≤ cover k δ θ n 0 l r := by
  have k0 : 0 ≤ k := by linarith [s.many]
  have n0 : 0 ≤ n := by linarith [s.long]
  refine le_trans (exp_le_exp.mpr ?_) (floor s 0 hl hr)
  rw [mul_zero, sub_zero]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))

lemma near {l r} (j) (hl : 8 ≤ l) (hr : r ≤ 2*k*n) (low : r ≤ 16*n+2) :
    exp (2*k*n) ≤ cover k δ θ n j l r := by
  have k0 : 0 ≤ k := by linarith [s.many]
  have := s.long
  refine le_trans (exp_le_exp.mpr ?_) (floor s j hl hr)
  have g : 2*n ≤ max 0 (20*n-r) := le_max_of_le_right (by linarith)
  exact le_trans (by
      linarith [mul_le_mul_of_nonneg_left g k0] : 2*k*n ≤ n/5 + k*max 0 (20*n-r))
    (le_add_of_nonneg_right (le_max_left ..))

lemma plus (j l r) :
    cover k δ θ n j l (r+2) ≤ exp (-2*δ) * cover k δ θ n j l r := by
  have k0 : 0 ≤ k := by linarith [s.many]
  unfold cover
  rw [← exp_add, exp_le_exp]
  have a : max 0 (20*n-(r+2)) ≤ max 0 (20*n-r) := by gcongr; linarith
  linear_combination k*a

lemma minus (j l r) :
    cover k δ θ n j l (r-2) ≤ exp (3*k) * cover k δ θ n j l r := by
  have k0 : 0 ≤ k := by linarith [s.many]
  have d : 2*δ ≤ k := by nlinarith [s.many, s.d, s.sparse]
  unfold cover
  rw [← exp_add, exp_le_exp]
  have a : max 0 (20*n-(r-2)) ≤ max 0 (20*n-r) + 2 :=
    max_le (by positivity) (by linarith [le_max_right (0:ℝ) (20*n-r)])
  linear_combination k*a + d

lemma soon (j l r) :
    (1-gain δ*θ) * cover k δ θ n j l r ≤ cover k δ θ n (j+1) l r := by
  have e : 1-gain δ*θ ≤ exp (-(gain δ*θ)) := by
    linarith [add_one_le_exp (-(gain δ*θ))]
  unfold cover
  refine le_trans (mul_le_mul_of_nonneg_right e (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  let x := 2*k*n-gain δ*θ*(j+1)
  have a : max 0 (2*k*n-gain δ*θ*j) ≤ max 0 x + gain δ*θ := by
    refine max_le (add_nonneg (le_max_left ..) (mul_nonneg (gain_pos s.d).le s.theta)) ?_
    linear_combination le_max_right (0:ℝ) (2*k*n-gain δ*θ*(j+1))
  unfold x at a
  linear_combination a

omit s in
lemma prev (j l r) :
    cover k δ θ n j l r =
      exp (-3*δ*n) * cover k δ θ n j (l+1) r := by
  unfold cover
  rw [← exp_add]
  congr 1; ring

lemma final {j r} (time : 2*k*n ≤ gain δ * θ * j) (far : 20*n ≤ r) :
    cover k δ θ n j k r ≤ exp n := by
  unfold cover
  rw [exp_le_exp, max_eq_left (sub_nonpos.mpr far), max_eq_left (sub_nonpos.mpr time)]
  have n0 : 0 ≤ n := by linarith [s.long]
  linear_combination 5*n*s.sparse +
    (mul_nonneg s.d.le (show 0 ≤ r by linarith)) + 3/4*n0

lemma propagate (j l r) {X : ℝ}
    (h : (1+θ/2)*X ≤ cover k δ θ n j l r + θ/2*cover k δ θ n j l (r+2) +
      67*θ^2*(exp (3*k)*cover k δ θ n j l r)) :
    X ≤ cover k δ θ n (j+1) l r := by
  have u := (gain_pos s.d).le
  have g : 1 + θ/2*exp (-2*δ) + 67*θ^2*exp (3*k) ≤ (1+θ/2)*(1-gain δ*θ) := by
    have e : exp (-2*δ) = 1-8*gain δ := by unfold gain; ring
    rw [e]
    have t := s.theta
    have a : θ ≤ 4 := by linarith [s.tiny]
    linear_combination θ*s.error + gain δ*θ/2*a
  refine le_trans ?_ (soon s j l r)
  have := s.theta
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+θ/2)
  have := (show 0 < cover k δ θ n j l r from exp_pos _)
  linear_combination h + θ/2*plus s j l r + cover k δ θ n j l r*g

end

variable (k : ℕ) (δ θ n : ℝ)

def Lane (l : ℕ) (r : ℝ) := (8 ≤ l ∧ l ≤ k) ∧ 16*n ≤ r ∧ r ≤ 2*k*n

structure Table (E : ℕ → ℕ → ℝ → ℝ) : Prop where
  crude (j : ℕ) (l r) : (j:ℝ) ≤ n^3 → Lane k n l r → E j l r ≤ exp (2*k*n)
  cold (j : ℕ) (l r) : (j:ℝ) ≤ n^3 → Lane k n l r → (l:ℝ)*n ≤ r → E j l r ≤ exp (n/5)
  contract (j : ℕ) (l r B) : (j:ℝ)+1 ≤ n^3 → Lane k n l r → Lane k n (l+1) r →
    Lane k n (l+1) (r-2) → Lane k n (l+1) (r+2) → 1 ≤ B →
    E j (l+1) r ≤ B → E j (l+1) (r-2) ≤ B → E j (l+1) (r+2) ≤ B →
    E j l r ≤ exp (-3*δ*n)*B →
    (1+θ/2)*E (j+1) (l+1) r ≤ E j (l+1) r + θ/2*E j (l+1) (r+2) + 67*θ^2*B

variable {k δ θ n}

theorem Table.bound {E} (h : Table k δ θ n E) (s : Small k δ θ n)
    (j : ℕ) (hj : (j:ℝ) ≤ n^3) (l r) (ok : Lane k n l r) :
    E j l r ≤ cover k δ θ n j l r := by
  have n10 := s.long
  have k8 := s.many
  induction j generalizing l r with
  | zero =>
    rw [Nat.cast_zero]
    exact (h.crude 0 _ _ hj ok).trans (early s (by exact_mod_cast ok.1.1) ok.2.2)
  | succ j ih =>
    have l8 : 8 ≤ (l:ℝ) := by exact_mod_cast ok.1.1
    have r1 := ok.2.1
    have r2 := ok.2.2
    by_cases near' : r ≤ 16*n+2
    · exact (h.crude _ _ _ hj ok).trans (near s _ l8 r2 near')
    by_cases ice : (l:ℝ)*n ≤ r
    · exact (h.cold _ _ _ hj ok ice).trans (base s _ l8 r2)
    push Not at near' ice
    have l9 : 8 < (l:ℝ) := by nlinarith
    cases l with
    | zero => norm_num at l9
    | succ l =>
      have lo : 8 ≤ l := Nat.lt_succ_iff.mp (by exact_mod_cast l9)
      have t : Lane k n l r := ⟨⟨lo,(Nat.le_succ l).trans ok.1.2⟩,ok.2⟩
      have a : Lane k n (l+1) (r-2) := ⟨ok.1,by linarith,by linarith⟩
      have lk : (l.succ:ℝ) ≤ k := by exact_mod_cast ok.1.2
      have b : Lane k n (l+1) (r+2) := ⟨ok.1,by linarith, by nlinarith⟩
      let c := cover k δ θ n j l.succ r
      let B := exp (3*k)*c
      have c1 : 1 ≤ c :=
        (one_le_exp_iff.mpr (by linarith : 0 ≤ n/5)).trans (base s _ l8 r2)
      have c0 : 0 ≤ c := by linarith
      have cb : c ≤ B := le_mul_of_one_le_left c0 (one_le_exp_iff.mpr (by linarith))
      rw [Nat.cast_succ] at hj
      specialize ih (by linarith)
      have curr := ih _ _ ok
      have plus' := ih _ _ b
      have p : E j (l+1) (r+2) ≤ B :=
        plus'.trans ((plus s ..).trans
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [s.d])) c0))
      have m : E j (l+1) (r-2) ≤ B := (ih _ _ a).trans (minus s ..)
      have sm : E j l r ≤ exp (-3*δ*n)*B := by
        refine (ih _ _ t).trans ?_
        rw [prev, ← Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left cb (exp_pos _).le
      rw [Nat.cast_succ (n := j)]
      apply propagate s
      refine (h.contract _ _ _ _ hj t ok a b (c1.trans cb)
        (curr.trans cb) m p sm).trans ?_
      exact add_le_add (add_le_add curr
        (mul_le_mul_of_nonneg_left plus' (by linarith [s.theta]))) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.SR.Barrier
