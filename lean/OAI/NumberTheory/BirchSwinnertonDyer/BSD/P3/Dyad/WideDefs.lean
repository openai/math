module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal

namespace BSD.P3.Dyad
open Vol

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {J J' : Type*}

/-- A bound growing at most subexponentially in T = 2ⁿ. -/
def BelowExp (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ Real.exp (ε * 2^n)

/-- Depth scale used at dyadic precision T = 2ⁿ. -/
def overshoot (n : ℕ) : ℝ :=
  2^n * (1 + Real.log (2^n))^2

/-- Numerical rapid-approximation bounds. -/
def WideApprox {X Y : J → Ban 𝕜 P} (f : ∀ j, X j ⟶ Y j) : Prop :=
  ∃ r, BelowExp r ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ᶠ n in atTop, ∀ j, ∃ K, ∃ k : K ⟶ Y j,
      K.rank ≤ ENNReal.ofReal (r n) ∧
      ∀ Z (q : Y j ⟶ Z), k ≫ q = 0 → ocost q 0 = 0 →
        ocost (f j ≫ q) (-(overshoot n)) ≤ c

theorem WideApprox.reindex {X Y : J → Ban 𝕜 P} {f : ∀ j, X j ⟶ Y j}
    (h : WideApprox f) (u : J' → J) : WideApprox (fun j => f (u j)) := by
  obtain ⟨r,hr,c,hc,h⟩ := h
  exact ⟨r,hr,c,hc,h.mono fun _ hn j => hn (u j)⟩

open Paired Paired.Blocks

variable {I : Type*} [AddCommGroup I] [One I]

/-- Numerical rapid-approximation bounds on each block of the deviation. -/
def WidePair (X : J → Pair (Ban 𝕜 P) I) : Prop :=
  ∀ t i, WideApprox (fun j => ((X j).blocks - basic (X j).R).get t i)

theorem WidePair.reindex {X : J → Pair (Ban 𝕜 P) I}
    (h : WidePair X) (u : J' → J) : WidePair (fun j => X (u j)) :=
  fun t i => (h t i).reindex u


/-! ## Arithmetic of the bounds -/

open scoped Topology

theorem dy_tends : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

theorem BelowExp.const (c : ℝ) : BelowExp (fun _ => c) :=
  fun _ h => (Real.tendsto_exp_atTop.comp (dy_tends.const_mul_atTop h)).eventually
    (eventually_ge_atTop c)

theorem BelowExp.shift {r : ℕ → ℝ} (h : BelowExp r) (k : ℕ) :
    BelowExp (fun n => r (n+k)) := by
  intro ε hε
  filter_upwards [(tendsto_add_atTop_nat k).eventually (h (ε/2^k) (by positivity))]
    with n hn
  refine hn.trans ?_
  rw [pow_add, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]

theorem BelowExp.add {r s : ℕ → ℝ} (h : BelowExp r) (k : BelowExp s) :
    BelowExp (fun n => r n + s n) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε),
    BelowExp.const 2 _ (half_pos hε)] with n hr hs htwo
  refine (add_le_add hr hs).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← add_mul, add_halves]

theorem BelowExp.mul {r s : ℕ → ℝ} (h : BelowExp r) (k : BelowExp s)
    (hs : ∀ n, 0 ≤ s n) :
    BelowExp (fun n => r n * s n) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hr hs'
  refine (mul_le_mul hr hs' (hs n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← add_mul, add_halves]

/-- Rank envelope. -/
structure Envelope where
  run : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ run n
  below : BelowExp run

namespace Envelope

instance : CoeFun Envelope (fun _ => ℕ → ℝ) := ⟨run⟩

def of {r : ℕ → ℝ} (h : BelowExp r) : Envelope :=
  ⟨fun n => max 0 (r n), fun _ => le_max_left ..,
    fun _ hε => (h _ hε).mono fun _ hn => max_le (Real.exp_pos _).le hn⟩

theorem le_of {r : ℕ → ℝ} (h : BelowExp r) (n : ℕ) : r n ≤ of h n :=
  le_max_right ..

def const (c : ℝ) : Envelope := ⟨fun _ => |c|, fun _ => abs_nonneg _, .const _⟩

theorem const_apply (c : ℝ) (n : ℕ) : const c n = |c| := rfl

variable (p q : Envelope)

instance : Add Envelope := ⟨fun p q =>
  ⟨fun n => p n + q n, fun n => add_nonneg (p.nonneg n) (q.nonneg n),
    p.below.add q.below⟩⟩

instance : Mul Envelope := ⟨fun p q =>
  ⟨fun n => p n * q n, fun n => mul_nonneg (p.nonneg n) (q.nonneg n),
    p.below.mul q.below q.nonneg⟩⟩

theorem add_apply (n : ℕ) : (p+q) n = p n + q n := rfl
theorem mul_apply (n : ℕ) : (p*q) n = p n * q n := rfl

def shift (k : ℕ) : Envelope :=
  ⟨fun n => p (n+k), fun _ => p.nonneg _, p.below.shift k⟩

theorem tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => p n * Real.exp (-(c * 2^n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (dy_tends.const_mul_atTop (half_pos hc)))
    (.of_forall fun n => mul_nonneg (p.nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [p.below _ (half_pos hc)] with n hn
  simp only [Function.comp_apply]
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show _ + _ = -(c/2 * 2^n) by ring]

def poly (u : Bound.Growth) : Envelope :=
  ⟨fun n => u (2^n), fun _ => u.nonneg _,
    fun _ h => dy_tends.eventually (u.eventually_le_exp_mul h)⟩

end Envelope

/-- T(n+1)², convenient in place of `overshoot`. -/
def drive (n : ℕ) : ℝ := 2^n * (n+1:ℝ)^2

theorem drive_mono : Monotone drive := by
  intro a b h
  dsimp [drive]; gcongr; norm_num

theorem overshoot_le_drive (n : ℕ) : overshoot n ≤ drive n := by
  have h : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [overshoot, Real.log_pow, add_comm, drive]
  gcongr
  exact mul_le_of_le_one_right (by positivity) h

theorem overshoot_shift (c : ℝ) :
    ∀ᶠ n in atTop, drive n + c ≤ overshoot (n+3) := by
  filter_upwards [dy_tends.eventually (eventually_ge_atTop c)] with n hn
  have h : 1/2 ≤ Real.log 2 :=
    le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have hn' : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (by positivity)
  have hs : ((n+1:ℝ)/2)^2 ≤ (1 + (n+3:ℝ)*Real.log 2)^2 := by
    gcongr
    linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n+3 by positivity)]
  rw [overshoot, Real.log_pow, drive, pow_add]
  push_cast
  have : 0 ≤ (2:ℝ)^n := by positivity
  linarith [mul_le_mul_of_nonneg_left hs this,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hn') this]

theorem drive_cube (n : ℕ) : drive n ≤ (2^n)^3 := by
  rw [drive, pow_succ' _ 2, mul_le_mul_iff_right₀ (by positivity)]
  gcongr
  exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
