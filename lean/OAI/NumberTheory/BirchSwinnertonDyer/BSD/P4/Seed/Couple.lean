module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Test


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

variable {R : Type*} [Ring R]

/-- Prepare a sequence of trials, retaining tests but getting control of
successive differences at common sensors. -/
def prep (T : ℕ → R) : ℕ → R
  | 0 => T 0
  | n+1 => upd (T (n+1)) (prep T n) 1

theorem Flag.holds_prep (f : Flag R) (T : ℕ → R) (h : ∀ n, f.Holds (T n) 1) (n : ℕ) :
    f.Holds (prep T n) 1 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [prep]
    exact (h _).update ih

/-- Clearance exponents after preparation. -/
def exps (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n+1 => 2*a (n+1) + exps a n

theorem exps_monotone (a : ℕ → ℕ) : Monotone (exps a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [exps]
  exact Nat.le_add_left _ _

@[simp] theorem exps_zero (n : ℕ) : exps (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [exps, ih]


section

variable [Algebra ℚ R] {c : Chart R} {T : ℕ → R} {a : ℕ → ℕ}

theorem clears_prep (h : ∀ n, c.Clears (a n) (T n)) (n : ℕ) :
    c.Clears (exps a n) (prep T n) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [prep, exps]
    exact ((h _).update ih (c.clears_one (by omega)) (by omega)).mono (by omega)

variable {s : Test c} {n : ℕ} {ε δ : ℝ}

theorem pass_prep (h : ∀ n, c.Clears (a n) (T n))
    (ht : s.Pass (a n) (T n) 1 ε) : s.Pass (exps a n) (prep T n) 1 ε := by
  cases n with
  | zero => exact ht
  | succ n =>
    rw [prep, exps]
    exact (ht.update (clears_prep h n) (c.clears_one (by omega)) (by omega)
      (Commute.one_right _)).mono (by omega)

theorem prep_diff (h : ∀ n, c.Clears (a n) (T n))
    (ht : s.Pass (a n) (T n) 1 ε) (ht' : s.Pass (a (n+1)) (T (n+1)) 1 δ) :
    s.ρ.Bound (exps a (n+1)) (prep T (n+1) - prep T n) (2*(δ+ε)) := by
  rw [prep, exps]
  exact (ht'.change (pass_prep h ht) (by omega)).mono (by omega)

end

/-- Input to the coupled recurrence. Think:
* `P` = preparation of rational trials;
* `H` = preparation of integral recoveries at primes dividing d.
Increment of `P` small in rank; increment of `H` highly divisible.
-/
structure Couple (R : Type*) where
  P : ℕ → R
  H : ℕ → R

namespace Couple
variable (S : Couple R)

def yz : ℕ → R × R
  | 0 => (S.H 0, 0)
  | n+1 =>
    let v := yz n
    (v.1 + (upd (S.P (n+1)) v.2 0 - upd (S.P n) v.2 0),
     v.2 + (upd (S.H (n+1)) v.1 1 - upd (S.H n) v.1 1))

def Y (n : ℕ) := (S.yz n).1
def Z (n : ℕ) := (S.yz n).2

theorem Y_succ (n : ℕ) :
    S.Y (n+1) = S.Y n + (upd (S.P (n+1)) (S.Z n) 0 - upd (S.P n) (S.Z n) 0) := by
  unfold Y Z
  rw [yz]

theorem Z_succ (n : ℕ) :
    S.Z (n+1) = S.Z n + (upd (S.H (n+1)) (S.Y n) 1 - upd (S.H n) (S.Y n) 1) := by
  unfold Y Z
  rw [yz]

def w (n : ℕ) := upd (S.H n) (S.Y n) 1 - S.Z n
def t (n : ℕ) := S.Y n - upd (S.P n) (S.Z n) 0

theorem w_diff (n : ℕ) :
    S.w (n+1) - S.w n = upd (S.H (n+1)) (S.Y (n+1) - S.Y n) 0 := by
  have h := upd_sub (S.H (n+1)) (S.Y (n+1)) (S.Y n) 1 1
  rw [sub_self] at h
  unfold w
  rw [Z_succ, h]
  grind

theorem t_succ (n : ℕ) :
    S.t (n+1) = S.t n - upd (S.P (n+1)) (S.Z (n+1) - S.Z n) 0 := by
  have h := upd_sub (S.P (n+1)) (S.Z (n+1)) (S.Z n) 0 0
  rw [sub_self] at h
  unfold t
  rw [Y_succ, h]
  grind

/-- Rational candidate, changing little by rank. -/
def G (n : ℕ) := upd (S.P n) (S.w n) 1

/-- Integral comparator. -/
def J (n : ℕ) := upd (S.H n) (S.t n) 1

theorem comparison (n : ℕ) :
    S.G n - S.J n =
      (upd (S.P n) (upd (S.H n) (S.Y n) 1) 1 - upd (S.H n) (S.Y n) 1) +
      (upd (S.H n) (upd (S.P n) (S.Z n) 0) 0 - upd (S.P n) (S.Z n) 0) := by
  have h₁ := upd_sub (S.P n) (upd (S.H n) (S.Y n) 1) (S.Z n) 1 0
  have h₂ := upd_sub (S.H n) (S.Y n) (upd (S.P n) (S.Z n) 0) 1 0
  rw [sub_zero] at h₁ h₂
  rw [G, J, w, t, h₁, h₂]
  grind

theorem rank_G_diff (rk : Rk R) (n : ℕ) :
    rk.r (S.G (n+1) - S.G n) ≤ 4*rk.r (S.P (n+1) - S.P n) := by
  have hy : rk.r (S.Y (n+1) - S.Y n) ≤ 2*rk.r (S.P (n+1) - S.P n) := by
    rw [Y_succ, add_sub_cancel_left]
    exact rk.update_diff _ _ _ _
  unfold G
  refine (rk.update_lip _ _ _ _ _).trans ?_
  rw [w_diff]
  exact (add_le_add_left ((rk.update_zero _ _).trans hy) _).trans (by grind)

theorem holds_G (f : Flag R) (hp : ∀ n, f.Holds (S.P n) 1)
    (hh : ∀ n, f.Holds (S.H n) 1) (n : ℕ) : f.Holds (S.G n) 1 := by
  have hyz : f.Holds (S.Y n) 1 ∧ f.Holds (S.Z n) 0 := by
    induction n with
    | zero => exact ⟨hh 0, f.holds_zero⟩
    | succ n ih =>
      rw [Y_succ, Z_succ]
      have hy := ih.1.add (((hp (n+1)).update ih.2).sub ((hp n).update ih.2))
      have hz := ih.2.add (((hh (n+1)).update ih.1).sub ((hh n).update ih.1))
      rw [sub_self, add_zero] at hy hz
      exact ⟨hy, hz⟩
  have hw := ((hh n).update hyz.1).sub hyz.2
  rw [sub_zero] at hw
  exact (hp n).update hw

variable [Algebra ℚ R]

/-- Divisibility and clearance hypotheses. -/
structure Steps (S : Couple R) (c : Chart R) (a : ℕ → ℕ) : Prop where
  mono : Monotone a
  p : ∀ n, c.Clears (a n) (S.P n)
  h : ∀ n, c.Clears 0 (S.H n)
  diff : ∀ n, c.Clears (-(4*(a (n+1) : ℤ))) (S.H (n+1) - S.H n)

namespace Steps

variable {S} {c : Chart R} {a : ℕ → ℕ} (hs : S.Steps c a)
include hs

private theorem div_Z_step (n : ℕ) (hy : c.Clears (2*(a n : ℤ)) (S.Y n)) :
    c.Clears (-(2*(a (n+1) : ℤ))) (S.Z (n+1) - S.Z n) := by
  have : a n ≤ a (n+1) := hs.mono (Nat.le_succ n)
  rw [Z_succ, add_sub_cancel_left]
  exact ((hs.diff n).upd_diff_integral (hs.h _) (hs.h _) hy
    (c.clears_one (by omega))).mono (by omega)

theorem clears_YZ (n : ℕ) :
    c.Clears (2*(a n : ℤ)) (S.Y n) ∧ c.Clears 0 (S.Z n) := by
  induction n with
  | zero => exact ⟨(hs.h 0).mono (by omega), c.clears_zero 0⟩
  | succ n ih =>
    have : a n ≤ a (n+1) := hs.mono (Nat.le_succ n)
    constructor
    · rw [Y_succ]
      have upd' := fun m => (hs.p m).update ih.2 (c.clears_zero 0) (by omega)
      exact (ih.1.mono (by omega)).add
        (((upd' _).mono (by omega)).sub ((upd' _).mono (by omega)))
    · rw [← sub_add_cancel (S.Z _) (S.Z n)]
      exact ((hs.div_Z_step n ih.1).mono (by omega)).add ih.2

theorem clears_t (n : ℕ) : c.Clears 0 (S.t n) := by
  induction n with
  | zero =>
    change c.Clears 0 (S.H 0 - upd (S.P 0) 0 0)
    rw [upd_zero, sub_zero]
    exact hs.h _
  | succ n ih =>
    rw [t_succ]
    have hv := hs.div_Z_step n (hs.clears_YZ n).1
    exact ih.sub (((hs.p _).update hv (c.clears_zero _) (by omega)).mono (by omega))

theorem clears_w (n : ℕ) : c.Clears (2*(a n : ℤ)) (S.w n) := by
  obtain ⟨hy, hz⟩ := hs.clears_YZ n
  exact (((hs.h n).update hy (c.clears_one (by omega)) le_rfl).mono (by omega)).sub
    (hz.mono (by omega))

theorem clears_J (n : ℕ) : c.Clears 0 (S.J n) :=
  (hs.h n).update (hs.clears_t n) (c.clears_one le_rfl) le_rfl

theorem clears_G (n : ℕ) : c.Clears ((4*a n : ℕ) : ℤ) (S.G n) :=
  ((hs.p n).update (hs.clears_w n) (c.clears_one (by omega)) (by omega)).mono (by omega)

variable {n : ℕ} {s : Test c} {ε : ℝ}

theorem pass_J (hh : s.Pass 0 (S.H n) 1 ε) : s.Pass 0 (S.J n) 1 ε :=
  hh.update (hs.clears_t n) (c.clears_one le_rfl) le_rfl (Commute.one_right _)

theorem pass_G (hp : s.Pass (a n) (S.P n) 1 ε) :
    s.Pass ((4*a n : ℕ) : ℤ) (S.G n) 1 ε :=
  (hp.update (hs.clears_w n) (c.clears_one (by omega)) (by omega)
    (Commute.one_right _)).mono (by omega)

/-- After clearing, the comparison to an integral comparator at any
sensor passing the recovery tests. -/
theorem compare_G_J (hp : s.Pass (a n) (S.P n) 1 ε)
    (hh : s.Pass 0 (S.H n) 1 0) :
    s.ρ.Bound ((4*a n : ℕ) : ℤ) (S.G n - S.J n) (4*ε) := by
  obtain ⟨hy, hz⟩ := hs.clears_YZ n
  have h₁ := hp.change (hh.update hy (c.clears_one (by omega)) le_rfl
    (Commute.one_right _)) (by omega)
  have h₂ := hh.change (hp.update hz (c.clears_zero _) (by omega)
    (Commute.zero_right _)) le_rfl
  rw [comparison, show 4*ε = 2*(ε+0) + 2*(0+ε) by grind]
  exact (h₁.mono (by omega)).add (h₂.mono (by omega))

end Steps
end Couple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
