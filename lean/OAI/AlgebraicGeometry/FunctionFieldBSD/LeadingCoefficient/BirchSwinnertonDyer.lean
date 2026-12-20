module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.ReadScore
public import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Final deductions from arithmetic observations

One primary yields the order, then this order feeds back into the
observations for every prime. Summing prime-parts gives global
finiteness and exact rational leading value.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function Filter
open AddCommGroup (primaryComponent)

variable {S : Type*} [AddCommGroup S] {r : ℕ} {R : ℤ}

lemma single_prime {ℓ : ℕ} {x y reg u : ℤ}
    (obs : ∀ᶠ m in atTop, Readout S ℓ r m x y reg (u + m * (R-r)))
    (start : Finite (primaryComponent S ℓ) ∨ R = r) :
    R = r ∧ Finite (primaryComponent S ℓ) ∧ u = len ℓ (primaryComponent S ℓ) - x + reg := by
  obtain ⟨N,h⟩ := eventually_atTop.mp obs
  obtain ⟨n,hn,hr,h1,h2,h3,h4,h5⟩ : ∃ n : ℕ, N ≤ n ∧ 12*r+12 < n ∧ reg ≤ n ∧ y ≤ n ∧
      len ℓ (primaryComponent S ℓ) ≤ n ∧ u+x ≤ n ∧
      |len ℓ (primaryComponent S ℓ) - x + reg - u| < n :=
    ((eventually_ge_atTop N).and ((eventually_gt_atTop _).and
      ((eventually_ge_atTop reg.toNat).and ((eventually_ge_atTop y.toNat).and
      ((eventually_ge_atTop (len ℓ (primaryComponent S ℓ)).toNat).and
      ((eventually_ge_atTop (u+x).toNat).and
      (eventually_gt_atTop |len ℓ (primaryComponent S ℓ) - x + reg - u|.toNat))))))).exists.imp
      (fun _ h => ⟨h.1,h.2.1, by
        simp only [Int.toNat_le] at h
        omega⟩)
  have sq : 12*(n+n*r) < n*n := by
    rw [show 12*(n+n*r) = n*(12*r+12) by ring]; gcongr; omega
  specialize h (n*n) (by omega) (n+n*r) sq (by rw [Nat.sqrt_eq]; omega) (by omega)
  rw [Nat.sqrt_eq,Nat.cast_add, Nat.cast_mul n r] at h
  have : (0:ℤ) ≤ n*r := by positivity
  obtain ⟨fin,e⟩ := h (by omega) (by omega) (start.imp
    (fun f => ⟨f,by omega⟩) (fun hr => by rw [hr, sub_self, mul_zero]; omega))
  have hr' : R = r := by
    by_contra hne
    rw [← e, add_sub_cancel_left, abs_mul, Int.abs_natCast] at h5
    have : (1:ℤ) ≤ |R-r| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne); omega
    exact (lt_self_iff_false _).mp ((show (n:ℤ) ≤ ↑(n*n) by omega).trans
      (le_mul_of_one_le_right (by positivity) this) |>.trans_lt h5)
  rw [hr',sub_self,mul_zero,add_zero] at e
  exact ⟨hr',fin,e⟩

theorem conclude (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (tors : IsAddTorsion S)
    (one : ∃ ℓ : ℕ, ℓ.Prime ∧ Finite (primaryComponent S ℓ))
    {a d ν : ℚ} (ha : 0 < a) (hd : 0 < d) (hv : 0 < ν)
    (obs : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ m in atTop,
      Readout S ℓ r m (len ℓ (tor X)) (len ℓ (tor Y)) (padicValRat ℓ d)
        (padicValRat ℓ a - padicValRat ℓ ν + len ℓ (tor Y) + m * (R-r))) :
    R = r ∧ Finite S ∧ a = d * (Nat.card S : ℚ) * ν / ((torOrd X : ℚ) * torOrd Y) := by
  obtain ⟨ℓ,hℓ,h⟩ := one
  have rank := (single_prime (obs ℓ hℓ) (.inl h)).1
  have x : (0:ℚ) < torOrd X := Nat.cast_pos.mpr (torOrd_pos X)
  have y : (0:ℚ) < torOrd Y := Nat.cast_pos.mpr (torOrd_pos Y)
  obtain ⟨fin,card⟩ := global_card tors (a * torOrd X * torOrd Y / (ν * d))
    (by positivity) (by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨_,fin,e⟩ := single_prime (obs p hp) (.inr rank)
      refine ⟨fin,?_⟩
      have lx : len p (tor X) = padicValRat p (torOrd X) := len_eq ..
      have ly : len p (tor Y) = padicValRat p (torOrd Y) := len_eq ..
      rw [padicValRat.div, padicValRat.mul, padicValRat.mul, padicValRat.mul,← lx,← ly]
      · omega
      all_goals positivity)
  refine ⟨rank,fin,?_⟩
  rw [card]
  field_simp

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
