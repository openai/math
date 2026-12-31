module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Derive

/-! Local derivations used by free steps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

def Cheap (S : Scene ι A R) (f : Signal A R) (o : Offer ι) :=
  ∀ ⦃g d⦄, w.Can S (w.loc o.1) g d → w.Can S (w.loc o.1) (f*g) (w.weight o + d)

variable {w} {o : Offer ι} {s : Spot ι} {h k : ℝ}

namespace Cheap

theorem tap (ht : (f,o) ∈ S) : w.Cheap S f o :=
  fun _ _ c => c.left ht

theorem zero : w.Cheap S 0 o := by intro g d c; rw [zero_mul]; exact .zero

theorem add (hf : w.Cheap S f o) (hg : w.Cheap S g o) : w.Cheap S (f+g) o := by
  intro _ _ c; rw [add_mul]; exact (hf c).add (hg c)

theorem smul (hf : w.Cheap S f o) (q : ℚ) : w.Cheap S (q • f) o := by
  intro _ _ c; rw [smul_mul_assoc]; exact (hf c).smul q

theorem neg (hf : w.Cheap S f o) : w.Cheap S (-f) o := by simpa using hf.smul (-1)

theorem sub (hf : w.Cheap S f o) (hg : w.Cheap S g o) : w.Cheap S (f-g) o := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem weaken (hf : w.Cheap S f (s,h)) (le : k ≤ h) : w.Cheap S f (s,k) :=
  fun _ _ c => (hf c).weaken (add_le_add (mul_le_mul_of_nonneg_left le (w.pos s)) le_rfl)

theorem mul (hf : w.Cheap S f (s,h)) (hg : w.Cheap S g (s,k)) :
    w.Cheap S (f*g) (s,h+k) := by
  intro u d c
  rw [mul_assoc]
  exact (hf (hg c)).weaken (by simp [weight,mul_add,add_assoc])

theorem pow (hf : w.Cheap S f (s,h)) (n : ℕ) : w.Cheap S (f ^ n) (s,n*h) := by
  induction n with
  | zero =>
    intro u d c
    simpa [weight] using c
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hf

theorem can (hf : w.Cheap S f o) : w.Can S (w.loc o.1) f (w.weight o) := by
  simpa using hf .one

theorem derive (hf : w.Cheap S f o) : w.Derive S (f,o) := by
  cases o
  intro n
  exact ((hf.pow n).can).weaken (by simp [weight,mul_left_comm])

theorem free (hf : w.Cheap S f o) (fin : S.Finite) (leg : Legal (insert (f,o) S)) :
    w.P (insert (f,o) S) ≤ w.P S :=
  hf.derive.free fin leg

end Cheap

variable (w)

theorem operator [Fintype I] (g : I → Signal A R) (r : I → A)
    (cent : ∀ j u, Commute (g j) u) (h : ℝ)
    (old : ∀ j, (g j, .mark 0, h) ∈ S) :
    w.Derive S ((∑ j, g j * AddMonoidAlgebra.single 0 (r j)), .mark 0, h) := by
  intro n
  let u := ∑ j, g j * AddMonoidAlgebra.single 0 (r j)
  rw [sub_zero]
  change w.Can S (w.loc _) (u ^ n) (n * w.weight (.mark 0,h))
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact .one
  | succ n ih =>
    have step : u ^ (n+1) = ∑ j, (g j * u ^ n) * AddMonoidAlgebra.single 0 (r j) := by
      calc
        _ = ∑ j, u^n * (g j * AddMonoidAlgebra.single 0 (r j)) := by
          rw [← Finset.mul_sum,pow_succ]
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,(cent j _).eq]
    rw [step,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact .sum _ (fun j => (ih.left (old j)).right _)

theorem root {n : ℕ} (hn : 0 < n) (le : h ≤ k)
    (old : (f,s,h) ∈ S) (exp : (f ^ n,s,n*k) ∈ S) :
    w.Derive S (f,s,k) (w.scale s * (n * (k - h))) := by
  intro m
  have have1 := ((Cheap.tap (w := w) old).pow (m%n)).mul ((Cheap.tap exp).pow (m/n))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at have1
  apply have1.can.weaken
  change (m:ℝ) * (w.scale s * k) - _ ≤ w.scale s * (_ + _)
  rw [mul_left_comm, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (w.pos _)
  have eq : ((m%n:ℕ):ℝ) + n * ((m/n:ℕ):ℝ) = (m:ℝ) := by exact_mod_cast Nat.mod_add_div m n
  rw [← eq]
  nlinarith [mul_nonneg (sub_nonneg.mpr
    (show ((m%n:ℕ):ℝ) ≤ n by exact_mod_cast (Nat.mod_lt m hn).le)) (sub_nonneg.mpr le)]

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
