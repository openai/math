module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Coupon
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.OCRealization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.OC.Splitting

/-!
# Ordinary outside budgets

The measured-entry budget condition in the shifted sensor comparison
(`PF.Rail.pf`) applies in particular with any outside budget from the ordinary
coordinates, and arbitrary measured coefficients, even entry-dependent.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Outside
open scoped Ac
open Arith OC

variable {B : Base} {s : Scale} {F : LField} {E : Finset Nat.Primes}

private theorem split_sum {R : Arith} {ι : Type} {S : Finset ι}
    {v : R.Place} {D : ι → R.Twist} {c : ι → ℝ}
    (h : ∀ i, (D i).Split v (c i)) : (∑ i ∈ S, D i).Split v (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Twist.split_zero (v := v)
  | insert i S hi ih => simpa [hi] using (h i).add ih

theorem ordinary [B.Regular] (r : Realization s B)
    (m : Divisor s F) (h : ∀ v : FinPlace F, v.p ∈ E → m.coeff (.finite v) = 0)
    (b : Nat.Primes → ℝ) :
    ∃ o : Outside B E, o.D = r.twist m + ∑ p ∈ E, (B.prime p).twist (b p) ∧
      o.b = b ∧ o.degree = m.deg := by
  have g := (r.good F).twistLaw
  refine ⟨⟨_, b, ?_, ?_⟩, rfl, rfl, ?_⟩
  · exact ⟨r.twist (m ⊔ 0) + ∑ p ∈ E, (B.prime p).twist (max (b p) 0),
      add_nonneg (g.nonneg le_sup_right) <|
        Finset.sum_nonneg fun p _ => (B.prime p).twist_nonneg (le_max_right ..),
      add_le_add (g.mono le_sup_left) <|
        Finset.sum_le_sum fun p _ => (B.prime p).twist_mono (le_max_left ..)⟩
  · intro p hp
    have h₁ := splitPrime r m p 0 (fun v hv => h v (by rw [hv]; exact hp))
    have h₂ q : ((B.prime q).twist (b q)).Split (B.prime p) (if p = q then b q else 0) := by
      split
      · subst q; exact Twist.split_path _
      · rename_i e
        exact (B.coprime_prime e).twist_split _
    simpa [hp] using h₁.add (split_sum (S := E) h₂)
  · simp [degree, g.deg]

theorem common [B.Regular] (r : Realization s B)
    (m : Divisor s F) (h : ∀ v : FinPlace F, v.p ∈ E → m.coeff (.finite v) = 0)
    {ι : Type} [Finite ι] {X Y : B.R.Bundle} {f : ι → Mor X.gen Y.gen}
    (hf : ∀ i, ∃ b : Nat.Primes → ℝ,
      X.Budget Y (f i) (r.twist m + ∑ p ∈ E, (B.prime p).twist (b p))) :
    ∃ o : Outside B E, o.degree = m.deg ∧ ∀ i, X.Budget Y (f i) o.D := by
  choose b hb using hf
  obtain ⟨a, ha⟩ := (Set.finite_range b).bddAbove
  obtain ⟨o, e, -, hd⟩ := ordinary r m h a
  refine ⟨o, hd, fun i => (hb i).mono ?_⟩
  rw [e]
  exact add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
    (B.prime p).twist_mono (ha (Set.mem_range_self i) p))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Outside
