module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Sunny

/-!
# Lower bound on the pricing slope in sunny weather
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Mandate

lemma sigma_le_one {Leg : Type} {c : ClockData Leg} {I : Type*} [Fintype I]
    {σ : ℝ} {z : I → c.Color} {h : I → ℚ}
    (a : Load c σ z h) (i : I) : σ ≤ 1 := by
  by_contra! bad
  have pos := zero_lt_one.trans bad
  have le : (h i : ℝ) ≤ ∑ j, (h j : ℝ) :=
    Finset.single_le_sum (f := fun j => (h j : ℝ))
      (fun j _ => pos.le.trans (a.base j)) (Finset.mem_univ i)
  exact a.total.not_gt (one_lt_mul_of_lt_of_le bad
    ((bad.le.trans (a.base i)).trans le))

lemma Ordered.C_big {Leg : Type} [Fintype Leg]
    {c : ClockData Leg} {D : Domain c} {t : TariffCard}
    (o : Ordered D t) (le : D.σ ≤ 1) : 2 < t.C := by
  have hg : (1:ℝ) < t.g := by exact_mod_cast o.g_large
  have := o.wide le
  have lt : (2:ℝ) < t.C := by linarith
  exact_mod_cast lt

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {t : TariffCard} {P : Site l y} {L : Layout P}

lemma Sunny.sigma_le (s : Sunny D L) : D.σ ≤ 1 :=
  sigma_le_one s.red.left P.i

lemma Sunny.C_big (s : Sunny D L) (o : Ordered D t) : 2 < t.C :=
  o.C_big s.sigma_le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
