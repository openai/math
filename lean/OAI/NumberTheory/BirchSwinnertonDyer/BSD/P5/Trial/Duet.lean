module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real SharedCat
open P2 P3 P3.Odd P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable (R : Realization) [R.World] (P : Primary)

/-- Pair of pulses at cutoff `a` from prefix `[p,q)`, one raw and fast, one
exact and linear-cost up to prescribed precision `T`. Both compatible
for all durations and through-prefix exact. Prescribe a finite list
of tests (via positive integer `D`) for the raw pulse; error bound is
normalized by log modulus. No size controls on twist, prefix, cutoff;
price uses only prefix-to-room ratio and duration. Growth envelope `S`
controls also beyond requested precision. -/
def Duet : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ S : Growth,
    ∀ (x y : ℝ), x ≠ y →
    ∀ (b : Backdrop) (a p q T : ℝ) (D : ℕ),
    0 < a → p ≤ q → q < b.mass → 0 < D →
    ∃ F G : ∀ z, (R.kit P).L x p q ⟶ (R.kit P).L x p z,
      F q = 𝟙 _ ∧ G q = 𝟙 _ ∧ ∀ z, q ≤ z →
      (∀ u, z ≤ u →
        F u ≫ (R.kit P).crop x p u p z = F z ∧
        G u ≫ (R.kit P).crop x p u p z = G z) ∧
      (F z).over (R.live {x}) ∧ (G z).over (R.live {x,y}) ∧
      (R.kit P).Sends (G z) ⊤ ((R.kit P).V x b a p z) ∧
      (∀ (l : Nat.Primes) (n : ℕ), l.val ^ n ∣ D ∨ z - p ≤ exp T →
        let ε := ENNReal.ofReal (exp (-T) * (n * log l.val))
        erk ((R.eye l n).map (F z - G z)) ≤ ε ∧
        erk ((R.eye l n).map (F z) ≫ ((R.kit P).V x b a p z (l,n)).proj) ≤ ε) ∧
      (∀ t, 1 ≤ t → z - p ≤ exp t → q - p ≤ t * min a (b.mass - q) →
        price (F z) (C*t) (exp (-t)) ∧ price (G z) (S t) (exp (-t)) ∧
        (t ≤ T → price (G z) (C*t) (exp (-t))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
