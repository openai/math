module

public import OAI.NumberTheory.BSD.C04.D.Sym
public import OAI.NumberTheory.BSD.C04.Herm.Split

/-! # Triangle witness rule on a tape -/

@[expose] public section

namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR

variable {ι : Type} {pr : Set Nat.Primes}

/-- Wall configurations needed in the triangle rule.
Use only a split block on two axes with label pair `j,-j`, and both
assignments of the second axis and diagonal to the second and third wall.
Thus `u` always uses the first axis, and in both assignments `w` admits a
presentation as the sum wall of suitable presentations of `u` and `v`. -/
def TapeTriangle (A : Herm ι ℚ) (u v w : Wall ι) : Prop :=
  ∃ (y z : ι) (j : ℤ), y ≠ z ∧ A.SplitFour y ∧ A.SplitFour z ∧
    u = (Col.axis y).wall j ∧
    ((v = (Col.axis z).wall (-j) ∧ w = (Col.pair y z).wall 0) ∨
     (v = (Col.pair y z).wall 0 ∧ w = (Col.axis z).wall (-j)))

def WitnessRule [Finite ι] {L : Type*} [RankLat L] (X : State ι)
    (g : TapeSym ι pr → L) (sp : L → Prop) : Prop :=
  ∀ {u v w : Wall ι}, TapeTriangle X.1 u v w →
    ∀ T : ℚ, 0 < T → T ≤ 1.03 →
      ∃ c : L, sp c ∧ X.rank * (T:ℝ)^2 / 32 ≤ len c ∧
        c ≤ g (.wall w T) ∧
        ∀ s : ℚ, 0 ≤ s → s ≤ T → c ≤ g (.wall u s) ⊔ g (.wall v (T-s))

end OAI.NumberTheory.BSD.C04
