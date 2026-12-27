module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength

/-!
# Packing with generating digits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe d v r u

open SharedCat Probe Probe.RAb Vol

variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {P : Probe.{u}} [P.Saturated]

def radixTest (W : QForm P) (D : W.model.src.Part) (b : ℕ) : RecoverySlot W :=
  fun B X Y => ∀ {U : P.C} (x : Fin B → W.model.src U),
    (∀ i, D (x i)) →
    (rationalCut X).part (Frac.ι none W.model.src (∑ i, (b^i.val) • x i)) →
    ∀ i, (rationalCut Y).part (Frac.ι none W.model.src (x i))


/-- Transport & packing condition in a given degree,
on the given discrete lattice. Require it on a generating family
of pointed subsets (need not cover). We allow all data, not just
radix and slope choices, to depend on the family member. -/
def Series.Packed (S : Series σ) (W : RObj R (QForm P)) (j : ℤ) : Prop :=
  ∃ F : Set W.X.model.src.Part, (⨆ D ∈ F, D).span = ⊤ ∧
    ∀ D ∈ F, ∃ (b : ℕ) (T : RTests σ), 2 ≤ b ∧
      T.Good.{d,v} S W QForm.rank QForm.entropy (radixTest W.X D b) j

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
