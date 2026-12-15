module

public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.WindowPrice.Test

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

def Large : Prop :=
  (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

@[simps] def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

@[simps] def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

/-- The exact taps, lowered by a common offset `d`. -/
def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

/-- The flagged exact taps. -/
def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

lemma flag_only_taps (F : Spectral.Flag) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
