module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- A binary-input binary-output protocol achieving the indicated
prediction sets `B` with input assignments `A`. -/
def BitCode {S I O : Type*} [LT O] (A : I → Finset S) (B : O → Finset S) : Prop :=
  ∃ y : (I → Bool) → O → Bool, Function.Injective y ∧
    ∀ o s, s ∈ B o → ∀ x x',
      (∀ i, s ∈ A i → x i = x' i) →
      (∀ j, j < o → y x j = y x' j) →
      y x o = y x' o

def BitIneq {S : Type*} (w : Finset S → ℝ) : Prop :=
  ∀ ⦃I O : Type⦄ [Fintype I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S), BitCode A B →
      ∑ i, w (A i) ≤ ∑ o, w (B o)

namespace Protocol

def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, p a * (-Real.log (p a))

variable {Ω O : Type*} {Y : O → Type*} [Fintype Ω] [LinearOrder O]

open Classical in
def event (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then p x else 0

def surprise (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) (x : Ω) : ℝ :=
  Real.log (event p fun z => ∀ j < o, y z j = y x j) -
  Real.log (event p fun z => ∀ j ≤ o, y z j = y x j)

/-- Entropy of output `o` conditioned on the preceding outputs. -/
def charge (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) : ℝ :=
  ∑ x, p x * surprise p y o x

end Protocol

open Classical in
/-- General entropy inequality. Use input alphabets restricted to the
support of each independent input variable. -/
def EntropyIneq {S : Type*} (w : Finset S → ℝ) : Prop :=
  ∀ ⦃I O : Type⦄ [Fintype I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S)
    (X : I → Type) (Y : O → Type) [∀ i, Fintype (X i)]
    (p : ∀ i, X i → ℝ) (y : (∀ i, X i) → ∀ o, Y o),
    (∀ i x, 0 < p i x) → (∀ i, ∑ x, p i x = 1) →
    Function.Injective y →
    (∀ o s, s ∈ B o → ∀ x z, (∀ i, s ∈ A i → x i = z i) →
      (∀ j < o, y x j = y z j) → y x o = y z o) →
      ∑ i, w (A i) * Protocol.entropy (p i) ≤
        ∑ o, w (B o) * Protocol.charge (fun x => ∏ i, p i (x i)) y o

structure Compression : Prop where
  upgrade : ∀ {S : Type u} {w : Finset S → ℝ},
    BitIneq w → EntropyIneq w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
