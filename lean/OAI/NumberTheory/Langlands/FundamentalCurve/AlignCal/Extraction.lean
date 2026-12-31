module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
public import OAI.Probability.Langlands.Bipolar

/-!
# Wire extraction interface

A finite bookkeeping step. A `Feed` says:
* common sector price c on the fullTrace probe (no normalization);
* paid prices on each wired block with matching permutation on active
  pins. In A, a possibly larger active set is paid at both pins; pin
  slots embedded via an injection (from actual slots to both sides).
  In B, desired active width signs.
* exact right active set, enabling deactivation.

Then one can wire, using rational B wires, obtaining Calibration and
retaining any trace-deficit bound (`D` is a chain, `s` its slopes;
by sector-semistability applied to the difference trace).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Entangle Gap

def RatWire {I ι : Type} (W : Wire I ι) : Prop :=
  ∀ i j, ∃ q : ℚ, W 1 i j = q

namespace Extract

open Probability.Langlands

def fullTrace {α J : Type} [Fintype α] [Fintype J] [DecidableEq α]
    [DecidableEq J] (sc : α → ℝ) : Test (α ⊕ J ⊕ J) :=
  (∑ i : α, probe 0 (Pi.single (.inl i) (sc i))) +
    ∑ j : J ⊕ J, probe 1 (Pi.single (.inr j) 1)

abbrev Knob (I : Type) := I × (Fin 2 × Bool)
abbrev Pin (I : Type) := I × Fin 2
abbrev Key (I : Type) := Pin I ⊕ Pin I
abbrev Socket (α I : Type) := α ⊕ Knob I ⊕ Knob I

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {α I σ : Type} [Fintype α] [Fintype I] [Fintype σ]
  [DecidableEq α] [DecidableEq I] {X : σ → C}

structure Feed (M : Match I σ) (P : Placard X (Socket α I))
    (sc : α → ℝ) (b : Knob I → Bool) (c ε : ℝ) : Prop where
  price (s) : P.slope s (fullTrace sc) = c
  right : ∃ R : Finset I, ∀ s i, i ∈ M.A ↔ M.p s i ∈ R
  bits : ∀ i ∈ M.A, ∀ d t, b (i,d,t) = t

  paysA : ∃ (A₀ : Finset I) (tag : α → Key I), M.A ⊆ A₀ ∧ Function.Injective tag ∧
    ∀ s, ∃ u v : Pin I → ℝ, (∀ j, |u j| ≤ ε) ∧ (∀ j, |v j - 1| ≤ ε) ∧
      ∀ (z : Key I → ℝ) (q : Socket α I → ℝ),
        (∀ i, q (.inl i) = sc i * z (tag i)) →
        P.slope s (probe 0 q) =
          ∑ i ∈ A₀, ∑ d : Fin 2,
            let x := z (.inl (i,d))
            let y := z (.inr (M.p s i,d))
            u (i,d) * (x^2 - y^2) + v (i,d) * x * y
  paysB (s q) :
    P.slope s (probe 1 q) =
      ∑ j, -(2 * bipolar (b j)) *
        (q (.inr (.inl j)) + q (.inr (.inr (M.p s j.1,j.2))))^2

variable {ι : Type} [Fintype ι]

@[instance_reducible] def base (M : Match I σ) (P : Placard X ι) (W : Wire I ι) :
    RawBase C where
  S := σ
  ι := ι
  I := I
  X := X
  P := P
  wire := W
  M := M

end Extract
open Extract

class ExtractionAPI : Prop where
  wire
    {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {α I σ : Type} [Fintype α] [Fintype I] [Fintype σ]
    [DecidableEq α] [DecidableEq I] {X : σ → C}
    {κ : Fin 2 → ℝ} {c ε : ℝ} {M : Match I σ}
    {P : Placard X (Socket α I)} {sc : α → ℝ} {b : Knob I → Bool} :
    P.Regular κ → Feed M P sc b c ε →
    ∃ W : Wire I (Socket α I), RatWire W ∧ (base M P W).Calibrated ε ∧
      ∀ {m : ℕ} (D : FlagChain (Sb (bipro X)) m) (s : Fin m → ℝ),
        Antitone s → (∀ i, P.chart.reg (D.cut i)) →
          D.readout (P.chart.d (fullTrace sc)) s - c * D.readout rk s ≤
            D.readout (P.chart.d (rawTrace W)) s
