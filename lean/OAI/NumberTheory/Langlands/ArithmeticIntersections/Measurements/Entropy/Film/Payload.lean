module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Machine

/-!
# Payload API (output of R)

The R/K boundary, in the form used by the perturbation step in I.
The low inputs have basis coordinates in [0,P^n). Additionally a number of bits (possibly zero),
each with secondary noise bits as in a marker. The payload for one lane combines all these inputs.

The residual Q in `Build` is the quietness obligation. It will be true if the inputs are quiet.
Conversely, if the payload is quiet, so are all inputs (and thus Q is true).

We prescribe secondary octaves explicitly. Slot counts are 1 through `slotCount` (some
can be unused). All use the *same* coefficient 2^D. We do not use the primary octave to build
the payload.

Constants are relative only to the field parameters P. `a` is u exp x, `b` is u exp y.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Filter
open Real (exp)

variable {O : Type} [CommRing O] {Ω : Type}

def slotCount : ℕ := 100000000

def start (a : ℝ) (k : ℕ) : ℝ := (a/(2*slotCount)) * (0.98*k)

def IsBit (x : Ω → O) : Prop := ∀ w, x w = 0 ∨ x w = 1

/-- One input bit and its noises. -/
structure Pin (Ω O : Type) [CommRing O] where
  bit : Ω → O
  noise : Fin slotCount → Ω → O
  bit_is : IsBit bit
  noise_is (k) : IsBit (noise k)

variable (P : Params O)

structure Test.Ready {P : Params O} (s : Test P Ω) (a : ℝ) (D : ℕ) (u : Pin Ω O) : Prop where
  bit : s.Good u.bit
  noise (k) : s.Good (u.noise k)
  quiet (k) : s.Quiet (u.noise k)

  tag (k : Fin slotCount) :
    s.Tagged (start a (k.val+1)) (2*start a (k.val+1)) 1 (2^D*u.bit + u.noise k)

abbrev Columns (t : ℕ) := P.box.Index × Fin t

def Test.Low {P : Params O} (s : Test P Ω) (r : ℕ) (a b g : ℝ) (x : Ω → O) : Prop :=
  s.Good x ∧ s.Tagged (r*a*exp (-exp (-g))) (r*b*exp (exp (-g))) r x

/-- Payload for one lane, uniform in frequencies. Width excess `W`. -/
def Payload (L r n t D : ℕ) (g W : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b ≤ 1.85*a →
  ∀ {Ω : Type} (R : Rig P Ω)
    (low : Fin L → Ω → O) (u : Columns P t → Pin Ω O),
    (∀ i w, P.box.InBox (P.p^n) (low i w)) →
    Build R.machine (L * exp (-g))
      (fun y => P.box.Bound y ((P.p : ℝ)^(L*n+t) * exp W))
      (fun y s Q =>
        (∀ i, s.Low r a b g (low i)) →
        (∀ i, s.Ready a D (u i)) →
        s.Good y ∧ s.Tagged ((↑(L*r) : ℝ)*a) ((↑(L*r) : ℝ)*b) (L*r) y ∧
        (s.Quiet y ↔ (∀ i, s.Quiet (low i)) ∧ ∀ i, s.Quiet (u i).bit) ∧
        (s.Quiet y → Q))

/-- The API for payloads, combining plain and marked variants. -/
def Payloads : Prop :=
  ∀ {O : Type} [CommRing O] (P : Params O),
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ ⦃g : ℝ⦄, 100 ≤ g → ∀ ⦃j : ℕ⦄, 0 < j →
    let L := P.p^j
    (∀ r n : ℕ, 0 < r → Payload P L r n 0 0 g (C*L*g)) ∧
    (P.p = 2 →
      ∃ t : ℕ, L*g ≤ (t : ℝ) ∧ (t : ℝ) ≤ C*L*g ∧
      ∀ D : ℕ, C*g ≤ D → ∀ᶠ n in atTop, Payload P L 1 n t D g C)

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
