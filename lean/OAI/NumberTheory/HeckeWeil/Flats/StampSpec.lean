module

public import OAI.NumberTheory.HeckeWeil.Flats.Balance
public import OAI.NumberTheory.HeckeWeil.Flats.Sign
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp
open scoped Classical
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)

/-- Finite sites and supply wires. Connected on the paid (positive cost) wires. -/
structure Market where
  S : Type
  A : Type
  [finS : Fintype S]
  [finA : Fintype A]
  edge : A → Bool → S
  /-- Cost per unit. 0 denotes a **marked** wire: total marked width
  may not exceed the mark allowance. -/
  cost : A → ℚ
  nn : ∀ a, 0 ≤ cost a
  size : 2 ≤ Fintype.card S
  connected (P : S → Prop) :
    (∀ a, 0 < cost a → (P (edge a false) ↔ P (edge a true))) →
    ∀ x y, P x → P y
  ε : ℚ
  pos : 0 < ε

attribute [instance] Market.finS Market.finA

/-- Wires we'd like to produce; and the mark allowance. -/
structure Request (S D : Type) where
  edge : D → Bool → S
  width : D → ℕ
  mark : ℕ

variable {S D : Type}

def Request.mass [Fintype D] (r : Request S D) := (∑ i, r.width i) + r.mark

/-- Pins at both endpoints of each demand wire. -/
@[oom_inline] abbrev Pins (w : D → ℕ) := ∀ i, Bool → Bits (w i)

def ask {w : D → ℕ} (x : Pins w) : ℚ :=
  if ∀ i, x i false = x i true then 1 else 0

def distOn (p : Price ℚ S) (e : Bool → S) : ℝ := p.d (e false) (e true)

/-- Uniform price bound on request given upper bounds on supply prices.
A common y for the marked edges, with credit r.mark * y. -/
def Quote (M : Market) [Fintype D] (r : Request M.S D) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ (p : Price ℚ M.S) (y : ℝ), 0 ≤ y →
    (∀ a, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a) →
    (∀ a, M.cost a = 0 → distOn p (M.edge a) ≤ y) →
    ∑ i, r.width i * distOn p (r.edge i) ≤ z + r.mark * y

@[ext] structure Key (A : Type) (w b : ℕ) where
  width : A → Fin (w + 1)
  exponent : Signed b
  lo : Fin (b + 1)
  hi : Fin (b + 1)

section
variable (A : Type) [Finite A] (w b : ℕ)
derive_bus Key A w b
instance : Fintype (Key A w b) := .ofFinite _
end

variable {A : Type} {w b : ℕ}

@[oom_inline] abbrev Load (k : Key A w b) := ∀ a, Bits (k.width a).val

def pad {k : Key A w b} (y : Load k) : A → Bits w :=
  fun a i => if h : i.val < (k.width a).val then y a ⟨_, h⟩ else false

/-- How to implement locally, as a sum over keys. The key specifies
supply widths, low and high counters, and exponent for weighting. -/
structure Form (S A : Type) (d : D → ℕ) (w b : ℕ) where
  valid : Key A w b → Prop
  sign : S → Key A w b → Pins d → (A → Bits w) → SignType

variable {d : D → ℕ}

namespace Form
variable (F : Form S A d w b)

def digit (k : Key A w b) (x : Pins d) (y : Load k) (s : S) : SignType :=
  F.sign s k x (pad y)

def ticket [Fintype S] [Fintype A] (k : Key A w b) (x : Pins d) : ℚ :=
  2 ^ k.exponent.val * ∑ y : Load k, ∏ s, (F.digit k x y s : ℚ)

@[oom_inline] abbrev Choice := {k // F.valid k}

end Form

def marked (M : Market) (k : Key M.A w b) : ℕ :=
  ∑ a, if M.cost a = 0 then (k.width a).val else 0

def charges (M : Market) (k : Key M.A w b) : ℝ :=
  ∑ a, (k.width a).val * (M.cost a : ℝ)

@[oom_hint] def hardware (w b B : ℕ) :=
  B * (1 + w + b) * (1 + Nat.clog 2 (w + b)) ^ shield 100

/-- Implementation is exact as a sum, and has provisions for cutting
the sum to low-price terms, also when doing a batch of substitutions.
Balance gives control of the dropped contributions from two tails:
high lo (small error), then in the rest high hi (divisible error).
In the price bound there's a penalty proportional to lo + hi,
besides small rate loss and additive overhead. -/
structure Sound (M : Market) [Fintype D] (r : Request M.S D)
    (N L H B : ℕ) (F : Form M.S M.A r.width w b) : Prop where
  total (x) : ∑ k : F.Choice, F.ticket k.val x = ask x
  balance (x) : Balance L H (N * r.mass) (fun k : F.Choice => k.val.lo.val)
    (fun k => k.val.hi.val) (fun k => F.ticket k.val x)
  locality (s) (k) : F.valid k → ∀ (x x' : Pins r.width) (y y' : Load k),
    (∀ i t, r.edge i t = s → x i t = x' i t) →
    (∀ a t, M.edge a t = s → y a = y' a) →
    F.digit k x y s = F.digit k x' y' s
  widths (k) : F.valid k → ∑ a, (k.width a).val ≤ N * r.mass
  mark (k) : F.valid k → marked M k ≤ r.mark
  price (k) : F.valid k → ∀ z, Quote M r z →
    charges M k ≤ z + (M.ε : ℝ) * r.mass + N * (k.lo.val + (k.hi.val : ℝ)) + B
  test : Gates F.valid (hardware w b B)
  gate (s) : Gates (fun p : _ × _ × _ => F.sign s p.1 p.2.1 p.2.2) (hardware w b B)

def Offers (M : Market) (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : Form M.S M.A r.width w b, Sound M r N L H B F

/--
N chosen structurally before demand index type (important since
the number of demands can depend on pack size) and before accuracy.
Can pad capacities arbitrarily.
-/
class API : Prop where
  stamps (M : Market) : ∃ N, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B, 0 < B ∧ Offers M D N L H B

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
