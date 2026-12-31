module

public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Word
public import OAI.Geometry.Langlands.EF.Scale
public import OAI.Geometry.Langlands.EF.Precision
public import OAI.Geometry.Langlands.EF.XorCore
public import OAI.Geometry.Langlands.EF.Cheap

/-!
# Tag removal theorem (statement)

Tag removal in the EF argument. In a particular highly replicated tensor,
the theorem expands out the tagged permutations, at small trivalent volume,
if we work approximately and allow discarding low-price tensors.

More precisely, fix a trivalent tensor with tagged permutations,
with pins for `k` directions of rails (two sides ± per direction)
**and** some auxiliary pins. Take its product over a set of workers.
Up to errors, this expands into a sum of dyadically shifted tensors
that come from one fixed trivalent network (with an XOR-lift symmetry).
Which terms appear with what multiplicity is itself trivalent of *tiny*
volume. Errors are considered as tensors on rail axes (each axis
aggregating over all workers), fixing all auxiliary pins.

The hypothesis on the spectrum under which we
will prove `Theorem` is supplied separately.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag

open Filter

abbrev Workers (s : Scale) := s.Lane × s.Core

/-- Pins of *one* worker. -/
abbrev Pin (s : Scale) (k : ℕ) (β : Type) :=
  (Axis k → BitVec s.r) × β

/-- Settings of one lane. -/
abbrev Label (s : Scale) := BitVec (s.tiny 12 / s.H)

structure Output (s : Scale) (k : ℕ) (β : Type) where
  coeff : (s.Lane → Label s) × s.Cost → ℤ
  body : (s.Lane → Label s × (s.Core → Pin s k β)) → ℤ

variable {s : Scale} {k : ℕ} {β : Type}

def Output.eval (o : Output s k β) (x : Workers s → Pin s k β) : ℚ :=
  ∑ᶠ τ, ∑ᶠ j,
    2 ^ s.exp j * (o.coeff (τ, j) : ℚ) *
      o.body (fun l => (τ l, fun i => x (l, i)))

structure Output.Good [Bits β] (o : Output s k β) : Prop where
  tv : TV (s.tiny 11) o.coeff
  support τ j : o.coeff (τ, j) ≠ 0 → (s.exp j).natAbs ≤ s.e ^ 2
  xv : XV (s.e * s.t ^ 16 / s.H) o.body

/-- Error specification. After fixing auxiliary pins, we allow a cheap, tame
tensor plus noise. -/
def Err (s : Scale) (k : ℕ) {I : Type} [Finite I] (price : ℝ) (height prec : ℤ)
    (T : (I → Pin s k β) → ℚ) : Prop :=
  ∀ b : I → β,
    ∃ z : (Axis k → I → BitVec s.r) → ℚ,
      Cheap price z ∧ (∀ a, Tame height (z a)) ∧
        ∀ a, Noise prec (T (fun i => (fun j => a j i, b i)) - z a)

def At (s : Scale) (k : ℕ) (δ : ℝ) (c : ℕ) : Prop :=
  ∀ (β : Type) [Bits β], width β ≤ s.r * s.t →
    ∀ R : Pin s k β → ℤ,
      HasTag s.h s.h (s.r * s.t ^ 4) (s.r * s.t ^ 4) R →
        ∃ o : Output s k β,
          o.Good ∧ Err s k ((2 * (k : ℝ) - δ) * s.e) ((s.e : ℤ) ^ 2) ((c : ℤ) * s.e)
            (fun x => (∏ᶠ i, (R (x i) : ℚ)) - o.eval x)

/-- Tag removal. The positive price gap works for arbitrarily high precision. -/
def Theorem (k : ℕ) : Prop :=
  ∀ L : ℕ, 100 ≤ L →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℕ, ∀ᶠ n in atTop, At ⟨L, n⟩ k δ c

end OAI.Geometry.Langlands.EF.Tag
