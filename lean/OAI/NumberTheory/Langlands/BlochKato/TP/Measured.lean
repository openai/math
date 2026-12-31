module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Subdivision
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Size

/-!
# Packets with entropy

Standard assumptions on measured budgets:
* `[B.toSpectrum.Resonates E]` (equivariance),
* `[B.FiniteLength E]` (Stone, compact wires, finite lengths on positive bands).

These are **not** built into further hypotheses, unless specified.
Seen also as layers with `Measured`.

* `Calibrated`: length invariant on dilating frequency+cost by positive integers.
* `Radial`: closed, calibrated, lengths locally bounded per unit span.
* For exact volume formula, see `Volume`.
-/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {U : Type}

namespace Layer

variable {A : Spectrum R} [Preorder U] (L : Layer A U) (E : Point) [Module E.R R]

structure Measured : Prop where
  stone : E.Stone R
  compact (I : Band) (d : U) : E.Compact (L.level I d : Set R)
  finite {I : Band} (h : I.Pos) (d : U) : E.size (L.level I d) ≠ ⊤

theorem Measured.tidy {L : Layer A U} {E : Point} [Module E.R R] (h : L.Measured E)
    {I : Band} (hi : I.Pos) (d : U) : E.Tidy (L.level I d) :=
  ⟨h.stone, h.compact I d, h.finite hi d⟩

/-- Dilation invariance of length. -/
def Calibrated [SMul ℕ U] : Prop :=
  ∀ ⦃I : Band⦄, I.Pos → ∀ (d : U) (n : ℕ) (hn : 0 < n),
    E.size (L.level (I.stretch n hn) (n • d)) = E.size (L.level I d)

end Layer

namespace Budget

variable [AddCommGroup U] [Lattice U] (B : Budget R U) (E : Point) [Module E.R R]

class FiniteLength : Prop where
  stone : E.Stone R
  wire_compact (I : Band) (d : U) : E.Compact (B.wire I d : Set R)
  wire_finite {I : Band} (h : I.Pos) (d : U) : E.size (B.wire I d) ≠ ⊤

theorem finiteLength_iff : B.FiniteLength E ↔ B.layer.Measured E := by
  constructor
  · rintro ⟨hs, hc, hf⟩; exact ⟨hs, hc, hf⟩
  · rintro ⟨hs, hc, hf⟩; exact ⟨hs, hc, hf⟩

section

variable [B.FiniteLength E]

theorem measured : B.layer.Measured E :=
  (B.finiteLength_iff E).mp inferInstance

include B in
theorem stone : E.Stone R := (B.measured E).stone

theorem wire_compact (I : Band) (d : U) : E.Compact (B.wire I d : Set R) :=
  (B.measured E).compact I d

theorem wire_finite {I : Band} (h : I.Pos) (d : U) : E.size (B.wire I d) ≠ ⊤ :=
  (B.measured E).finite h d

theorem wire_tidy {I : Band} (h : I.Pos) (d : U) : E.Tidy (B.wire I d) :=
  (B.measured E).tidy h d

end

/-- Closed, calibrated and length locally bounded per unit span.
Usually used alongside the resonance and finite length type classes. -/
structure Radial [Module ℝ U] : Prop where
  closed : B.Closed
  calibrated : B.layer.Calibrated E
  shrink {I : Band} (h : I.Pos) (d : U) :
    ∃ C : ℝ, 0 < C ∧ ∀ J ≤ I, E.dime (B.wire J d) ≤ C * J.span

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
