module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut

/-!
# Split API: uniform in models

These splits use only broad budgets. All input requests and bounds
are imposed on all route sections. We want a split with uniform
conclusions, and a free extension obtained by appending programs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family.World

variable {A : Family p N κ} (w : A.World)

/-- Strong free extension, even for broad budgets, uniformly over the
family (not just sectionwise). Appends programs. -/
def Wide (v : A.World) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ᶠ n in A.U, ∃ a : ℝ, ∀ i,
    Append (A.scene n i) (w.k n) (v.k n) ∧
    Bounded (A.scene n i) 1 (w.k n) (v.k n) a (a+z)

/-- Compact uniformly in broad sections. -/
def AllCompact (X : Raw p Ls) : Prop :=
  ∃ t b c k, ∀ r, (w.via r).Left t X b c ∧ (w.via r).Right t X b k

/-- Ray uniformly in broad sections. -/
def AllRay (a : Apt N) (X : Raw p Ls) (f : Assembly.Price) : Prop :=
  ∃ g : Assembly.Price, ∀ r, ∀ z : ℝ, 0 ≤ z → (w.via r).Secured a X (g + z • f)

end Family.World

/-- Uniform splits for the family. -/
class WideAPI (A : Family p N κ) : Prop where
  vertical {w : A.World} {t X b} (hx : ∀ r, (w.via r).Val t X b) {c} (hc : c ≠ 0) :
    ∃ v, w.Wide v ∧ ∃ Y, ∀ r, (v.via r).Cut t X b c Y
  split {w : A.World} {X} (hx : w.AllCompact X) (a) {h : Assembly.Price}
      (hd : h.1 ≠ 0) (hb : 0 < h.2) :
    ∃ v, w.Wide v ∧ ∃ Y, v.AllCompact Y ∧ v.AllRay a Y h ∧ v.AllRay a (X-Y) (-h) ∧
      ∀ r, (v.via r).Sight Set.univ Y

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
