module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Prod

/-!
# TP pair profile interface

For Paper 9. Pair kernel sharpness (cf. PC2 and ACT), as conditions on slots
`Z d p` in terms of rectangle wires, a pole-width function, and a catalogue of
rates (Euler expressions with thresholds), tests (one-sided rectangle decrements)
and guards (CRT charges).

`Catalog.Sharp` does not itself impose that slots are defined by tests; the formula
using tests is `Catalog.z` (requires lattice infima); some bridges have a weaker
bounded-meet hypotheses region or use length-lattice limits rather than literal
intersection. Nor does `Catalog.Sharp` include lengths or pullbacks of the rectangle
wires, which are separate axioms of the application, or any of the other components
of a frame.

False is first coordinate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Seam and two decrements together. -/
abbrev Catalog.Fee (D P : Type*) := D × (Bool → P)

/-- Prescription of pair seam numerical data, on depth type D and pole type P. -/
structure Catalog (D P : Type*) where
  width : P → ℝ
  /-- Depths in range. -/
  Good : D → Prop
  Test : D → P → P → Prop
  /-- Depth, two mass terms μ ν, energy, threshold. -/
  Rate : D → ℝ → ℝ → ℝ → ℝ → Prop
  /-- Two target fees, a sufficient source fee, and threshold. -/
  Guard : Catalog.Fee D P → Catalog.Fee D P → Catalog.Fee D P → ℝ → Prop

namespace Catalog

variable {D P L : Type*} (c : Catalog D P)

section

variable [Preorder P] [AddCommGroup P]

/-- Pair sharpness requirements on a given slot family.

Length factor f already accounts for passive widths.
Standalone formulation without length nonnegativity hypotheses on abstract lattice L. -/
structure Sharp [Lattice L] (W : (Bool → P) → L) (Z : D → (Bool → P) → L)
    (len : L → ℝ) (f : ℝ) : Prop where
  pull {d p q} : c.Good d → p ≤ q → W p ⊓ Z d q = Z d p
  lower {d μ ν E r p} : c.Good d → c.Rate d μ ν E r →
    μ < c.width (p false) → ν < c.width (p true) →
    ((c.width (p false) - μ) * (c.width (p true) - ν) - E) * f ≤ len (Z d p)
  upper {d μ ν E r p} : c.Good d → c.Rate d μ ν E r →
    len (Z d p) ≤ max (c.width (p false) - μ) 0 * max (c.width (p true) - ν) 0 * f
  high {d μ ν E r p} : c.Good d → c.Rate d μ ν E r →
    r < c.width (p false) → r < c.width (p true) →
    len (Z d p) = ((c.width (p false) - μ) * (c.width (p true) - ν) - E) * f
  guard {A B C r p} : c.Guard A B C r → c.Good A.1 → c.Good B.1 → c.Good C.1 →
    r < c.width (p false) → r < c.width (p true) →
    Z C.1 (p - C.2) ≤ Z A.1 (p - A.2) ⊔ Z B.1 (p - B.2)

end

section
variable [AddCommGroup P]

/-- Bounded meet characterization on good depths. -/
def Filled [Lattice L] (W : (Bool → P) → L) (Z : D → (Bool → P) → L) : Prop :=
  ∀ {d}, c.Good d → ∀ p a,
    a ≤ Z d p ↔ a ≤ W p ∧ ∀ x y, c.Test d x y →
      a ≤ W (p - Pi.single false x) ⊔ W (p - Pi.single true y)

variable [CompleteLattice L] (W : (Bool → P) → L)

/-- Slot at depth d restricted by all tests. -/
def z (d : D) (p : Bool → P) :=
  W p ⊓ ⨅ x, ⨅ y, ⨅ (_ : c.Test d x y),
    (W (p - Pi.single false x) ⊔ W (p - Pi.single true y))

theorem le_z_iff {a : L} {d : D} {p : Bool → P} :
    a ≤ c.z W d p ↔ a ≤ W p ∧ ∀ x y, c.Test d x y →
      a ≤ W (p - Pi.single false x) ⊔ W (p - Pi.single true y) := by
  simp only [z, le_inf_iff, le_iInf_iff]

theorem z_le (d : D) (p : Bool → P) : c.z W d p ≤ W p := inf_le_left

theorem z_filled : c.Filled W (c.z W) := fun _ _ _ => c.le_z_iff W

end

section
open scoped NNReal

/-- Effective charge. -/
def Effective [Zero P] [LE P] (A : Fee D P) : Prop :=
  c.Good A.1 ∧ 0 ≤ A.2

variable [Add D] [Add P] [Zero P] [LE P] [SMul ℝ≥0 D] [SMul ℝ≥0 P]

/-- Asymmetric guard prescription for triangle transfer at pulses. -/
def PulseGuard (A B C : Fee D P) (r : ℝ) : Prop :=
  ∃ (O U V : Fee D P) (α β : ℝ≥0), c.Effective O ∧ c.Effective U ∧
    c.Effective V ∧ c.Effective C ∧
    α + β = 1 ∧ A = O + α • U ∧ B = O + β • V ∧
    ∀ s t : ℝ≥0, s + t = 1 → c.Guard (O + s • U) (O + t • V) C r

def pulse : Catalog D P := { c with Guard := c.PulseGuard }

end

end Catalog
end OAI.NumberTheory.Langlands.BlochKato.TP
