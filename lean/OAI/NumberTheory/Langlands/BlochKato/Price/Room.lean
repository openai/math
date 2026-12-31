module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rooms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

abbrev Mark (I : Type) := I →₀ ℕ

variable {I k : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

def Mark.tag (p : Finset I) (j : ℕ) : Mark I :=
  Finsupp.onFinset p (fun i => if i ∈ p then j else 0) (by intro i; split <;> simp_all)

def Mark.On (m : Mark I) (s : Set I) : Prop := (↑m.support : Set I) ⊆ s

section
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
  (C : Pre O K s)

namespace Pre

def mark (m : Mark I) : C.V :=
  C.toBase.op (m.support.subtype (· ∈ s))
    (fun i => (C.frame i).c (m i)) C.u

def label (m : Mark I) : Module.End K C.V := C.t (C.mark m)

def tag (p : Finset I) (j : ℕ) := C.label (.tag p j)

def pair (p : Finset I) (x y : C.V) : C.V := C.tag p 0 x + C.tag p 1 y

def Lives (p : Set I) (x : C.V) : Prop :=
  C.toBase.On (Subtype.val ⁻¹' p) x

/-- Simultaneous restriction using arms only in p. -/
def Gives {α : Type} (p : Set I) (x y : α → C.V) : Prop :=
  ∃ (t : Finset s) (_ : (↑t : Set s) ⊆ Subtype.val ⁻¹' p) (a : C.toBase.Maps),
    ∀ i, C.toBase.op t a (x i) = y i

def Supply (p : Set I) (x y : C.V) : Prop :=
  C.Gives p (fun _ : Unit => x) (fun _ => y)

end Pre

def Active (s : Set I) (p : Finset I) : Prop := p.Nonempty ∧ (↑p : Set I) ⊆ s

def soft (d x y : ℝ) := if d = 0 then max x y else (x ^ d⁻¹ + y ^ d⁻¹) ^ d

/-- Price on a pre-room. Width supplied as witness of tag law. -/
structure Charge (C : Pre O K s) where
  h : C.V → ℝ
  nn (x) : 0 ≤ h x
  zero : h 0 = 0
  unit : h C.u = 1
  prod (x y) : h (C.t x y) = h x * h y
  act (i a x) : h (C.act i a x) ≤ h x
  tag {p} : Active s p →
    ∃ d : ℝ, 0 ≤ d ∧ ∀ x y, C.Lives p x → C.Lives p y →
      h (C.pair p x y) = soft d (h x) (h y)

end

structure Room (k : Type) [NormedField k] [IsUltrametricDist k] (s : Set I)
    extends Pre (o k) k s where
  charge : Charge toPre
  ground (a : k) (x) : charge.h (a • x) = ‖a‖ * charge.h x

namespace Room

abbrev h (C : Room k s) := C.charge.h

def width (C : Room k s) (p : Finset I) : ℝ :=
  Real.log (C.h (C.toPre.pair p C.u C.u)) / Real.log 2

structure Hom {s' : Set I} (C : Room k s) (D : Room k s')
    extends C.toPre.Hom D.toPre where
  preserves (x) : D.h (map x) = C.h x

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
