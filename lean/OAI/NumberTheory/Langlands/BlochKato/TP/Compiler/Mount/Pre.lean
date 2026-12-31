module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Plan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles

/-!
# Mounting: the pre-Join stage

Requirements on the arithmetic stencils.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

open Script MPoly Spec

variable {C : Ac.{0}} [Abel C]

section
variable {P : Type} [AddCommGroup P] [SemilatticeSup P] {g : Grid C P}
  {R : Type} [CommRing R]

/-- Invertible with exact charge in both directions. -/
def Moves (f : R →+* g.Actor) (x : R) (d : P) : Prop :=
  (f x).Shifts d ∧ ∃ y : R, x * y = 1 ∧ (f y).Shifts (-d)
end

variable {n : ℕ} {T P : Type}
  [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def Pre (p : Plan n T) (B : T → Box (Axes n)) (E : Set (Word T))
    (pin : Pin →+ P) (Y : Grid C (Fin n → P)) (N : ℕ) (D : ℝ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (f : R →+* Y.Actor) (s : T → Stencil (Fin n) R),
    (∀ x : R, ∃ d, (f x).Shifts d) ∧
    p.Arithmetic (fun x c => (f x).Shifts (fun i => Poles.box (c i))) s B E N D ∧
    (∀ (i : Fin n) d, Poles.width d = 0 → ∃ x, Moves f x (Pi.single i d)) ∧
    (∀ i, ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
      Moves f (s ((p.contact i).scalar a r)).total
        (Pi.single i (pin ((r : ℝ) • Pin.log a))))

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
