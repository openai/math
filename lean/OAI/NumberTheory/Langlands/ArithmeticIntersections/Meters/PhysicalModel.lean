module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OnDigit.Model
public import OAI.NumberTheory.Langlands.Digit.Physical
public import OAI.NumberTheory.Langlands.Digit.PPower
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Physical digit model

Specification at a single rate `w > 0` and prime, in a local or evaluated state geometry.
See Paper 1 `realization:physical-digits`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab

/-- The finite-label gate of an additive equivalence. -/
def isoGate {D E : ALab finiteKit} (f : D ≃+ E) : Gate D.lab E.lab :=
  ⟨f.toEquiv, True.intro⟩

@[simp]
lemma isoGate_apply {D E : ALab finiteKit} (f : D ≃+ E) (x : D) : isoGate f x = f x := rfl

structure PhysicalModel (p : Nat.Primes) (G : Geo finiteKit) where
  read (D : ALab finiteKit) : DShell p D → State G D.lab

/-- The physical model laws. -/
structure PhysicalModel.Valid {p G} (M : PhysicalModel p G) (w : ℝ) : Prop where
  pos : 0 < w
  hasRate : HasRate G w
  laws (D : ALab finiteKit) [PPower p D] : OnDigit w (physical p D) (M.read D)
  direct (D E : ALab finiteKit) [PPower p D] [PPower p E] {U V} :
    (physical p D).valid U → (physical p E).valid V →
      M.read (D.prod E) (Digit.direct U V) = M.read D U ⊗ₑ M.read E V
  project (D E : ALab finiteKit) [PPower p D] (f : D ≃+ E) {U} :
    (physical p D).valid U →
      M.read E (Digit.project f U) = push (isoGate f) (M.read D U)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
