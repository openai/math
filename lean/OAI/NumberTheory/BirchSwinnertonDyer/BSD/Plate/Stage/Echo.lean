module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pitch

/-!
# Local log basis

Proof assembles [Pitch](../Pitch.lean) with Betti theory on punctured discs
and smooth comparison at singleton diagrams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open Filter Set Topology TopologicalSpace MHS

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CMap Y X} {M : Stage Y} {x : X} {y : Y} {a : M.Form}
  {I : Type} [LinearOrder I] {T : Finset I} {z : I → Y → ℂ}

/-- Around a point with smooth units exhibiting punctured-disc neighborhoods,
log wedges give a basis of smooth stalk cohomology with conjugation sign.
See `Echo.cl`, `Echo.frames`, `Echo.bar_cl`. -/
theorem echo [Fintype I] {z : I → X → ℂ}
    (hc : ∀ᶠ y in j.up x, M.Climb T (fun i y => z i (j y)) y)
    (hr : Replete j x T z) :
    M.Echo j x T (fun i y => z i (j y)) := by
  exact Octave.echo hc hr

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
