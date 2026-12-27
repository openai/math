module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry

/-!
# Cords on fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Mesh

variable {R S V : Type} [CommRing R] [CommRing S]

/-- The point for reading a fiber. -/
abbrev fiberArch (i : R →+* S) (r : S →+* Qbar) : R →+* ℂ := (arch r).comp i

namespace Dia

variable (D : Dia (QP R)) (i : R →+* S) (b : V → S →+* Qbar)

/-- Same as the cord kit of the base change, retyped on fiber spaces. -/
abbrev cordFiberKit :
    Cord.GKit (geo b) (fun v => (D.pt (fiberArch i (b v))).B ℚ) :=
  (D.bc i).cordKit b

abbrev cordFiber : Cord (geo b) := (D.cordFiberKit i b).all.cord

abbrev cordFiberN (n : ℤ) : Cord (geo b) := ((D.cordFiberKit i b).degree n).cord

end Dia

namespace QP

variable (X : QP R) (i : R →+* S) (b : V → S →+* Qbar)

abbrev cordFiberKit :
    Cord.GKit (geo b) (fun v => Sing.Betti (X.pt (fiberArch i (b v))) ℚ) :=
  (Dia.of X).cordFiberKit i b

abbrev cordFiber : Cord (geo b) := (X.cordFiberKit i b).all.cord

abbrev cordFiberN (n : ℤ) : Cord (geo b) := ((X.cordFiberKit i b).degree n).cord

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
