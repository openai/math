module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.StarsBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.CompareProof


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory Limits BSD.Depth BSD.P3.Vol BSD.P3.Paired
open BSD.P3.Stars BSD.SharedCat

/-- Restricting along the chosen ℕ axes. -/
abbrev starsRoute (B : Basin) :
    Renaming (Rope.base.Short (1/2)) (B.stars.Short (1/2)) :=
  B.route le_rfl

/-- Compute analytic paired cohomology as the cubical cohomology
of the formal faces on the chosen ℕ axes. -/
theorem stars_compare (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ C) [H.Additive]
    (F : FaceLimit ((starsRoute B).stars ⋙ stars B S hs Y ⋙ EntCat.complexify _ ⋙ H))
    (n : ℤ) :
    Nonempty (((cube ℕ).cochain F.diagram).homology n ≅
      (coho H n).obj ((analytic B S hs).obj Y)) := by
  exact compare_stars H S hs Y n F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
