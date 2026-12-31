module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Studio
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.ShelfExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.RRProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Route.Comparison
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.StillCut

/-!
# Cohomology compiler: assemble
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor}

variable [HasDenseExtensions.{0}]

private def pivot : Anchor :=
  ⟨⟨2,by decide⟩,⟨3,by decide⟩,fun h => (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val h)⟩

private def shelf (k : Film i t) [R.Coherent] [k.Ready] : k.Shelf pivot :=
  (k.shelf_exists pivot).some

private def make (k : Film i t) [R.Coherent] [k.Ready] : k.Edition :=
  { c := (shelf k).cohom
    good := (shelf k).good
    rr := (shelf k).rr
    koszul := (shelf k).koszul
    still hw := (shelf k).still_cut hw }

theorem studio : Nonempty Studio :=
  ⟨{ edit := make
     compare := fun a h =>
       ⟨((a.route_exists (shelf _) (shelf _) h).some).comparison⟩ }⟩


end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
