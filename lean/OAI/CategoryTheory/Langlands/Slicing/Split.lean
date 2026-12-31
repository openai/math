module

public import OAI.CategoryTheory.Langlands.Slicing.Choose
import OAI.CategoryTheory.Langlands.Slicing.Station

/-!
# Splitting in a replicated model (formal-window case)
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : Model} {U : UFrame I}

variable [Serre.Available.{0}]

/-- In the varying-model case with a given fixed positive constant rank. -/
theorem varying {N : ∀ i, J i → Model} {b : Batch N}
    [∀ i j, QLinear (N i j).C] [U.CI]
    (X : Tube N) (L : b.Limit U) (sizes : ∀ i j, Sizes (N i j)) (pos : 0 < X.rank) :
    ∃ l : Light (X.limit L) X.rank, Points b → Nonempty (Tracks l) :=
  X.play L pos (fun i j => station (sizes i j) pos (X.size_eq i j))

/-- In a limit by replication, preserving lengths (e.g.
`pureBatch`, or use `exists_reflects_points` for tracks).
The amplification, projections, etc., serve the literal diagonal
of the original bundle. -/
theorem splitting [U.CI] {B : EchoBatch M J} (L : B.Limit U)
    (h : Reflects U B) [QLinear M.C] (sizes : Sizes M)
    (X : Bundle M) (r : ℝ) (hr : 0 < r) (hx : ∀ e, size e X = r) :
    ∃ l : Light ((diagonal L h).B X) r, Points B → Nonempty (Tracks l) := by
  let x : Tube (replicate M J) := ⟨fun _ _ => X,r,fun _ _ => hx⟩
  exact x.play L hr (fun _ _ => station sizes hr hx)

end OAI.CategoryTheory.Langlands.Slicing
