module

public import OAI.CategoryTheory.Langlands.Slicing.Score
public import OAI.CategoryTheory.Langlands.Skew.Action

/-!
# Finite-stage interface for slicing
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model}

structure Tape (X : Bundle M) (r : ℝ) (g : Grid) where
  aux : Bundle M
  size_aux (e : M.w.Ω) : size e aux = 1
  map : Set g.Cell → Mor (X ⊗ₒ aux) (X ⊗ₒ aux)
  top : map ⊤ = aid _
  compl : ∀ s, map sᶜ = aid _ - map s
  inf : ∀ s t, map (s ⊓ t) = map s ≫ₐ map t
  test (e : M.w.Ω) (s) (d : ℝ≥0) (U : Sb (win d X)) (t : ℝ) :
    OnTape r g s (see e U t) (see e (screen (map s) U) t)

/-- The finite-stage input to splitting. -/
structure Station (X : Bundle M) (r : ℝ) : Prop where
  pos : 0 < r
  size_X (e : M.w.Ω) : size e X = r
  tapes (g : Grid) : Nonempty (Tape X r g)

end OAI.CategoryTheory.Langlands.Slicing
