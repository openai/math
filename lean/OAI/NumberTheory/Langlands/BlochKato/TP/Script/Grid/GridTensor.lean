module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import OAI.NumberTheory.Langlands.Shape.ShapeBoxBasic

/-!
# Tensor grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac


namespace Grid

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C]
  {α P : Type} [SemilatticeSup P] [Nonempty P]

def tensor (s : Shape) (e : s.pos ≃ α) (g : α → Grid C P) : Grid C (α → P) where
  obj p := s.eval (fun i => (g (e i)).obj (p (e i)))
  inc h := s.map (fun i => (g (e i)).inc (h (e i)))
  monic _ := Shape.monic_map (fun i => (g (e i)).monic _)
  trans _ _ := by
    rw [← Shape.map_seq]
    simp only [Grid.trans]

end Grid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
