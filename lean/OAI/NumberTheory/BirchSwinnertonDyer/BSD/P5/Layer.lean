module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tagged
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.LayerImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P5

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Fintype (card)

variable {R : Realization} [R.World]
variable {I : Type*} {t : I → ℝ}
variable {J : I → Type} [∀ i, Fintype (J i)] {D : I → R.Rect}

/-- A layer of independent axis projections has subquadratic
price, uniformly in the rectangle and relative to its volume. -/
theorem subQ_layer
    (sz : Lin t (fun i => card (J i)))
    (l : ∀ i, J i ↪ ℝ) {f : ∀ i, J i → End (R.V (D i))}
    (h : ∀ i j, Box.Fired R.VDiagram (l i j) (f i j)) :
    SubQ t (fun i => tag (D i).volume (nprod Finset.univ (f i))) := by
  exact Cube.subQ_layerImpl sz l h

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
