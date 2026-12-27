module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.SheetSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.FiniteSheets

/-!
# Finite flat K transfer
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter _root_.Topology Topology

namespace BSD.P6.PathMark.VB.K

open AlgebraicGeometry

variable {X Y W : QP ℚ} (p : X ⟶ Y) [IsFinite p.hom.scheme.left] [Flat p.hom.scheme.left]
variable {ι : Type} [Fintype ι] {u : ℚ →+* ℂ} {o : W ⟶ Y} {e : ι → (W ⟶ X)} {n : ℤ}

private theorem pushOK : (aces X).OK (aces Y) (finitePush p) :=
  fun _ _ _ _ _ h => finite_short p h

noncomputable def transfer : K X n →ₗ[ℚ] K Y n :=
  (pushOK p).map

theorem pull_transfer (h : QP.TestSheets u p o e) (x : K X n) :
    pull o (transfer p x) = ∑ i, pull (e i) x :=
  (Aces.OK.map_map (pushOK p) (pullOK o) x).trans
    (sum_maps _ (fun i => pullOK (e i)) (fun i => finiteEval p (h.comm i))
      (finite_sheets p h) x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.K
