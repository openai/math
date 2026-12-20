module

public import OAI.NumberTheory.BSD.C11.E.Grid.PowGrid
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# A spectator carrying torsion grids

Existence in a rank-ultraproduct. We can construct the ring actions on
all words simultaneously: copies of a tiny object on finite torsion grids,
then take limit. No choice of ultrafilter depending on number of axes.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C11.PowGrid
open ShaFiniteness ShaFiniteness.Stage Filter

/-- Rank-one spectators carrying a coherent system of displays compatible
with specified scalars. -/
def HasSpectators {N : Stage} [N.Tensor] (k : N.Scalars Kalg) : Prop :=
  ∀ (α P : Type) [Finite P], ∃ X : N.Obj, ∃ g : PowGrid X α P Unit,
    X.vol = 1 ∧ g.Coherent ∧ g.one.scal = k

class SpectatorAPI : Prop where
  has {I : Type} {C N : Stage}
      [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Strict]
      [N.Tensor] [N.TensorFlat] [N.TensorVol]
      (P : Transport (fun _ : I => C) N) [P.Exact] [P.Monoidal]
      {u : Ultrafilter I}
      (hu : P.Ultra u)
      (hfree : ∃ f : I → ℕ, Tendsto f u atTop)
      (k : C.KLin Kalg) (k' : N.Scalars Kalg)
      (hlin : ∀ {X x} (l : P.Link X x) c, l.relHom l (fun i => k.map (X i) c) (k'.map x c))
      (hv : ∀ r : ℝ, 0 < r → ∃ B : C.Obj, B.vol = r) :
      HasSpectators k'

end OAI.NumberTheory.BSD.C11.PowGrid
