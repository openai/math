module

public import OAI.NumberTheory.BSD.C11.D.Grid.Defs
public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.C11.Tors
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage Obj

/-- Site-evaluation data. `I` indexes the sites, `ι` the axes of the auxiliary power. -/
structure SiteEval {C : Stage} (W : C.Obj) (ι I : Type) where
  /-- Ring of functions on the sites acting on the letter. -/
  g : Grid Kalg I W
  /-- Assignment of evaluation points. -/
  y : I → ι → Tors
  /-- Gauge-adjustments, not necessarily commuting with the grid action. -/
  u : (ι → Tors) → (W ≅ₒ W)

namespace SiteEval

variable {C : Stage} {W : C.Obj} {ι I : Type} (S : SiteEval W ι I)

/-- The grid action extends the scalars. -/
def Good (k : C.Scalars Kalg) : Prop :=
  ∀ a, S.g.act (fun _ => a) = k.map W a

/-- An integrality predicate on grid and gauges. -/
structure Badged (p : W.End → Prop) : Prop where
  act (a : I → Kalg) : p (S.g.act a)
  hom (t) : p (S.u t).hom
  inv (t) : p (S.u t).symm.hom

/-- Site-evaluation data on a word respect the letter data via a given projection
of sites. -/
structure Power [C.Tensor] {J I' : Type} [Fintype J]
    (T : SiteEval (tensor (fun _ : J => W)) (J × ι) I')
    (proj : J → I' → I) : Prop where
  act (a : J → I → Kalg) :
    T.g.act (fun i => ∏ j, a j (proj j i)) = Hom.tensor (fun j => S.g.act (a j))
  y (i j k) : T.y i (j,k) = S.y (proj j i) k
  u (t) : (T.u t).hom = Hom.tensor (fun j => (S.u (fun k => t (j,k))).hom)

end SiteEval
end OAI.NumberTheory.BSD.C11
