module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public import OAI.NumberTheory.Langlands.AcToCategory
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.Db.Total
import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Bounded derived category

Enhanced quotient of bounded complexes, killing totals of short exact
sequences. For abelian categories the intended localization is by acyclic
complexes (we plan the equivalence).

Body hidden for a smaller public ABI. See `DG.Db.Quotient` for the map.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory

attribute [local instance] Db.linearA

variable (A : Ac.{0}) [QLinear A]

def Db : DGCat.{0} := (cpx A).quot (Db.Total A)

namespace Db

instance : Stable (Db A) := inferInstanceAs (Stable ((cpx A).quot _))

/-- Inclusion, in degree zero. -/
def up : A ⥤ (Db A).Obj :=
  cpx.ι A ⋙ ((cpx A).quotient (Total A)).h

instance : (up A).Additive := inferInstanceAs
    ((cpx.ι A ⋙ ((cpx A).quotient (Total A)).h).Additive)

end Db
end OAI.NumberTheory.Langlands.DG
