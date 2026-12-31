module

public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-!
# Positivity on a discrete perfect projective

API; the statement uses universal closedness of the structure morphism,
rather than ordinary properness (perfections need not be finite type).
-/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

open Space

class PositiveAmpleAPI : Prop where
  ample {k : Type} [Field k] {X : Space k}
    (hq : PerfectQP X) (hc : UniversallyClosed (toPt X))
    (L : ELine (discrete X)) (hL : EPicR.cls L ∈ (discrete X).positive) :
    Ample L.val

end OAI.NumberTheory.Langlands.AG.GD
