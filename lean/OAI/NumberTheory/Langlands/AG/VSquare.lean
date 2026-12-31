module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Intersection sites -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [ChowModelAPI k]

lemma perfectQP_via_model (X : Space k) [PerfectLocal p X] [Good X] :
    PerfectQP X := by
  obtain ⟨Y, _, m, h⟩ := good_model p X
  have : CharP k p := ZeroCast.charP k p
  have := ChowModelAPI.zariski (perfection p Y)
  have := ChowModelAPI.zariski X
  have := h.isIso
  exact ⟨p, inferInstance, inferInstance, inferInstance, Y, inferInstance, ⟨(asIso m).symm⟩⟩

end OAI.NumberTheory.Langlands.AG
