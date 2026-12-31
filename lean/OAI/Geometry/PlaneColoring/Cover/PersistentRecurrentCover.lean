module

public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
public import OAI.Geometry.PlaneColoring.StationaryLaw
import OAI.Geometry.PlaneColoring.Cover.DirectionalRecurrence

/-! # A persistent recurrent cover -/

public section

open Set Filter _root_.MeasureTheory

namespace OAI.Geometry.PlaneColoring.Cover

theorem exists_good (law : Cover.HasLaw) {ι : Type*} [Countable ι] (A : ι → Set Cover)
    (hA : ∀ i, AnalyticSet (A i)) :
    ∃ H : Cover, H.Good ∧ (∀ i, H ∈ A i → ∃ᶠ n : ℕ in atTop, H.shift n ∈ A i) := by
  obtain ⟨μ,hμ,ht⟩ := tests_law law
  have hr := ae_all_iff.mpr (fun i => returns_ae hμ (hA i))
  obtain ⟨H,hH,hd,he⟩ := (ht.and ((directionalReturns_ae hμ).and hr)).exists
  exact ⟨H,hH hd,he⟩

end OAI.Geometry.PlaneColoring.Cover
