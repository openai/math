module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Baton
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air.Album


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open MeasureTheory

lemma sectors_chebotarev (C : TimeCell) :
    Tendsto (fun n => ∑ s ∈ C.sectors n, s.σ) atTop (𝓝 C.mass) := by
  exact Air.sectors_chebotarev C

lemma exists_germ (θ : TimeAxis) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop) :
    ∃ G : Germ, G.θ = θ ∧ G.ω = ω := by
  exact Air.exists_germ θ ω hω

lemma mean_ge (C : TimeCell) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop)
    (f : ℝ × Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K)
    (z : TimeAxis → ℝ) (hz : IntegrableOn z C.set)
    (h : ∀ G : Germ, G.ω = ω → G.θ ∈ C.set →
      ∃ x, Tendsto f G.ultra.toFilter (𝓝 x) ∧ z G.θ ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ω.toFilter,
      (∫ x in C.set, z x) ≤ (∑ s ∈ C.sectors n, s.σ * f (n,s)) + ε := by
  exact Air.mean_ge C ω hω f hf z hz h hε

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
