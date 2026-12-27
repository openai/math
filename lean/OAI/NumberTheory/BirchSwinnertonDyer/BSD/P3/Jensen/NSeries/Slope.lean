module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean

/-!
# Jensen formula by normalized jet costs

The form used here takes log-lift radius `3 log n`. Allows
smaller ball on the source. See also `NSeries.subharmonic`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol Det

open Potential Filter
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated]
variable {X : Entire (Ban ℂ P)} {f : X ⟶ X}

theorem NSeries.jensen_small (h : NSeries (f - 𝟙 _))
    {c : ℂ} (hc : ld f c ≠ ⊥) {r : ℝ} (hr : 0 < r)
    {W : Ban ℂ P} (g : W ⟶ X.base) [IsIso g] (hg : ocost g 0 = 0) :
    Tendsto (fun n ↦ liftCost (Ban.mapPi (fun _ ↦ g) ≫
        (jet n).map (((Entire.center c r).map f).series)) (3 * Real.log n) / n)
      atTop (𝓝 (ENNReal.ofReal (increment (ld f) c r))) := by
  exact JImpl.jensen_small h hc hr g hg

theorem NSeries.jensen (h : NSeries (f - 𝟙 _))
    {c : ℂ} (hc : ld f c ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ liftCost
        ((jet n).map (((Entire.center c r).map f).series)) (3 * Real.log n) / n)
      atTop (𝓝 (ENNReal.ofReal (increment (ld f) c r))) := by
  simpa using h.jensen_small hc hr (𝟙 _) (ocost_id _ le_rfl)

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
