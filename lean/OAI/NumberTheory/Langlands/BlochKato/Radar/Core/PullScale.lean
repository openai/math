module

public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

/-!
# Pull and footprint when gauge response is homogeneous
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Radar

open Section _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
    [SecondCountableTopology G]

theorem Core.pull_scale {R : Radar F} (h : R.Core)
    {x : F.Generic} {M : F.Model} {d : B.D} {u : ℝ}
    (hu : ∀ g : Gauge F, g.Reads → g.J x M = u * g.val d)
    {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂legMeasure G p, ∀ s, R.pull p s z x M = u * B.foot z s d := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.axis_val false hp d),
    Measure.quasiMeasurePreserving_snd.ae (h.axis_val true hp d),
    ae_all_iff.mpr (fun n => (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae (h.rel_val d))]
    with z hh hv hr s
  rw [pull, Surface.foot, ← B.rayPull_smul]
  refine B.rayPull_congr _ _ ?_ ?_ (fun n => ?_)
  · simpa only [hh, Pi.smul_apply, smul_eq_mul] using hu _ ((h.axis_laws false hp).reads z.1)
  · simpa only [hv, Pi.smul_apply, smul_eq_mul] using hu _ ((h.axis_laws true hp).reads z.2)
  · simpa only [hr, Pi.smul_apply, smul_eq_mul] using hu _ (h.rel_laws.reads (phaseLeg (B.phi p) n z))

end OAI.NumberTheory.Langlands.BlochKato.Radar
