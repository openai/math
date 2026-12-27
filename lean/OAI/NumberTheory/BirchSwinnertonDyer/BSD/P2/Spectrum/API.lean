module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Impl.Impl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

universe u v

theorem extension {d : Type} [Fintype d] [Nonempty d] {P : Shifts d}
    (h : Realizes.{u,v} P id Set.univ) :
    ∃ Q : Probe.{0}, Q.Saturated ∧ Nonempty (ShapeOutput P Q) := by
  exact Impl.extension h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
