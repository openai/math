module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadPass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrTest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (B : Bead C) (P : Pool C) (V : Primary)

abbrev native (τ : ℕ := 1) :
    Pool.Native C V (B.S τ).rational (B.D V τ).rational :=
  fun p t => (B.jetD V p τ).row t

lemma hdrLaw (hd : Disjoint B.support P.supp) (τ : ℕ := 1) :
    P.HdrLaw (B.native V τ) B.support := by
  obtain ⟨_,h⟩ := B.pass P V hd τ; exact h.plot.law ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
