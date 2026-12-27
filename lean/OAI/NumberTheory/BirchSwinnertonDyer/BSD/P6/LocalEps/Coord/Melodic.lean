module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Melodic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.SeedProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Play

/-!
# Finite-free model input for CP
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

theorem Coord.et_melodic [NormOneClass R] (c : Coord V) (hc : c.Integral) {w : R} (hw : ‖w‖ < 1) :
    (c.et w hw).liveTrio.Melodic (Fintype.card c.ι) := by
    obtain ⟨s⟩ := EB.seed_exists hc
    obtain ⟨b⟩ := EB.model_exists s hw
    exact ⟨_, b.music, b.play, s.tracks_charge, b.quasi⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
