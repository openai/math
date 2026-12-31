module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Coefficients contract for low prescriptions

Interface split to use e.g. in Beam cells without the dependencies
of the proof (`Fifth.PDEKit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open Fifth ER

public class PDEKit [Epoch] : Prop where
  wp : (workV 55).Band 0 z 0 (fun x => wp (g0 x))
  nominal : (workV 55).Band 0 z (4*z) (frozenStar.eWave g0)
  actual {l : ℋ LF} (hl : (workV 55).Band 0 z (-1.008) l) :
    (workV 55).Band 0 z (4*z) ((frozen l).eWave (metric l)) ∧
    ∀ x : ℋ (X 4), (workV 55).has x → Ev (Temporal (tensor (metric l) x))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
