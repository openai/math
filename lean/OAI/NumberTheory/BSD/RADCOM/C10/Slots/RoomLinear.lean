module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Room
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear

/-! Scalar linearity instances for the Room limit kit. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet

variable [UPTheory] {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    (K : Type) [Field K] [W.N.Linear K]

instance : r.limit.N.Linear K :=
  inferInstanceAs ((UP NW.ul fun _ => W.N).Linear K)

instance [W.N.Compatible K] : r.limit.N.Compatible K :=
  inferInstanceAs ((UP NW.ul fun _ => W.N).Compatible K)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
