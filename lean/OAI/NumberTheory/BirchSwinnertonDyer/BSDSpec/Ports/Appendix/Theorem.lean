module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Occupancy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Sector


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open BSDSpec Laurent Volumes Disk

variable {P : Plaza} {L : Alphabet P}

/-- Results on the real and complex boards with analytic germ realizations.
K fixes the sector constants. -/
structure Toolkit (K : SectorConstants) (C : Chamber L) (S : Spray C.Z) : Prop where
  -- Determinant theory
  real : DetRules C.R
  complex : DetRules C.Z
  disk : DiskRules C.Z
  sector : SectorRules S K
  occupancy : Occupancy S
  drift : Drift C.Z
  -- PV
  pv : Disk.Exact.Result S
  evaluates : Evaluates S
  -- Torsion
  volume :
    ∃ (H : Haar (page L))
      (R : Layout C.R) (T : Torsion C.R)
      (Z : Layout C.Z) (T' : Torsion C.Z),
      Dyadic R H T ∧ Dyadic Z H T' ∧
      RealCompatible C T' T ∧ Center S T'

def Academy (C : Chamber L) (S : Spray C.Z) : Prop :=
  ∃ K, Toolkit K C S

def Analytic : Prop :=
  Restore ∧
  ∃ K, ∀ T : TestSite,
    ∃ (P : Plaza) (L : Alphabet P) (C : Chamber L) (S : Spray C.Z),
      L.S = T ∧ Toolkit K C S

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
