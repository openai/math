module

public import OAI.NumberTheory.BSD.C09.Vol.Edges
public import OAI.NumberTheory.BSD.C09.Wave.Profile

/-! # Edge arrays of profiles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

abbrev PGraph (G : PhaseGroup) (ι : Type) := Edges ι (Profile G)

variable {G : PhaseGroup}

instance : EdgeMass (Profile G) where
  val := Profile.mass
  nonneg := Profile.mass_nonneg
  zero := Profile.mass_zero
  add := Profile.mass_add

@[simp] theorem EdgeMass.val_profile (p : Profile G) : EdgeMass.val p = p.mass := rfl

end OAI.NumberTheory.BSD.C09
