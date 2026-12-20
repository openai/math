module
public import OAI.NumberTheory.BSD.C02.Model.Tower

/-!
# Existence interface for the local prisms
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

class TowerExists : Prop where
  tower {K : NF} (v : K.Pl) : Nonempty (Tower v)
  prism {K : NF} (v : K.Pl) (J : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : SimPrism v, J ≤ P.J ∧ P.μ < ε

end OAI.NumberTheory.BSD.C02
