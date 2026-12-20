module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile

/-!
# Phase separator property
-/

open Filter Set
open scoped Topology

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup}

def Separates (charge : Box → Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ B : Box, B.ell = ℓ →
        ∃ P : Profile G, P.Lsc ∧ B.sector F ≤ P ∧ P ≤ B.sector U ∧
          charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

end OAI.NumberTheory.BSD.RADCOM
