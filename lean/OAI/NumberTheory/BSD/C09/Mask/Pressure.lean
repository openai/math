module

public import OAI.NumberTheory.BSD.C09.Mask.Basic
public import OAI.NumberTheory.BSD.C09.Mask.Tags
public import OAI.NumberTheory.BSD.C09.Vol.Section
public import OAI.NumberTheory.BSD.C08.Diag.Def
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

@[expose] public section

namespace OAI.NumberTheory.BSD.C09

open HeckeWeil.AR

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}

def Tickets.Pressure (m : Tickets T) : Prop :=
  ∀ {ι : Type} [Finite ι] (a : Arena T ι) (Q : A.Bundle) (w : ℝ)
    (p : ι → Profile G) (M : (a.X ⊗ᵦ Q).Cut) (P : Tags (a.X ⊗ᵦ Q).Cut),
    Q.Neutral →
    (∀ i, T.cost.Regular (p i)) →
    (a.X ⊗ᵦ Q).Clear M → (∀ x ∈ P, (a.X ⊗ᵦ Q).Clear x.2) → P.Apart →
      len (a.web Q w p M ⊓ P.inf (fun q C => C.cross (m.mask w q))) =
        (a.X ⊗ᵦ Q).D.pressureBetween ⊥ (a.target Q p M) w P.penalty

end OAI.NumberTheory.BSD.C09
