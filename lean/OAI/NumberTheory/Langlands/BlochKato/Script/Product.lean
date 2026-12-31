module

public import OAI.NumberTheory.Langlands.BlochKato.Script

/-!
# Products of scripts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab
open scoped Classical

namespace Script

variable {A B : Lab finiteKit} {D : Section.DivSys}

/-- For equivs, or nonnegative scripts. -/
def pull (f : A → B) (s : Script D B) : Script D A :=
  fun a b => s (f a) (f b)

/-- External product of signed-temperature scripts. -/
def product (s : Script D A) (t : Script D B) : Script D (A.prod B) :=
  fun a b =>
    if a.1 = b.1 then t a.2 b.2 else
    if a.2 = b.2 then s a.1 b.1 else s a.1 b.1 ⊔ t a.2 b.2

end Script
end OAI.NumberTheory.Langlands.BlochKato
