module
public import OAI.NumberTheory.BSD.C05.Var.Border.Profiles
public import OAI.NumberTheory.BSD.C05.Var.Border.Art
public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Env.Basic

/-!
# Border output

For any two-color system:
* masses at lots are stable; appending realizes the expected profiles;
* on any setting, variation data (Canvas with Drop and Tilt) exists.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

class BorderTheory : Prop where
  profiles {M : MarkAlg} {A : Env} (W : DSys M A.C A.scalars)
      {κ : Bool → Type} [∀ b, Fintype (κ b)] (P : Plot κ) :
    Plot.Profiles W.d P
  art {M : MarkAlg} {A : Env} (W : DSys M A.C A.scalars)
      {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W.d κ) :
    Nonempty S.Art

end OAI.NumberTheory.BSD.C05
