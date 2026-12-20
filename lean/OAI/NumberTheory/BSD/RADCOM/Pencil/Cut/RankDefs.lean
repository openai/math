module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs

/-!
# Ranks in pencil modules (definitions)

We work with an explicit local length `ℓ`, assuming module values
in its domain. Use `Length.loc C` to recover ordinary ranks.
No wrapper on `ℓ.obj (F.obj u)`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet}

/-- Module values in the domain of the local length. -/
def IsLocal (F : Pen T C) (ℓ : C.LocLen) : Prop :=
  ∀ ⦃u⦄, u ∈ F.dom → ℓ.Local (F.obj u).full

lemma isLocal_loc [C.Length] (F : Pen T C) :
    F.IsLocal (Length.loc C) := fun _ _ => trivial

/-- Ray with rank through the origin, for the doubling lemma. -/
structure ZeroRay (F : Pen T C) (ℓ : C.LocLen) (u d : HMat ℕ) : Prop where
  step : d.Step
  mem {q : ℚ} : 0 < q → u + q • d ∈ F.dom
  rank {q : ℚ} : 0 < q → ℓ.obj (F.obj (u + q • d)) = q * ℓ.obj (F.obj (u+d))

end OAI.NumberTheory.BSD.RADCOM.Pen
