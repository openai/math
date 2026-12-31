module

public import OAI.NumberTheory.Langlands.GlobalLocalization
public import OAI.NumberTheory.Langlands.ParamFamily.Basic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase

/-!
# Reciprocity for Weil representations (P6 revision, fun:weil)

For all unitary representations of the global Weil group, thus
including those given through any relative Weil quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace Param

def weilAt (U : Param (GW ι)) (v : Place F) : Param (LocalWeil v.Comp) :=
  U.comp (GW.placeLoc ι v)

theorem weilAt_eq [WeilLocalization] (U : Param (GW ι)) {v b l}
    (h : IsWeilLocalization ι v b l) :
    U.weilAt v = U.comp l := by
  obtain ⟨z, e⟩ := (GW.isWeilLocalization_placeLoc ι v).conjugate_any h
  unfold weilAt
  ext x
  rw [char_comp, char_comp, e, char_conj]

/-- Local Weil restriction (independent by `weilAt_eq`); trivial on Deligne. -/
def weilFamily (U : Param (GW ι)) : ParamFamily.Actual F where
  dim := U.dim
  finite v := (U.weilAt v).comp (.fst _ _)
  infinite v := U.weilAt v

end Param

namespace GlobalLanglandsGroup

def weilLift (U : Param (GW ι)) : Isobar F :=
  Isobar.ofParams U.weilFamily

variable (ι)

/-- Existence and uniqueness with prescribed local parameters;
injectivity and cuspidality; tensor-product lift. -/
structure Fun.WeilReciprocity : Prop where
  reciprocity (U : Param (GW ι)) : U.Unitary → (weilLift U).Solves U.weilFamily
  cuspidal (U : Param (GW ι)) : U.Unitary → ((weilLift U).Cuspidal ↔ U.Simple)
  injective (U U' : Param (GW ι)) :
    U.Unitary → U'.Unitary → weilLift U = weilLift U' → U = U'
  tensor (U : Param (GW ι)) (A : Isobar F) :
    U.Unitary → (A.box (weilLift U)).Solves (A.params * U.weilFamily)

end GlobalLanglandsGroup

end OAI.NumberTheory.Langlands
