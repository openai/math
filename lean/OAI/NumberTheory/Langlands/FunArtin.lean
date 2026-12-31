module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase
public import OAI.NumberTheory.Langlands.PlacesGalois

/-! # Strong Artin: transfer and functoriality statements -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Param

variable {F : Type} [Field F] [NumberField F] (P : Param (AbsGal F))

def galoisLocal (v : Place F) : Param (LocalWeil v.Comp) :=
  P.comp (v.loc.galMap.comp (LocalWeil.toGalois _))

theorem galoisLocal_eq (v : Place F) (l : ClosureHom F v.Comp)
    (h : l.base = algebraMap F v.Comp) :
    P.galoisLocal v = P.comp (l.galMap.comp (LocalWeil.toGalois _)) := by
  obtain ⟨σ, e⟩ := l.exists_auto v.loc h
  unfold galoisLocal
  ext x
  rw [char_comp, char_comp, ← e, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  nth_rw 2 [← inv_inv σ]
  exact char_conj ..

/-- Local Weil restriction with trivial Deligne factor. -/
def galoisFamily : ParamFamily.Actual F where
  dim := P.dim
  finite v := (P.galoisLocal v).comp (.fst _ _)
  infinite v := P.galoisLocal v

end Param

namespace GlobalLanglandsGroup

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]

/-- The isobar attached to an Artin parameter. -/
def artinLift {F : Type} [Field F] [NumberField F] (P : Param (AbsGal F)) : Isobar F :=
  Isobar.ofParams P.galoisFamily

namespace Fun

/-- Transfer of all Artin parameters, simple giving cuspidal as in fun:artin. -/
structure ArtinTransfer : Prop where
  solves (P : Param (AbsGal F)) : (artinLift P).Solves P.galoisFamily
  cuspidal (P : Param (AbsGal F)) : (artinLift P).Cuspidal ↔ P.Simple
  injective : Function.Injective (artinLift (F := F))
  zero : artinLift 0 = (0 : Isobar F)
  add (P Q : Param (AbsGal F)) : artinLift (P + Q) = artinLift P + artinLift Q
  dual (P : Param (AbsGal F)) : artinLift P.dual = (artinLift P).dual
  mul (P Q : Param (AbsGal F)) : artinLift (P * Q) = (artinLift P).box (artinLift Q)
  unit (A : Isobar F) : A.box (artinLift 1) = A

variable {F E}

/-- Field compatibilities, including tensor induction. -/
structure ArtinField (f : ClosureHom F E) : Prop where
  good : Param.GoodInd f.galMap
  bc (P : Param (AbsGal F)) : artinLift (P.comp f.galMap) = (artinLift P).bc f.base
  ai (P : Param (AbsGal E)) : artinLift (P.ind f.galMap) = (artinLift P).ai f.base
  ti (P : Param (AbsGal E)) : artinLift (P.tind f.galMap) = (artinLift P).ti f.base

end Fun

end GlobalLanglandsGroup

end OAI.NumberTheory.Langlands
