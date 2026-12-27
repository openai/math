module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory

namespace Biext

variable {R : Type} [CommRing R] {G H : GS R} (P : Biext G H)

private theorem prop_proj (M : MorphismProperty Scheme.{0}) [M.RespectsIso]
    (h : M P.line.framesProj.scheme.left) : M P.proj.scheme.left := by
  have : IsIso P.framesIso.hom.scheme.left := inferInstanceAs
    (IsIso (((Sch.toOver R) ⋙ Over.forget _).map P.framesIso.hom))
  rw [← P.framesIso_proj, Sch.scheme_comp, Over.comp_left, M.cancel_left_of_respectsIso]
  exact h

instance : Smooth P.proj.scheme.left := P.prop_proj (@Smooth) inferInstance
instance : IsAffineHom P.proj.scheme.left := P.prop_proj (@IsAffineHom) inferInstance
instance : Surjective P.proj.scheme.left := P.prop_proj (@Surjective) inferInstance

private theorem prop_space (M : MorphismProperty Scheme.{0}) [M.IsStableUnderComposition]
    (hp : M P.proj.scheme.left) (h : M (G.prod H).scheme.hom) : M P.space.scheme.hom := by
  rw [← Over.w P.proj.scheme]
  exact M.comp_mem _ _ hp h

instance [G.IsSmooth] [H.IsSmooth] : Smooth P.space.scheme.hom :=
  P.prop_space (@Smooth) inferInstance inferInstance

instance [G.LocallyFiniteType] [H.LocallyFiniteType] : LocallyOfFiniteType P.space.scheme.hom :=
  P.prop_space (@LocallyOfFiniteType) inferInstance inferInstance

instance [G.FiniteType] [H.FiniteType] : QuasiCompact P.space.scheme.hom :=
  P.prop_space (@QuasiCompact) inferInstance inferInstance

instance [G.Separated] [H.Separated] : IsSeparated P.space.scheme.hom :=
  P.prop_space (@IsSeparated) inferInstance inferInstance

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
