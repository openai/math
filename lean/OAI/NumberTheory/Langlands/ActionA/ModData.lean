module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction

/-! Unbundled module functor. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ActionA

variable {A C D : Ac} [Tensor A]

/-- Action-preserving structure on a given additive functor. -/
structure ModData (S : ActionA C A) (T : ActionA D A) (F : AF C D) where
  move : ∀ X a, IsoA (T (F X) a) (F (S X a))
  natural : ∀ {X X' a a'} (f : Mor X X') (g : Mor a a'),
    T.map (F.map f) g ≫ₐ (move _ _).hom = (move _ _).hom ≫ₐ F.map (S.map f g)
  assoc : ∀ X a b,
    T.map (move X a).hom (aid b) ≫ₐ (move _ _).hom ≫ₐ F.map (S.assoc X a b).hom =
    (T.assoc _ _ _).hom ≫ₐ (move _ _).hom
  unit : ∀ X,
    (move X _).hom ≫ₐ F.map (S.unit X).hom = (T.unit _).hom

variable {S : ActionA C A} {T : ActionA D A}

@[instance_reducible] def ModData.promote {F : AF C D} (m : ModData S T F) : ModFun S T :=
  { F, m with }

@[instance_reducible] def ModFun.toModData (F : ModFun S T) : ModData S T F.toAF :=
  { F with }

end ActionA
end OAI.NumberTheory.Langlands
