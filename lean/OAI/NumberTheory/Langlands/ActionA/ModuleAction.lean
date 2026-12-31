module

public import OAI.CategoryTheory.Langlands.TensorBifunctor

/-!
# Module-category actions on additive categories

`ActionA C A`: data of a right action, over a tensor category.

For law-compatible diagrams (Paper 4) and related mathematics,
we get by without pentagon or triangle coherence: the proof only requests
the associativity and unit isomorphisms, applied one step at a time.
Thus in the law results we allow general action data. Full module categories
are recovered by asking for `ActionA.Coherent`. Action-preserving functors
`ActionA.ModFun` do ask that the specified isomorphisms be preserved.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Action data `X, a ↦ S X a`. -/
structure ActionA (C A : Ac) [Tensor A] extends BiAF C A C where
  assoc : ∀ X a b, IsoA (obj (obj X a) b) (obj X (a ⊗ₒ b))
  assoc_nat : ∀ {X X' a a' b b'}
    (f : Mor X X') (g : Mor a a') (h : Mor b b'),
    map (map f g) h ≫ₐ (assoc _ _ _).hom =
    (assoc _ _ _).hom ≫ₐ map f (g ⊗ₐ h)
  unit : ∀ X, IsoA (obj X (tUnit A)) X
  unit_nat : ∀ {X X'} (f : Mor X X'),
    map f (aid _) ≫ₐ (unit _).hom = (unit _).hom ≫ₐ f

namespace ActionA

open CategoryTheory.Langlands

variable {A C D E : Ac} [Tensor A]

instance : Coe (ActionA C A) (BiAF C A C) := ⟨toBiAF⟩
instance : CoeFun (ActionA C A) (fun _ => C → A → C) := ⟨fun S => S.obj⟩

/-- Coherence, if desired. -/
structure Coherent (S : ActionA C A) : Prop where
  pentagon : ∀ X a b c,
    S.map (S.assoc X a b).hom (aid c) ≫ₐ (S.assoc _ _ _).hom ≫ₐ
      S.map (aid _) (tAssoc a b c).hom =
    (S.assoc (S X a) b c).hom ≫ₐ (S.assoc _ _ _).hom
  triangle : ∀ X b,
    (S.assoc X (tUnit A) b).hom ≫ₐ S.map (aid _) (tLUnit b).hom =
    S.map (S.unit X).hom (aid b)

/-- The regular action. -/
@[instance_reducible] def regular (A : Ac) [Tensor A] : ActionA A A where
  toBiAF := tensorBi A
  assoc := tAssoc
  assoc_nat := tAssoc_nat
  unit := tRUnit
  unit_nat := tRUnit_nat

theorem regular_coherent (A : Ac) [Tensor A] : (regular A).Coherent :=
  ⟨tPentagon, tTriangle⟩

/-- A functor respecting specified action data. -/
structure ModFun (S : ActionA C A) (T : ActionA D A) extends AF C D where
  move : ∀ X a, IsoA (T (obj X) a) (obj (S X a))
  natural : ∀ {X X' a a'} (f : Mor X X') (g : Mor a a'),
    T.map (map f) g ≫ₐ (move _ _).hom = (move _ _).hom ≫ₐ map (S.map f g)
  assoc : ∀ X a b,
    T.map (move X a).hom (aid b) ≫ₐ (move _ _).hom ≫ₐ map (S.assoc X a b).hom =
    (T.assoc _ _ _).hom ≫ₐ (move _ _).hom
  unit : ∀ X,
    (move X _).hom ≫ₐ map (S.unit X).hom = (T.unit _).hom

variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

instance : CoeOut (ModFun S T) (AF C D) := ⟨ModFun.toAF⟩
instance : CoeFun (ModFun S T) (fun _ => C → D) := ⟨fun F => F.obj⟩

def ModFun.id (S : ActionA C A) : ModFun S S where
  toAF := AF.id C
  move X a := IsoA.refl (S X a)
  natural := by simp [AF.id, IsoA.refl]
  assoc := by simp [AF.id, IsoA.refl]
  unit := by simp [AF.id, IsoA.refl]

end ActionA
end OAI.NumberTheory.Langlands
