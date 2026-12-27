module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tunnel

public import Mathlib.Algebra.Homology.Additive

/-!
# Unitors and constant comparison for tunnels

Units are not definitionally strict for composition of comparison
squares; these structure morphisms let one instead transport between
tunnels using identity natural transformations on their functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat

set_option backward.isDefEq.respectTransparency false

namespace SqIso

variable {A B A' B' : Type*} [Category* A] [Category* B]
    [Category* A'] [Category* B']
    {i : A ⥤ B} {j : A' ⥤ B'} {F : A ⥤ A'} {G : B ⥤ B'}
    (α : SqIso i j F G)

lemma compatible_leftUnitor : ((id i).v α).Compatible α
    F.leftUnitor.hom G.leftUnitor.hom where
  w x := by
    rw [v_app, id_app]
    change 𝟙 _ ≫ (α.app x).hom = (G.map (𝟙 _) ≫ (α.app x).hom) ≫ j.map (𝟙 _)
    simp

lemma compatible_rightUnitor : (α.v (id j)).Compatible α
    F.rightUnitor.hom G.rightUnitor.hom where
  w x := by
    rw [v_app, id_app]
    change 𝟙 _ ≫ (α.app x).hom = ((α.app x).hom ≫ 𝟙 _) ≫ j.map (𝟙 _)
    simp

end SqIso

namespace Tunnel
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] (t : Tunnel C D)

def leftUnitorHom : (id C).comp t ⟶ t where
  base := t.base.leftUnitor.hom
  pro := t.pro.leftUnitor.hom
  ip := t.ip.leftUnitor.hom
  pip := t.pip.leftUnitor.hom
  basePro := SqIso.compatible_leftUnitor _
  proIP := SqIso.compatible_leftUnitor _
  ipPIP := SqIso.compatible_leftUnitor _

instance : IsIso t.leftUnitorHom := by
  rw [Hom.isIso_iff_base]
  exact inferInstanceAs (IsIso t.base.leftUnitor.hom)

lemma leftUnitorHom_base : t.leftUnitorHom.base = t.base.leftUnitor.hom := rfl

lemma leftUnitorHom_pro : t.leftUnitorHom.pro = t.pro.leftUnitor.hom := rfl

lemma leftUnitorHom_ip : t.leftUnitorHom.ip = t.ip.leftUnitor.hom := rfl

lemma leftUnitorHom_pip : t.leftUnitorHom.pip = t.pip.leftUnitor.hom := rfl

def rightUnitorHom : t.comp (id D) ⟶ t where
  base := t.base.rightUnitor.hom
  pro := t.pro.rightUnitor.hom
  ip := t.ip.rightUnitor.hom
  pip := t.pip.rightUnitor.hom
  basePro := SqIso.compatible_rightUnitor _
  proIP := SqIso.compatible_rightUnitor _
  ipPIP := SqIso.compatible_rightUnitor _

instance : IsIso t.rightUnitorHom := by
  rw [Hom.isIso_iff_base]
  exact inferInstanceAs (IsIso t.base.rightUnitor.hom)

lemma rightUnitorHom_base : t.rightUnitorHom.base = t.base.rightUnitor.hom := rfl

lemma rightUnitorHom_pro : t.rightUnitorHom.pro = t.pro.rightUnitor.hom := rfl

lemma rightUnitorHom_ip : t.rightUnitorHom.ip = t.ip.rightUnitor.hom := rfl

lemma rightUnitorHom_pip : t.rightUnitorHom.pip = t.pip.rightUnitor.hom := rfl

/-! ## Constant objects -/

variable {E : Type*} [Category.{v} E]
  (F : Tunnel C D) (G : Tunnel D E)
  {X : C} {Y : D} {Z : E}

/-- Comparison on constants. -/
def put (f : F.base.obj X ⟶ Y) :
    F.pip.obj (PIP.const.obj X) ⟶ PIP.const.obj Y :=
  (F.basePIP.app X).hom ≫ PIP.const.map f

lemma put_id {X Y : C} (f : X ⟶ Y) :
    (Tunnel.id C).put (X := X) f = PIP.const.map f := by
  unfold put
  rw [id_basePIP, SqIso.id_app, Iso.refl_hom]
  exact Category.id_comp (PIP.const.map f)

lemma put_comp (f : F.base.obj X ⟶ Y) (g : G.base.obj Y ⟶ Z) :
    G.pip.map (F.put f) ≫ G.put g =
      (F.comp G).put (X := X) (G.base.map f ≫ g) := by
  unfold put
  rw [G.pip.map_comp, Category.assoc, G.basePIP.naturality_assoc f,
    PIP.const.map_comp, ← Category.assoc, comp_basePIP]
  rfl

lemma put_nat {F F' : Tunnel C D} (α : F ⟶ F') (f : F'.base.obj X ⟶ Y) :
    α.pip.app (PIP.const.obj X) ≫ F'.put f = F.put (α.base.app X ≫ f) := by
  unfold put
  rw [α.basePIP.w_assoc, PIP.const.map_comp]

lemma put_square {X' : C} {Y' : D} (f : F.base.obj X ⟶ Y)
    (g : F.base.obj X' ⟶ Y') (x : X ⟶ X') (y : Y ⟶ Y')
    (h : F.base.map x ≫ g = f ≫ y) :
    F.pip.map (PIP.const.map x) ≫ F.put g = F.put f ≫ PIP.const.map y := by
  unfold put
  rw [F.basePIP.naturality_assoc, ← PIP.const.map_comp, h, PIP.const.map_comp,
    Category.assoc]

instance (f : F.base.obj X ⟶ Y) [IsIso f] : IsIso (F.put f) := by
  unfold put
  infer_instance

variable [Abelian C] [Abelian D] [Abelian E]
  {ι : Type*} {c : ComplexShape ι}
  {K : HomologicalComplex C c} {L : HomologicalComplex D c}
  {M : HomologicalComplex E c}

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F c
local notation "κ" => ↑ₕPIP.const

def putChain (f : (↑ₕF.base).obj K ⟶ L) :
    (↑ₕF.pip).obj ((κ).obj K) ⟶ (κ).obj L where
  f i := F.put (X := K.X i) (Y := L.X i) (f.f i)
  comm' i j _ := (F.put_square _ _ (K.d i j) (L.d i j) (f.comm i j).symm).symm

lemma putChain_id {L : HomologicalComplex C c} (f : K ⟶ L) :
    (Tunnel.id C).putChain (K := K) f = (κ).map f :=
  HomologicalComplex.hom_ext _ _ fun i => put_id (f.f i)

lemma putChain_comp (f : (↑ₕF.base).obj K ⟶ L) (g : (↑ₕG.base).obj L ⟶ M) :
    (↑ₕG.pip).map (F.putChain f) ≫ G.putChain g =
      (F.comp G).putChain (K := K) ((↑ₕG.base).map f ≫ g) :=
  HomologicalComplex.hom_ext _ _ fun i => F.put_comp G (X := K.X i)
    (Y := L.X i) (Z := M.X i) (f.f i) (g.f i)

lemma putChain_nat {F F' : Tunnel C D} (α : F ⟶ F')
    (f : (↑ₕF'.base).obj K ⟶ L) :
    (α.pip.mapHomologicalComplex _).app ((κ).obj K) ≫ F'.putChain f =
      F.putChain ((α.base.mapHomologicalComplex _).app K ≫ f) :=
  HomologicalComplex.hom_ext _ _ fun i => put_nat α (X := K.X i) (Y := L.X i) (f.f i)

lemma putChain_square {K' : HomologicalComplex C c}
    {L' : HomologicalComplex D c}
    (f : (↑ₕF.base).obj K ⟶ L) (g : (↑ₕF.base).obj K' ⟶ L')
    (x : K ⟶ K') (y : L ⟶ L')
    (h : (↑ₕF.base).map x ≫ g = f ≫ y) :
    (↑ₕF.pip).map ((κ).map x) ≫ F.putChain g = F.putChain f ≫ (κ).map y :=
  HomologicalComplex.hom_ext _ _ fun i =>
    F.put_square (f.f i) (g.f i) (x.f i) (y.f i)
      (HomologicalComplex.congr_hom h i)

instance (f : (↑ₕF.base).obj K ⟶ L) [IsIso f] :
    IsIso (F.putChain f) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  change IsIso (F.put (X := K.X i) (Y := L.X i) (f.f i))
  infer_instance

end Tunnel
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
