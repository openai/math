import OAI.CategoryTheory.DG.ChainTests
import OAI.CategoryTheory.DG.DiagramRepresentations

/-!
Tensoring on the right by chain complexes acts on DG modules and module representations.
-/

/-! Tensoring on the right by complexes. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory

namespace DGModule

variable {A B : DG.DGCat}

/- Small linearity calculation, abstracted from actions. -/
section

variable {H K U U' V V' : Cochain}

open BigradedDG (tensor) in
private theorem tensorAssoc_action (f : Pairing H U U') (g : Pairing K V V') (X : Cochain)
    (g' : Pairing K (tensor V X) (tensor V' X))
    (hg' : ∀ k v x, g'.e k ((product _ _).e v x) = (product _ _).e (g.e k v) x)
    (p : Pairing (tensor H K) (tensor (tensor U V) X) (tensor (tensor U' V') X))
    (hp : ∀ z t x, p.e z ((product _ _).e t x) = (product _ _).e ((Tensor.pair f g).e z t) x)
    (z y) :
    (Tensor.assocIso U' V' X).hom (p.e z y) =
    (Tensor.pair f g').e z ((Tensor.assocIso U V X).hom y) := by
  induction y using Tensor.ind with
  | ha => simp [*]
  | hp t x _ _ ht _ =>
    clear ht
    induction t using Tensor.ind with
    | ha _ _ h k => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, h, k]
    | hp u v _ _ hu _ =>
      induction z using Tensor.ind with
      | ha _ _ h k => simp only [map_add, LinearMap.add_apply, CochainMap.map_add, h, k]
      | hp _ _ _ _ _ hk =>
        rw [hp, Tensor.assocIso_prod, Tensor.pair_eq _ _ hk hu, Tensor.pair_eq _ _ hk hu, hg',
          map_smul, LinearMap.smul_apply, CochainMap.map_smul, Tensor.assocIso_prod]

end

/-- Associator moving tensor-by-complex past external product. -/
def externalTensorAssoc (M : DGModule A) (N : DGModule B) (X : Cochain) :
    (externalTensor M N).tensorChain X ⟶ externalTensor M (N.tensorChain X) where
  app t := (Tensor.assocIso (M.C t.1) (N.C t.2) X).hom
  linear {a b} := tensorAssoc_action (M.act _ _) (N.act _ _) X _
    (tensorChain_act a.2 b.2) _ (tensorChain_act (M := externalTensor M N) a b)

instance (M : DGModule A) (N : DGModule B) (X : Cochain) :
    IsIso (externalTensorAssoc M N X) :=
  (iso_iff _).mpr fun t => (α_ (M.C t.1) (N.C t.2) X).isIso_hom

def overTensor {M : DGModule A} {N : DGModule B} {a : A ⟶ B}
    (f : M ⟶ restrict a N) (X : Cochain) :
    M.tensorChain X ⟶ restrict a (N.tensorChain X) where
  app t := Tensor.map (f.app t) X.id
  linear {t s} z y := by
    change Tensor.map (f.app s) X.id (((M.tensorChain X).act t s).e z y) =
      ((N.tensorChain X).act _ _).e (a.map _ _ z) (Tensor.map (f.app t) X.id y)
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp =>
      rw [Tensor.map_prod, tensorChain_act, tensorChain_act, Tensor.map_prod, f.linear]
      rfl

end DGModule

namespace TotalRep

open DGModule

namespace TensorChain

open TotalRepOver

variable (X : Cochain) {A B C D : TotalRep}

def obj (M : TotalRep) : TotalRep := ⟨M.base, M.rep.tensorChain X⟩

def map (f : A ⟶ B) : obj X A ⟶ obj X B := ⟨f.base, overTensor f.hom X⟩

def fiberPoint (a : A.FiberPoint) : (obj X A).FiberPoint :=
  ⟨a.obj, a.complex ⊗ X, congrArg (· ⊗ X) a.eq⟩

lemma fiberPoint_surj (p : (obj X A).FiberPoint) : ∃ a : A.FiberPoint, fiberPoint X a = p :=
  ⟨A.rep.fiber p.obj, DGModule.Fiber.ext rfl⟩

lemma sends {f : A ⟶ B} {a : A.FiberPoint} {b : B.FiberPoint} {φ} (s : Sends f a b φ) :
    Sends (map X f) (fiberPoint X a) (fiberPoint X b) (φ ▷ X) := by
  cases s using DGModule.MapsFiber.ind
  exact ⟨rfl, HEq.rfl⟩

end TensorChain

open TensorChain TotalRepOver in
def tensorChain (X : Cochain) : TotalRep ⥤ TotalRep where
  obj := TensorChain.obj X
  map := TensorChain.map X
  map_id M := by
    refine fiberPoint_ext rfl ?_
    intro p
    obtain ⟨a, rfl⟩ := fiberPoint_surj X p
    exact agree (sends X (sends_id a)) (sends_id _) (id_whiskerRight _ _)
  map_comp f g := by
    refine fiberPoint_ext rfl ?_
    intro p
    obtain ⟨a, rfl⟩ := fiberPoint_surj X p
    obtain ⟨b, h, s⟩ := sends_exists f a
    obtain ⟨_, k, t⟩ := sends_exists g b
    exact agree (sends X (s.comp t)) ((sends X s).comp (sends X t)) (comp_whiskerRight h k X)

namespace TensorChain

variable (X : Cochain) {A B C D : TotalRep}

def interchange (A B : TotalRep) :
    (TotalRep.tensorChain X).obj (A ⊗ B) ⟶ A ⊗ (TotalRep.tensorChain X).obj B :=
  ⟨𝟙 _, externalTensorAssoc A.rep B.rep X⟩

open TotalRepOver

lemma sends_interchange (a : A.FiberPoint) (b : B.FiberPoint) :
    Sends (TensorChain.interchange X A B) (fiberPoint X (pair a b)) (pair a (fiberPoint X b))
      (α_ a.complex b.complex X).hom := by
  cases a using DGModule.Fiber.ind
  cases b using DGModule.Fiber.ind
  exact ⟨rfl, HEq.rfl⟩

lemma interchange_natural (f : A ⟶ C) (g : B ⟶ D) :
    (TotalRep.tensorChain X).map (f ⊗ₘ g) ≫ TensorChain.interchange X C D =
    TensorChain.interchange X A B ≫ (f ⊗ₘ (TotalRep.tensorChain X).map g) := by
  refine fiberPoint_ext rfl ?_
  intro p
  obtain ⟨t, rfl⟩ := fiberPoint_surj X p
  obtain ⟨a, b, rfl⟩ := pair_surj t
  obtain ⟨c, h, s⟩ := sends_exists f a
  obtain ⟨d, k, u⟩ := sends_exists g b
  exact agree ((sends X (s.tensor u)).comp (sends_interchange _ _ _))
    ((sends_interchange X a b).comp (s.tensor (sends X u)))
    (associator_naturality h k (𝟙 X))

lemma interchange_assoc (A B C : TotalRep) :
    TensorChain.interchange X (A ⊗ B) C ≫ (α_ _ _ _).hom =
    (TotalRep.tensorChain X).map (α_ _ _ _).hom ≫ TensorChain.interchange X A (B ⊗ C) ≫
      A ◁ TensorChain.interchange X B C := by
  refine fiberPoint_ext ?_ ?_
  · change (α_ A.base B.base C.base).hom =
      (α_ _ _ _).hom ≫ A.base ◁ 𝟙 _
    simp
  · intro p
    obtain ⟨t, rfl⟩ := fiberPoint_surj X p
    obtain ⟨ab, c, rfl⟩ := pair_surj t
    obtain ⟨a, b, rfl⟩ := pair_surj ab
    exact agree ((sends_interchange X _ _).comp (sends_reassoc a b (fiberPoint X c)))
      ((sends X (sends_reassoc a b c)).comp
        ((sends_interchange _ _ _).comp ((sends_interchange X b c).left a)))
      (pentagon a.complex b.complex c.complex X).symm

lemma interchange_unit (A : TotalRep) :
    (TotalRep.tensorChain X).map (λ_ A).inv ≫ TensorChain.interchange X _ _ = (λ_ _).inv := by
  refine fiberPoint_ext rfl ?_
  intro p
  obtain ⟨a, rfl⟩ := fiberPoint_surj X p
  exact agree ((sends X (sends_leftUnitInv a)).comp (sends_interchange _ _ _))
    (sends_leftUnitInv (fiberPoint X a)) (leftUnitor_tensor_inv a.complex X).symm

variable {X} {Y : Cochain}

def mapChain (f : X ⟶ Y) (A : TotalRep) :
    (TotalRep.tensorChain X).obj A ⟶ (TotalRep.tensorChain Y).obj A :=
  ⟨𝟙 _, tensorChainMap (𝟙 _) f⟩

def unitMap (A : TotalRep) : (TotalRep.tensorChain (𝟙_ Cochain)).obj A ⟶ A :=
  ⟨𝟙 _, (tensorRightUnit A.rep).hom⟩

def assocMap (X Y : Cochain) (A : TotalRep) :
    (TotalRep.tensorChain Y).obj ((TotalRep.tensorChain X).obj A) ⟶
      (TotalRep.tensorChain (X ⊗ Y)).obj A :=
  ⟨𝟙 _, (tensorAssoc A.rep X Y).hom⟩

lemma sends_mapChain (f : X ⟶ Y) (a : A.FiberPoint) :
    Sends (mapChain f A) (fiberPoint X a) (fiberPoint Y a) (a.complex ◁ f) := by
  cases a using DGModule.Fiber.ind
  exact ⟨rfl, HEq.rfl⟩

lemma sends_unitMap (a : A.FiberPoint) :
    Sends (unitMap A) (fiberPoint _ a) a (ρ_ a.complex).hom := by
  cases a using DGModule.Fiber.ind
  exact ⟨rfl, HEq.rfl⟩

lemma sends_assocMap (X Y : Cochain) (a : A.FiberPoint) :
    Sends (TensorChain.assocMap X Y A) (fiberPoint Y (fiberPoint X a)) (fiberPoint (X ⊗ Y) a)
      (α_ a.complex X Y).hom := by
  cases a using DGModule.Fiber.ind
  exact ⟨rfl, HEq.rfl⟩

@[reassoc] lemma mapChain_natural (f : X ⟶ Y) (g : A ⟶ B) :
    (TotalRep.tensorChain X).map g ≫ mapChain f B = mapChain f A ≫
      (TotalRep.tensorChain Y).map g := by
  refine fiberPoint_ext rfl ?_
  intro p
  obtain ⟨a, rfl⟩ := fiberPoint_surj X p
  obtain ⟨b, h, s⟩ := sends_exists g a
  exact agree ((sends X s).comp (sends_mapChain f b)) ((sends_mapChain f a).comp (sends Y s))
    (whisker_exchange h f).symm

@[reassoc] lemma unitMap_natural (g : A ⟶ B) :
    (TotalRep.tensorChain (𝟙_ Cochain)).map g ≫ unitMap B = unitMap A ≫ g := by
  refine fiberPoint_ext rfl ?_
  intro p
  obtain ⟨a, rfl⟩ := fiberPoint_surj _ p
  obtain ⟨b, h, s⟩ := sends_exists g a
  exact agree ((sends _ s).comp (sends_unitMap b)) ((sends_unitMap a).comp s)
    (rightUnitor_naturality h)

@[reassoc] lemma assocMap_natural (X Y : Cochain) (g : A ⟶ B) :
    (TotalRep.tensorChain Y).map ((TotalRep.tensorChain X).map g) ≫ TensorChain.assocMap X Y B =
    TensorChain.assocMap X Y A ≫ (TotalRep.tensorChain (X ⊗ Y)).map g := by
  refine fiberPoint_ext rfl ?_
  intro p
  obtain ⟨p, rfl⟩ := fiberPoint_surj Y p
  obtain ⟨a, rfl⟩ := fiberPoint_surj X p
  obtain ⟨b, h, s⟩ := sends_exists g a
  exact agree ((sends Y (sends X s)).comp (sends_assocMap X Y b))
    ((sends_assocMap X Y a).comp (sends _ s))
    (associator_naturality_left h X Y)

lemma mapChain_interchange (f : X ⟶ Y) (A B : TotalRep) :
    TensorChain.interchange X A B ≫ A ◁ mapChain f B = mapChain f (A ⊗ B) ≫
      TensorChain.interchange Y A B := by
  refine fiberPoint_ext (whiskerLeft_id A.base B.base) ?_
  intro p
  obtain ⟨t, rfl⟩ := fiberPoint_surj X p
  obtain ⟨a, b, rfl⟩ := pair_surj t
  exact agree ((sends_interchange X a b).comp ((sends_mapChain f b).left a))
    ((sends_mapChain f _).comp (sends_interchange Y a b)) (associator_naturality_right a.complex b.complex f).symm

lemma unitMap_interchange (A B : TotalRep) :
    TensorChain.interchange (𝟙_ Cochain) A B ≫ A ◁ unitMap B = unitMap (A ⊗ B) := by
  refine fiberPoint_ext (whiskerLeft_id A.base B.base) ?_
  intro p
  obtain ⟨t, rfl⟩ := fiberPoint_surj _ p
  obtain ⟨a, b, rfl⟩ := pair_surj t
  exact agree ((sends_interchange _ a b).comp ((sends_unitMap b).left a))
    (sends_unitMap _) (rightUnitor_tensor_hom a.complex b.complex).symm

lemma assocMap_interchange (X Y : Cochain) (A B : TotalRep) :
    (TotalRep.tensorChain Y).map (TensorChain.interchange X A B) ≫ TensorChain.interchange Y A
      ((TotalRep.tensorChain X).obj B) ≫ A ◁ TensorChain.assocMap X Y B =
    TensorChain.assocMap X Y (A ⊗ B) ≫ TensorChain.interchange (X ⊗ Y) A B := by
  refine fiberPoint_ext (whiskerLeft_id A.base B.base) ?_
  intro p
  obtain ⟨p, rfl⟩ := fiberPoint_surj Y p
  obtain ⟨t, rfl⟩ := fiberPoint_surj X p
  obtain ⟨a, b, rfl⟩ := pair_surj t
  exact agree ((sends Y (sends_interchange X a b)).comp
      ((sends_interchange Y a (fiberPoint X b)).comp ((sends_assocMap X Y b).left a)))
    ((sends_assocMap X Y _).comp (sends_interchange _ a b))
    (pentagon a.complex b.complex X Y)

end TensorChain
end TotalRep

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open BigradedDG MonoidalCategory
open VertexString TotalRep TotalRep.TensorChain

namespace TotalRep.TensorChain

variable (S : Cochain)

@[reassoc] lemma interchange_left (A : TotalRep) {B C : TotalRep} (g : B ⟶ C) :
    (tensorChain S).map (A ◁ g) ≫ interchange S A C =
    interchange S A B ≫ A ◁ (tensorChain S).map g := by
  simpa only [id_tensorHom] using interchange_natural S (𝟙 A) g

@[reassoc] lemma interchange_right {A C : TotalRep} (f : A ⟶ C) (B : TotalRep) :
    (tensorChain S).map (f ▷ B) ≫ interchange S C B =
    interchange S A B ≫ f ▷ (tensorChain S).obj B := by
  have h := interchange_natural S f (𝟙 B)
  rw [tensorHom_id, (tensorChain S).map_id B, tensorHom_id] at h
  exact h

def mapSplit {A B C : TotalRep} (p : A ⟶ B ⊗ C) :
    (tensorChain S).obj A ⟶ B ⊗ (tensorChain S).obj C :=
  (tensorChain S).map p ≫ interchange S B C

lemma mapSplit_nat {x y l r l' r' : TotalRep}
    {p : x ⟶ l ⊗ r} {q : y ⟶ l' ⊗ r'}
    {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
    (e : f ≫ q = p ≫ (g ⊗ₘ h)) :
    (tensorChain S).map f ≫ mapSplit S q =
    mapSplit S p ≫ (g ⊗ₘ (tensorChain S).map h) := by
  unfold mapSplit
  rw [← Functor.map_comp_assoc, e, Functor.map_comp_assoc, interchange_natural, assoc]

lemma mapSplit_assoc {x ab a b c bc : TotalRep}
    {p : x ⟶ ab ⊗ c} {q : ab ⟶ a ⊗ b} {r : x ⟶ a ⊗ bc} {s : bc ⟶ b ⊗ c}
    (e : p ≫ q ▷ c ≫ (α_ _ _ _).hom = r ≫ a ◁ s) :
    mapSplit S p ≫ q ▷ (tensorChain S).obj c ≫ (α_ _ _ _).hom =
    mapSplit S r ≫ a ◁ mapSplit S s := by
  unfold mapSplit
  rw [assoc, ← interchange_right_assoc, interchange_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, assoc, e, Functor.map_comp_assoc,
      interchange_left_assoc, whiskerLeft_comp, assoc]

lemma mapSplit_unit {x i : TotalRep}
    {p : x ⟶ i ⊗ x} {q : i ⟶ 𝟙_ TotalRep}
    (e : p ≫ q ▷ x = (λ_ _).inv) :
    mapSplit S p ≫ q ▷ (tensorChain S).obj x = (λ_ _).inv := by
  unfold mapSplit
  rw [assoc, ← interchange_right, ← Functor.map_comp_assoc, e, interchange_unit]

lemma mapChain_mapSplit {A B C : TotalRep} {S T : Cochain}
    (f : S ⟶ T) (p : A ⟶ B ⊗ C) :
    mapChain f A ≫ mapSplit T p = mapSplit S p ≫ (𝟙 B ⊗ₘ mapChain f C) := by
  unfold mapSplit
  rw [id_tensorHom, assoc, mapChain_interchange, mapChain_natural_assoc]

lemma unitMap_mapSplit {A B C : TotalRep} (p : A ⟶ B ⊗ C) :
    unitMap A ≫ p = mapSplit (𝟙_ Cochain) p ≫ (𝟙 B ⊗ₘ unitMap C) := by
  unfold mapSplit
  rw [id_tensorHom, assoc, unitMap_interchange, unitMap_natural]

lemma assocMap_mapSplit {A B C : TotalRep} (S T : Cochain) (p : A ⟶ B ⊗ C) :
    assocMap S T A ≫ mapSplit (S ⊗ T) p = mapSplit T (mapSplit S p) ≫ (𝟙 B ⊗ₘ assocMap S T C) := by
  unfold mapSplit
  rw [id_tensorHom, assoc, Functor.map_comp_assoc, assocMap_interchange, assocMap_natural_assoc]

end TotalRep.TensorChain

variable {V W : Type} {loose : Bool}

namespace ModuleDiagram

variable {A : AlgebraDiagram V TotalRep} {B : AlgebraDiagram W TotalRep}
  {j : V → W} {a : AlgebraDiagram.Map j A B} {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}

/-- Tensor a role by a complex. -/
def tensorChain (X : ModuleDiagram A loose) (S : Cochain) : ModuleDiagram A loose where
  obj x := (TotalRep.tensorChain S).obj (X.obj x)
  map f := (TotalRep.tensorChain S).map (X.map f)
  split p := mapSplit S (X.split p)
  law := {
    map_id _ := by rw [X.law.map_id, (TotalRep.tensorChain S).map_id]
    map_comp _ _ := by rw [X.law.map_comp, Functor.map_comp]
    nat h := mapSplit_nat S (X.law.nat h)
    coassoc p q r s := mapSplit_assoc S (X.law.coassoc p q r s)
    start x := mapSplit_unit S (X.law.start x)
  }

def Map.tensorChain (u : Map a X Y) (S : Cochain) :
    Map a (X.tensorChain S) (Y.tensorChain S) where
  app x := (TotalRep.tensorChain S).map (u.app x)
  maps := {
    nat f := by
      change (TotalRep.tensorChain S).map _ ≫ _ = _ ≫ (TotalRep.tensorChain S).map _
      rw [← Functor.map_comp, ← Functor.map_comp, u.maps.nat]
    split p := mapSplit_nat S (u.maps.split p)
  }

variable (X)

def tensorChainMap {S T : Cochain} (f : S ⟶ T) :
    ModuleDiagram.Hom (X.tensorChain S) (X.tensorChain T) where
  app x := mapChain f (X.obj x)
  maps := {
    nat g := mapChain_natural f (X.map g)
    split p := mapChain_mapSplit f (X.split p)
  }

def tensorUnit : ModuleDiagram.Hom (X.tensorChain (𝟙_ Cochain)) X where
  app x := unitMap (X.obj x)
  maps := {
    nat g := unitMap_natural (X.map g)
    split p := unitMap_mapSplit (X.split p)
  }

def tensorAssoc (S T : Cochain) :
    ModuleDiagram.Hom ((X.tensorChain S).tensorChain T) (X.tensorChain (S ⊗ T)) where
  app x := assocMap S T (X.obj x)
  maps := {
    nat g := assocMap_natural S T (X.map g)
    split p := assocMap_mapSplit S T (X.split p)
  }

end ModuleDiagram

namespace ModuleRep

open DGModule

variable {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {j : V → W} {a : AlgebraDiagram.Map j A B} {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
  {K : AlgebraRep A} {L : AlgebraRep B} {M : ModuleRep K X} {N : ModuleRep L Y}
  {c : AlgebraRep.Map a K L} {u : ModuleDiagram.Map a X Y}

def tensorChain (M : ModuleRep K X) (S : Cochain) : ModuleRep K X where
  obj x := (M.obj x).tensorChain S
  map f := overTensor (M.map f) S
  split p := tensorHom (mapSplit S (M.total.split p))
  law := (M.total.tensorChain S).law

def Map.tensorChain (f : Map c u M N) (S : Cochain) :
    Map c u (M.tensorChain S) (N.tensorChain S) where
  app x := overTensor (f.app x) S
  maps := (f.total.tensorChain S).maps

def tensorChainMap (M : ModuleRep K X) {S T : Cochain} (f : S ⟶ T) :
    M.tensorChain S ⟶ M.tensorChain T where
  app x := DGModule.tensorChainMap (𝟙 (M.obj x)) f
  maps := (M.total.tensorChainMap f).maps

def tensorUnit (M : ModuleRep K X) : M.tensorChain (𝟙_ Cochain) ⟶ M where
  app x := (tensorRightUnit (M.obj x)).hom
  maps := M.total.tensorUnit.maps

def tensorAssoc (M : ModuleRep K X) (S T : Cochain) :
    (M.tensorChain S).tensorChain T ⟶ M.tensorChain (S ⊗ T) where
  app x := (DGModule.tensorAssoc (M.obj x) S T).hom
  maps := (M.total.tensorAssoc S T).maps

def tensorChainObj (M : ModuleRep K X) : Cochain ⥤ ModuleRep K X where
  obj := M.tensorChain
  map := M.tensorChainMap
  map_id S := Map.ext (funext fun x => (tensored.obj (M.obj x)).map_id S)
  map_comp f g := Map.ext (funext fun x => (tensored.obj (M.obj x)).map_comp f g)

def tensorAction (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    ModuleRep K X ⥤ Cochain ⥤ ModuleRep K X where
  obj := tensorChainObj
  map f := {
    app := f.tensorChain
    naturality _ _ g := Map.ext (funext fun x =>
      (tensored.map (f.component x)).naturality g)
  }
  map_id M := NatTrans.ext (funext fun S => Map.ext (funext fun x =>
    (tensored.flip.obj S).map_id (M.obj x)))
  map_comp f g := NatTrans.ext (funext fun S => Map.ext (funext fun x =>
    (tensored.flip.obj S).map_comp (f.component x) (g.component x)))

def tensorActionUnit (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    (ModuleRep.tensorAction K X).flip.obj (𝟙_ Cochain) ⟶ 𝟭 (ModuleRep K X) where
  app := tensorUnit
  naturality _ _ f := Map.ext (funext fun x =>
    DGModule.tensorAction.unit.hom.naturality (f.component x))

def tensorActionAssoc (K : AlgebraRep A) (X : ModuleDiagram A loose) (S T : Cochain) :
    (ModuleRep.tensorAction K X).flip.obj S ⋙ (ModuleRep.tensorAction K X).flip.obj T ⟶
    (ModuleRep.tensorAction K X).flip.obj (S ⊗ T) where
  app M := ModuleRep.tensorAssoc M S T
  naturality _ _ f := Map.ext (funext fun x =>
    (DGModule.tensorAction.assoc S T).hom.naturality (f.component x))

end ModuleRep

end

end OAI.CategoryTheory.DG
