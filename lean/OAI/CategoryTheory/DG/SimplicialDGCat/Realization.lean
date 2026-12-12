import OAI.CategoryTheory.DG.Grassmann.Composition
import OAI.CategoryTheory.DG.SimplicialTotal.MonoidalStructure

/-!
The realization uses the objects at simplicial degree zero and realizes the simplicial complexes of
morphisms between them.
-/

/-! Monoidal structure on evaluation. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false

variable {J C : Type*} [Category* J] [Category* C] [MonoidalCategory C] (j : J)

def evaluationCore :
    ((evaluation J C).obj j).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity _ _ _ := by
    dsimp only [Iso.refl]
    rw [id_whiskerRight, whiskerLeft_id, id_comp, id_comp, id_comp]
    exact (comp_id _).symm
  left_unitality _ := by
    dsimp only [Iso.refl]
    rw [id_whiskerRight, id_comp, id_comp]; rfl
  right_unitality _ := by
    dsimp only [Iso.refl]
    rw [whiskerLeft_id, id_comp, id_comp]; rfl

scoped instance : ((evaluation J C).obj j).Monoidal :=
  (evaluationCore j).toMonoidal

scoped instance [BraidedCategory C] : ((evaluation J C).obj j).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

end

end OAI.CategoryTheory.DG.SimplicialDGCat

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

abbrev root : SimplexOp := Opposite.op ⦋0⦌

structure WeightedDomain where
  K : SSet.{0}
  v : Grassmann (SimplicialTotal.normalizedChains.obj K)
  nonempty : Nonempty (K.obj root)

namespace WeightedDomain

variable {S T U V : WeightedDomain}

abbrev Cell (S : WeightedDomain) (i : SimplexOp) := S.K.obj i

def unitDomain : WeightedDomain :=
  ⟨𝟙_ SSet.{0}, unitElement, ⟨⟨⟩⟩⟩

def tensorDomain (S T : WeightedDomain) : WeightedDomain where
  K := S.K ⊗ T.K
  v := map (shuffle S.K T.K) (pair S.v T.v)
  nonempty := ⟨(Classical.choice S.nonempty, Classical.choice T.nonempty)⟩

/-- A shape-preserving map. -/
structure WeightMap (S T : WeightedDomain) where
  u : S.K ⟶ T.K
  keeps : map (SimplicialTotal.normalizedChains.map u) S.v = T.v

namespace WeightMap

abbrev cell (r : WeightMap S T) (i) : S.Cell i → T.Cell i := r.u.app i

def refl (S : WeightedDomain) : WeightMap S S :=
  ⟨𝟙 _, by rw [SimplicialTotal.normalizedChains.map_id, Grassmann.map_id]⟩

def trans (r : WeightMap S T) (s : WeightMap T U) : WeightMap S U :=
  ⟨r.u ≫ s.u, by rw [SimplicialTotal.normalizedChains.map_comp, map_comp, r.keeps, s.keeps]⟩

def both (r : WeightMap S U) (s : WeightMap T V) :
    WeightMap (S.tensorDomain T) (U.tensorDomain V) :=
  ⟨r.u ⊗ₘ s.u, by
    dsimp only [tensorDomain]
    rw [← map_comp, ← shuffle_nat, map_comp, map_tensorHom, r.keeps, s.keeps]⟩

def swap : WeightMap (S.tensorDomain T) (T.tensorDomain S) :=
  ⟨(β_ _ _).hom, by
    dsimp only [tensorDomain]
    rw [← map_comp, shuffle_braid, map_comp, map_braiding]⟩

def braid : WeightMap ((S.tensorDomain T).tensorDomain U) (S.tensorDomain (T.tensorDomain U)) :=
  ⟨(α_ _ _ _).hom, by
    have h := congrArg (fun f => Grassmann.map f (pair (pair S.v T.v) U.v)) (lhs_eq S.K T.K U.K)
    simp only [SimplicialTotal.lhs, SimplicialTotal.rhs, map_comp, map_tensorHom, Grassmann.map_id,
        map_associator] at h
    exact h⟩

def unbraid : WeightMap (S.tensorDomain (T.tensorDomain U)) ((S.tensorDomain T).tensorDomain U) :=
  ⟨(α_ _ _ _).inv, by
    rw [← (braid (S := S) (T := T) (U := U)).keeps, ← map_comp]
    dsimp only [braid]
    rw [← SimplicialTotal.normalizedChains.map_comp, Iso.hom_inv_id, SimplicialTotal.normalizedChains.map_id, Grassmann.map_id]⟩

def square :
    WeightMap ((S.tensorDomain T).tensorDomain (U.tensorDomain V)) ((S.tensorDomain U).tensorDomain
        (T.tensorDomain V)) :=
  braid.trans <| ((refl _).both
    (unbraid.trans ((swap.both (refl _)).trans braid))).trans unbraid

def unitIncl : WeightMap S (unitDomain.tensorDomain S) :=
  ⟨(λ_ _).inv, (shuffled_unitElement_left S.v).symm⟩

def rightUnitIncl : WeightMap S (S.tensorDomain unitDomain) := WeightMap.unitIncl.trans swap

end WeightMap
end WeightedDomain

variable {S T : WeightedDomain} {A B : SimplexOp ⥤ Cochain}

abbrev Labels (S : WeightedDomain) (A : SimplexOp ⥤ Cochain) :=
  ∀ i, S.Cell i → Grassmann (A.obj i)

def Represents (S : WeightedDomain) {A : SimplexOp ⥤ Cochain}
    (x : Grassmann (realize.obj A)) (g : Labels S A) : Prop :=
  ∃ a : Label A S.K, evalLabel a S.v = x ∧
    ∀ i (p : S.Cell i), a.atSimplex (i := i.unop) p = g i p

namespace Represents

variable {x y : Grassmann (realize.obj A)} {g h : Labels S A}

lemma eq (hx : Represents S x g) (hy : Represents S y h)
    (H : ∀ i p, g i p = h i p) :
    x = y := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  obtain rfl : a = b :=
    label_ext fun i p => (ha _ p).trans ((H _ p).trans (hb _ p).symm)
  rfl

lemma congr (hx : Represents S x g) (H : ∀ i p, g i p = h i p) : Represents S x h := by
  rwa [← show g = h from funext fun i => funext (H i)]

lemma raw (a : Label A S.K) :
    Represents S (evalLabel a S.v) (fun i p => a.atSimplex (i := i.unop) p) :=
  ⟨a, rfl, fun _ _ => rfl⟩

lemma pre (hx : Represents S x g) (r : WeightedDomain.WeightMap T S) :
    Represents T x (fun i p => g i (r.cell i p)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  refine ⟨a.pre r.u, ?_, fun _ _ => ha _ _⟩
  rw [← evalLabel_pre, r.keeps]

lemma post (hx : Represents S x g) (f : A ⟶ B) :
    Represents S (map (realize.map f) x) (fun i p => map (f.app i) (g i p)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact ⟨a.post f, (evalLabel_post ..).symm,
    fun i p => congrArg (map (f.app i)) (ha i p)⟩

lemma both {z : Grassmann (realize.obj B)} {k : Labels T B}
    (hx : Represents S x g) (hz : Represents T z k) :
    Represents (S.tensorDomain T) (shuffleProduct x z) (fun i p => pair (g i p.1) (k i p.2)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hz
  exact ⟨a.mul b, (shuffleProduct_evalLabel ..).symm,
    fun i p => congrArg₂ pair (ha i p.1) (hb i p.2)⟩

lemma const {C : Cochain} (c : Grassmann C) :
    Represents .unitDomain (includeConstant c) (fun _ _ => c) :=
  ⟨constantLabel _ c, constantLabel_unitElement c, fun _ _ => rfl⟩

end Represents

def RepresentableGen {A : SimplexOp ⥤ Cochain} (x : Grassmann (realize.obj A)) : Prop :=
  ∃ S g, Represents S x g

lemma representableGen_generator (A : SimplexOp ⥤ Cochain) {i : SimplexCategory}
    (w : Grassmann (standardChains.obj i)) (x : Grassmann (A.obj (Opposite.op i))) :
    RepresentableGen (generator A w x) := by
  rw [← evalLabel_representedLabel]
  exact ⟨⟨_, w, ⟨SSet.stdSimplex.objEquiv.symm (⦋0⦌.const i 0)⟩⟩,
    _, Represents.raw _⟩

lemma representableGen_ext {C : Cochain} {f g : Grassmann (realize.obj A) → Grassmann C}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ x, RepresentableGen x → f x = g x) :
    ∀ x, f x = g x :=
  generator_ext hf hg (fun _ _ _ => h _ (representableGen_generator ..))

lemma represents_ext {C : Cochain} {f g : Grassmann (realize.obj A) → Grassmann C}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ S x v, Represents S x v → f x = g x) :
    ∀ x, f x = g x :=
  representableGen_ext hf hg (fun _ ⟨_, _, b⟩ => h _ _ _ b)

lemma representableGen_samples :
    Determining (fun x : {x : Grassmann (realize.obj A) // RepresentableGen x} => x.val) :=
  fun hf hg h => representableGen_ext hf hg (fun _ b => h ⟨_, b⟩)

end

end OAI.CategoryTheory.DG.SimplicialDGCat

/-! Vertex simplicial homs. With a composition-operation, and a map simplicial-operation for
every simplicial functor. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat Limits

abbrev VertexObj (X : SimplexOp ⥤ DG.DGCat) := (X.obj root).Obj

def path (i : SimplexOp) : root ⟶ i := (i.unop.const ⦋0⦌ 0).op

lemma path_root : path root = 𝟙 root := Subsingleton.elim ..

def vertexCone {C : Type*} [Category C] (X : SimplexOp ⥤ C) :
    (Functor.const SimplexOp).obj (X.obj root) ⟶ X where
  app i := X.map (path i)
  naturality i j f := (id_comp _).trans (by
    rw [← X.map_comp, show path i ≫ f = path j from Subsingleton.elim ..])

def cone (X : SimplexOp ⥤ DG.DGCat) : Cone X :=
  ⟨X.obj root, vertexCone X⟩

abbrev vertexSection (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) : Section X :=
  coneSection (cone X) a

lemma vertexSection_root (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) :
    (vertexSection X a).obj root = a :=
  obj_congr (show X.map (path root) = 𝟙 _ by rw [path_root, X.map_id]) _

def homDiagram (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) : SimplexOp ⥤ Cochain :=
  fiber (vertexSection X a) (vertexSection X b)

def inclConstant (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) :
    constDiagram.obj ((X.obj root).homComplex a b) ⟶ homDiagram X a b :=
  (diagonalCone (cone X) a b).π

variable {X Y : SimplexOp ⥤ DG.DGCat}

abbrev atRoot (f : X ⟶ Y) : VertexObj X → VertexObj Y :=
  (f.app root).obj

lemma atRoot_vertexSection (f : X ⟶ Y) (a : VertexObj X) (i) :
    (f.app i).obj ((vertexSection X a).obj i) = (vertexSection Y (atRoot f a)).obj i :=
  obj_congr (f.naturality (path i)) a

def mapDiagram (f : X ⟶ Y) (a b : VertexObj X) :
    homDiagram X a b ⟶ homDiagram Y (atRoot f a) (atRoot f b) :=
  fiberMap f (atRoot_vertexSection f a) (atRoot_vertexSection f b)

lemma map_on {A B : DG.DGCat} {a b : A.Obj}
    (f : A ⟶ B) {a' b'} (ha : f.obj a = a') (hb : f.obj b = b')
    (x : GrassmannHom A a b) :
    map (on f ha hb) x = Grassmann.rename (via f x) ha hb := by
  subst ha; subst hb
  rw [Grassmann.rename_rfl]
  rfl

lemma prod_natural {A B : DG.DGCat} {a b c : A.Obj}
    (f : A ⟶ B) {a' b' c'}
    (ha : f.obj a = a') (hb : f.obj b = b') (hc : f.obj c = c') :
    (on f hb hc ⊗ₘ on f ha hb) ≫ tensorLiftOfPair (B.comp _ _ _) =
      tensorLiftOfPair (A.comp _ _ _) ≫ on f ha hc := by
  subst ha; subst hb; subst hc
  apply hom_pair_ext
  intro y x
  rw [map_comp, map_tensorHom, map_comp]
  exact (via_mul f y x).symm

def product (X : SimplexOp ⥤ DG.DGCat) (a b c : VertexObj X) :
    homDiagram X b c ⊗ homDiagram X a b ⟶ homDiagram X a c where
  app i := tensorLiftOfPair ((X.obj i).comp _ _ _)
  naturality _ _ f :=
    prod_natural (X.map f) ((vertexSection X a).map f) ((vertexSection X b).map f) ((vertexSection X c).map f)

def pairIso (X Y : SimplexOp ⥤ DG.DGCat) (a b : VertexObj (X ⊗ Y)) :
    (homDiagram X a.1 b.1 ⊗ homDiagram Y a.2 b.2) ≅ homDiagram (X ⊗ Y) a b :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    dsimp only [Iso.refl]
    rewrite [comp_id, id_comp]
    exact (on_tensor (X.map f) (Y.map f)
      ((vertexSection X a.1).map f) ((vertexSection X b.1).map f)
      ((vertexSection Y a.2).map f) ((vertexSection Y b.2).map f)).symm

end

end OAI.CategoryTheory.DG.SimplicialDGCat

/-! Total dg category from a simplicial dg category. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

variable {X Y Z : SimplexOp ⥤ DG.DGCat} {S T : WeightedDomain}
variable {a b c d : VertexObj X}

abbrev hom (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) := realize.obj (homDiagram X a b)

abbrev Arr (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) := Grassmann (hom X a b)

abbrev FieldAt (S : WeightedDomain) (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) :=
  ∀ i, S.Cell i → GrassmannHom (X.obj i) ((vertexSection X a).obj i) ((vertexSection X b).obj i)

def compGen (y : Arr X b c) (x : Arr X a b) : Arr X a c :=
  map (realize.map (SimplicialDGCat.product X a b c)) (shuffleProduct y x)

@[fun_prop] lemma evenLinear_compGen_right (y : Arr X b c) :
    EvenLinear (fun x : Arr X a b => compGen y x) := by unfold compGen; fun_prop

@[fun_prop] lemma evenLinear_compGen_left (x : Arr X a b) :
    EvenLinear (fun y : Arr X b c => compGen y x) := by unfold compGen; fun_prop

def entryHom (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj X) :
    (X.obj root).homComplex a b ⟶ hom X a b :=
  (includeConstantIso _).hom ≫ realize.map (inclConstant X a b)

def entryArr (X : SimplexOp ⥤ DG.DGCat) {a b : VertexObj X}
    (x : GrassmannHom (X.obj root) a b) : Arr X a b :=
  map (entryHom X a b) x

def one (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) : Arr X a a :=
  entryArr X (ident _ a)

lemma Represents.compGen {y : Arr X b c} {x : Arr X a b}
    {g : FieldAt S X b c} {h : FieldAt T X a b}
    (hy : Represents S y g) (hx : Represents T x h) :
    Represents (S.tensorDomain T) (SimplicialDGCat.compGen y x) (fun i p => g i p.1 ⋄ₛ h i p.2) :=
  (hy.both hx).post (SimplicialDGCat.product X a b c)

lemma represents_entry (X : SimplexOp ⥤ DG.DGCat) {a b : VertexObj X}
    (x : GrassmannHom (X.obj root) a b) :
    Represents .unitDomain (entryArr X x) (fun i _ => via (X.map (path i)) x) := by
  rw [entryArr, entryHom, map_comp]
  exact (Represents.const x).post (inclConstant X a b)

lemma represents_one (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) :
    Represents .unitDomain (one X a) (fun i _ => ident (X.obj i) ((vertexSection X a).obj i)) :=
  (represents_entry X (ident _ a)).congr (fun i _ => via_ident (X.map (path i)))

def structureOf (X : SimplexOp ⥤ DG.DGCat) : DGComposition (hom X) where
  one := one X
  comp := compGen
  transform_one t a := by rw [one, entryArr, transform_map, transform_ident]
  evenLinear_left := evenLinear_compGen_left
  evenLinear_right := evenLinear_compGen_right
  transform_comp t y x := by simp [compGen,transform_shuffleProduct]
  one_comp := by
    refine represents_ext (evenLinear_compGen_right _) EvenLinear.id ?_
    intro S x g hx
    exact ((represents_one X _).compGen hx |>.pre .unitIncl).eq hx (fun _ _ => ident_mul _)
  comp_one := by
    refine represents_ext (evenLinear_compGen_left _) EvenLinear.id ?_
    intro S x g hx
    exact ((hx.compGen (represents_one X _)).pre .rightUnitIncl).eq hx (fun _ _ => mul_ident _)
  assoc z y x := by
    revert z
    refine represents_ext (by fun_prop) (by fun_prop) ?_
    intro _ _ _ hz
    revert y
    refine represents_ext (by fun_prop) (by fun_prop) ?_
    intro _ _ _ hy
    revert x
    refine represents_ext (by fun_prop) (by fun_prop) ?_
    intro _ _ _ hx
    exact ((hz.compGen hy).compGen hx).eq ((hz.compGen (hy.compGen hx)).pre .braid)
      (fun _ _ => Grassmann.mul_assoc ..)

def realization (X : SimplexOp ⥤ DG.DGCat) : DGCat :=
  (structureOf X).dgCat

lemma ident_realization (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) :
    ident (realization X) a = one X a :=
  (structureOf X).ident_dgCat

lemma mul_realization (y : GrassmannHom (realization X) b c)
    (x : GrassmannHom (realization X) a b) :
    y ⋄ₛ x = compGen y x :=
  (structureOf X).mul_dgCat y x

def entryRealization (X : SimplexOp ⥤ DG.DGCat) : X.obj root ⟶ realization X :=
  byHom (fun a => a) (entryHom X)
    (fun a => (ident_realization X a).symm)
    (fun y x => by
      rewrite [mul_realization]
      have h := (represents_entry X y).compGen (represents_entry X x)
      exact (represents_entry X (y ⋄ₛ x)).eq (h.pre .unitIncl) (fun i _ => via_mul _ y x))

def mapGenAt (f : X ⟶ Y) (i : SimplexOp)
    (x : GrassmannHom (X.obj i) ((vertexSection X a).obj i) ((vertexSection X b).obj i)) :
    GrassmannHom (Y.obj i)
      ((vertexSection Y (atRoot f a)).obj i) ((vertexSection Y (atRoot f b)).obj i) :=
  Grassmann.rename (via (f.app i) x) (atRoot_vertexSection ..) (atRoot_vertexSection ..)

def mapHom (f : X ⟶ Y) (a b : VertexObj X) :
    hom X a b ⟶ hom Y (atRoot f a) (atRoot f b) :=
  realize.map (mapDiagram f a b)

def mapGen (f : X ⟶ Y) (x : Arr X a b) :
    Arr Y (atRoot f a) (atRoot f b) :=
  map (mapHom f a b) x

@[fun_prop] lemma evenLinear_mapGen (f : X ⟶ Y) :
    EvenLinear (fun x : Arr X a b => mapGen f x) := evenLinear_map _

lemma Represents.mapGen (f : X ⟶ Y)
    {x : Arr X a b} {h : FieldAt S X a b}
    (hx : Represents S x h) :
    Represents S (SimplicialDGCat.mapGen f x) (fun i p => mapGenAt f i (h i p)) :=
  (hx.post (mapDiagram f a b)).congr
    (fun i _ => map_on (f.app i) (atRoot_vertexSection ..) (atRoot_vertexSection ..) _)

lemma mapGen_one (f : X ⟶ Y) (a : VertexObj X) :
    mapGen f (one X a) = one Y (atRoot f a) :=
  ((represents_one X a).mapGen f).eq (represents_one ..) (by
    intros
    rw [mapGenAt, via_ident, rename_ident])

lemma mapGen_compGen (f : X ⟶ Y) (y : Arr X b c) (x : Arr X a b) :
    mapGen f (compGen y x) = compGen (mapGen f y) (mapGen f x) := by
  revert y
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hy
  revert x
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hx
  refine ((hy.compGen hx).mapGen f).eq ((hy.mapGen f).compGen (hx.mapGen f)) ?_
  intro i p
  dsimp only
  unfold mapGenAt
  rw [via_mul]
  exact rename_mul ..

def realizationMap (f : X ⟶ Y) : realization X ⟶ realization Y :=
  byHom (atRoot f) (mapHom f)
    (fun a => by
      rewrite [ident_realization, ident_realization]
      exact mapGen_one f a)
    (fun y x => by
      rewrite [mul_realization, mul_realization]
      exact mapGen_compGen f y x)

abbrev ArrowLabels (S : WeightedDomain) (X : SimplexOp ⥤ DG.DGCat) :=
  ∀ i, S.Cell i → GrassmannArrow (X.obj i)

def RepresentsArrow (S : WeightedDomain) (x : GrassmannArrow (realization X))
    (φ : ArrowLabels S X) :
    Prop :=
  ∃ g : FieldAt S X x.src x.tgt,
    Represents S x.val g ∧ ∀ i p, φ i p = GrassmannArrow.mk _ _ (g i p)

lemma Represents.representsArrow {x : Arr X a b} {g : FieldAt S X a b}
    (hx : Represents S x g) :
    RepresentsArrow S ⟨a, b, x⟩ (fun i p => GrassmannArrow.mk _ _ (g i p)) :=
  ⟨g, hx, fun _ _ => rfl⟩

namespace RepresentsArrow

variable {x y : GrassmannArrow (realization X)} {φ ψ : ArrowLabels S X}

lemma eq (hx : RepresentsArrow S x φ) (hy : RepresentsArrow S y ψ)
    (H : ∀ i p, φ i p = ψ i p) :
    x = y := by
  obtain ⟨a, b, x⟩ := x
  obtain ⟨a', b', y⟩ := y
  obtain ⟨g, gx, hg⟩ := hx
  obtain ⟨k, ky, hk⟩ := hy
  have e (i p) := (hg i p).symm.trans ((H i p).trans (hk i p))
  obtain ⟨p⟩ := S.nonempty
  obtain ⟨ha, hb, -⟩ := GrassmannArrow.mk.inj (e root p)
  rw [vertexSection_root, vertexSection_root] at ha hb
  dsimp only at ha hb
  subst ha hb
  exact congrArg (GrassmannArrow.mk a b) (gx.eq ky (fun i p => GrassmannArrow.val_ext (e i p)))

lemma pre (hx : RepresentsArrow S x φ) (r : WeightedDomain.WeightMap T S) :
    RepresentsArrow T x (fun i p => φ i (r.cell i p)) :=
  let ⟨_, gx, hg⟩ := hx; ⟨_, gx.pre r, fun _ _ => hg _ _⟩

lemma via (hx : RepresentsArrow S x φ) (f : X ⟶ Y) :
    RepresentsArrow S (GrassmannArrow.map (realizationMap f) x)
      (fun i p => GrassmannArrow.map (f.app i) (φ i p)) := by
  obtain ⟨_, gx, hg⟩ := hx
  refine ⟨_, gx.mapGen f, ?_⟩
  intro i p
  dsimp only
  rw [hg]
  exact (grassmannArrow_rename _ (atRoot_vertexSection ..) (atRoot_vertexSection ..)).symm

end RepresentsArrow

lemma representsArrow_entry (X : SimplexOp ⥤ DG.DGCat) (x : GrassmannArrow (X.obj root)) :
    RepresentsArrow .unitDomain (GrassmannArrow.map (entryRealization X) x)
      (fun i _ => GrassmannArrow.map (X.map (path i)) x) :=
  (represents_entry X x.val).representsArrow

lemma representsArrow_ident (X : SimplexOp ⥤ DG.DGCat) (a : VertexObj X) :
    RepresentsArrow .unitDomain (GrassmannArrow.ident (realization X) a)
      (fun i _ => GrassmannArrow.ident (X.obj i) ((vertexSection X a).obj i)) := by
  unfold GrassmannArrow.ident
  rewrite [ident_realization]
  exact (represents_one X a).representsArrow

structure GeneratingFamily (A : DG.DGCat) where
  good : ∀ {a b : A.Obj}, GrassmannHom A a b → Prop
  nonempty {a b : A.Obj} : ∃ x : GrassmannHom A a b, good x
  samples {a b : A.Obj} : Determining (fun x : {x : GrassmannHom A a b // good x} => x.val)

namespace GeneratingFamily
variable {A B : DG.DGCat}

def sees (R : GeneratingFamily A) (x : GrassmannArrow A) : Prop := R.good x.val

lemma ext (R : GeneratingFamily A) {f g : A ⟶ B}
    (h : ∀ x, R.sees x → GrassmannArrow.map f x = GrassmannArrow.map g x) :
    f = g := by
  apply GrassmannArrow.hom_ext
  intro x
  have : Nonempty {y : GrassmannHom A x.src x.tgt // R.good y} :=
    let ⟨y, hy⟩ := R.nonempty; ⟨⟨y, hy⟩⟩
  exact GrassmannArrow.determining_ext R.samples (evenLinear_via f) (evenLinear_via g)
    (fun y => h ⟨_, _, y.val⟩ y.property) x.val

def pair (R : GeneratingFamily A) (T : GeneratingFamily B) : GeneratingFamily (A ⊗ B) where
  good {p q} z := ∃ x : GrassmannHom A p.1 q.1, ∃ y : GrassmannHom B p.2 q.2,
    R.good x ∧ T.good y ∧ tensorHom x y = z
  nonempty :=
    let ⟨x, hx⟩ := R.nonempty
    let ⟨y, hy⟩ := T.nonempty
    ⟨_, x, y, hx, hy, rfl⟩
  samples hf hg h := by
    refine tensorHom_ext hf hg ?_
    intro x y
    revert x
    refine R.samples (hf.comp (evenLinear_tensorHom_left _))
      (hg.comp (evenLinear_tensorHom_left _)) ?_
    intro x
    dsimp only [Function.comp_apply]
    revert y
    exact T.samples (hf.comp (evenLinear_tensorHom_right _))
      (hg.comp (evenLinear_tensorHom_right _))
      (fun y => h ⟨_, _, _, x.property, y.property, rfl⟩)

lemma split {R : GeneratingFamily A} {T : GeneratingFamily B} {z : GrassmannArrow (A ⊗ B)}
    (hz : (R.pair T).sees z) :
    ∃ x y, R.sees x ∧ T.sees y ∧ GrassmannArrow.tensor x y = z :=
  let ⟨x, y, hx, hy, e⟩ := hz
  ⟨⟨_, _, x⟩, ⟨_, _, y⟩, hx, hy, congrArg (GrassmannArrow.mk z.src z.tgt) e⟩

end GeneratingFamily

def generatingFamilyRealization (X : SimplexOp ⥤ DG.DGCat) : GeneratingFamily (realization X) where
  good x := RepresentableGen x
  nonempty := ⟨_, representableGen_generator _ (i:=⦋0⦌) 0 0⟩
  samples := representableGen_samples

lemma representsArrow_of {x : GrassmannArrow (realization X)}
    (h : (generatingFamilyRealization X).sees x) :
    ∃ S φ, RepresentsArrow S x φ :=
  let ⟨_, _, hx⟩ := h; ⟨_, _, hx.representsArrow⟩

lemma ext {B : DG.DGCat} {f g : realization X ⟶ B}
    (h : ∀ S x φ, RepresentsArrow S x φ → GrassmannArrow.map f x = GrassmannArrow.map g x) :
    f = g :=
  (generatingFamilyRealization X).ext fun _ hx =>
    let ⟨_, _, a⟩ := representsArrow_of hx
    h _ _ _ a

/-- Simplicial totalization. -/
def total : (SimplexOp ⥤ DG.DGCat) ⥤ DG.DGCat where
  obj := realization
  map := realizationMap
  map_id X := SimplicialDGCat.ext fun _ _ _ hx => by
    rw [GrassmannArrow.map_id]
    exact (hx.via (𝟙 X)).eq hx (fun _ _ => GrassmannArrow.map_id _)
  map_comp f g := SimplicialDGCat.ext fun _ _ _ hx => by
    rw [GrassmannArrow.map_comp]
    exact (hx.via (f ≫ g)).eq ((hx.via f).via g)
      (fun _ _ => GrassmannArrow.map_comp ..)

abbrev vertex (C : Type*) [Category C] :=
  (evaluation SimplexOp C).obj root

/-- Inclusion at vertex zero. -/
def entry : vertex DG.DGCat ⟶ total where
  app := entryRealization
  naturality X Y f := GrassmannArrow.hom_ext fun x => by
    rw [GrassmannArrow.map_comp, GrassmannArrow.map_comp]
    refine (representsArrow_entry Y (GrassmannArrow.map (f.app root) x)).eq
      ((representsArrow_entry X x).via f) ?_
    intro i _
    rw [← GrassmannArrow.map_comp, ← GrassmannArrow.map_comp, f.naturality]

end

end OAI.CategoryTheory.DG.SimplicialDGCat

/-! Symmetric lax structure on simplicial totalization. Monoidal vertex inclusion. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open Functor.LaxMonoidal (μ)

variable {X Y Z X' Y' : SimplexOp ⥤ DG.DGCat} {S T : WeightedDomain}
variable {a b c : VertexObj X} {a' b' c' : VertexObj Y}

def tensorGenHom (X Y : SimplexOp ⥤ DG.DGCat) (p q : VertexObj (X ⊗ Y)) :
    hom X p.1 q.1 ⊗ hom Y p.2 q.2 ⟶ hom (X ⊗ Y) p q :=
  μ realize _ _ ≫ realize.map (pairIso X Y p q).hom

def tensorGen (x : Arr X a b) (y : Arr Y a' b') :
    Arr (X ⊗ Y) (a, a') (b, b') :=
  map (tensorGenHom X Y (a, a') (b, b')) (pair x y)

@[fun_prop] lemma evenLinear_tensorGen_right (x : Arr X a b) :
    EvenLinear (fun y : Arr Y a' b' => tensorGen x y) := by unfold tensorGen; fun_prop

@[fun_prop] lemma evenLinear_tensorGen_left (y : Arr Y a' b') :
    EvenLinear (fun x : Arr X a b => tensorGen x y) := by unfold tensorGen; fun_prop

lemma Represents.tensorGen {x : Arr X a b} {y : Arr Y a' b'}
    {g : FieldAt S X a b} {h : FieldAt T Y a' b'}
    (hx : Represents S x g) (hy : Represents T y h) :
    Represents (S.tensorDomain T) (SimplicialDGCat.tensorGen x y)
      (fun i p => tensorHom (g i p.1) (h i p.2)) := by
  rw [SimplicialDGCat.tensorGen, tensorGenHom, map_comp, map_μ]
  exact ((hx.both hy).post (pairIso X Y (a, a') (b, b')).hom).congr
    (fun _ _ => Grassmann.map_id _)

lemma tensorGen_one :
    tensorGen (one X a) (one Y a') = one (X ⊗ Y) (a, a') :=
  (((represents_one ..).tensorGen (represents_one ..)).pre .unitIncl).eq
    (represents_one ..) (fun _ _ => ident_tensorHom.symm)

lemma tensorGen_compGen (x : Arr X a b) (y : Arr X b c)
    (x' : Arr Y a' b') (y' : Arr Y b' c') :
    tensorGen (compGen y x) (compGen y' x') = compGen (tensorGen y y') (tensorGen x x') := by
  revert x
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hx
  revert x'
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hx'
  revert y
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hy
  revert y'
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hy'
  exact ((hy.compGen hx).tensorGen (hy'.compGen hx')).eq
    (((hy.tensorGen hy').compGen (hx.tensorGen hx')).pre .square)
    (fun _ _ => (mul_tensorHom ..).symm)

def tensorComparisonHom (X Y : SimplexOp ⥤ DG.DGCat) (p q : VertexObj (X ⊗ Y)) :
    (realization X ⊗ realization Y).homComplex p q ⟶ (realization (X ⊗ Y)).homComplex p q :=
  tensorGenHom X Y p q

lemma tensorComparisonHom_ident (X Y : SimplexOp ⥤ DG.DGCat) (p : VertexObj (X ⊗ Y)) :
    map (tensorComparisonHom X Y p p) (ident (realization X ⊗ realization Y) p) =
      ident (realization (X ⊗ Y)) p := by
  obtain ⟨a, a'⟩ := p
  rewrite [ident_tensorHom, ident_realization, ident_realization, ident_realization]
  exact tensorGen_one

lemma tensorComparisonHom_mul {p q r : VertexObj (X ⊗ Y)}
    (y : GrassmannHom (realization X ⊗ realization Y) q r) (x : GrassmannHom (realization X ⊗
          realization Y) p q) :
    map (tensorComparisonHom X Y _ _) (y ⋄ₛ x) =
      map (tensorComparisonHom X Y _ _) y ⋄ₛ map (tensorComparisonHom X Y _ _) x := by
  revert y
  refine tensorHom_ext (by fun_prop) (by fun_prop) ?_
  intro y y'
  revert x
  refine tensorHom_ext (by fun_prop) (by fun_prop) ?_
  intro x x'
  rewrite [mul_tensorHom, mul_realization, mul_realization, mul_realization]
  exact tensorGen_compGen x y x' y'

def tensorComparison (X Y : SimplexOp ⥤ DG.DGCat) :
    realization X ⊗ realization Y ⟶ realization (X ⊗ Y) :=
  byHom (fun p => p) (tensorComparisonHom X Y) (tensorComparisonHom_ident X Y)
    tensorComparisonHom_mul

lemma RepresentsArrow.both {x : GrassmannArrow (realization X)} {y : GrassmannArrow (realization Y)}
    {φ : ArrowLabels S X} {ψ : ArrowLabels T Y}
    (hx : RepresentsArrow S x φ) (hy : RepresentsArrow T y ψ) :
    RepresentsArrow (S.tensorDomain T) (GrassmannArrow.map (tensorComparison X Y)
        (GrassmannArrow.tensor x y))
      (fun i p => GrassmannArrow.tensor (φ i p.1) (ψ i p.2)) :=
  let ⟨_, gx, hg⟩ := hx
  let ⟨_, ky, hk⟩ := hy
  ⟨_, gx.tensorGen ky, fun i p => congrArg₂ GrassmannArrow.tensor (hg i p.1) (hk i p.2)⟩

lemma tensor_ext {B : DG.DGCat} {f g : realization X ⊗ realization Y ⟶ B}
    (h : ∀ S T x y φ ψ, RepresentsArrow S x φ → RepresentsArrow T y ψ →
      GrassmannArrow.map f (GrassmannArrow.tensor x y) = GrassmannArrow.map g (GrassmannArrow.tensor x y)) :
    f = g := by
  refine ((generatingFamilyRealization X).pair (generatingFamilyRealization Y)).ext ?_
  intro z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := GeneratingFamily.split hz
  obtain ⟨_, _, a⟩ := representsArrow_of hx
  obtain ⟨_, _, b⟩ := representsArrow_of hy
  exact h _ _ x y _ _ a b

lemma tensorComparison_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (realizationMap f ⊗ₘ realizationMap g) ≫ tensorComparison X' Y' =
      tensorComparison X Y ≫ realizationMap (f ⊗ₘ g) := by
  refine tensor_ext ?_
  intro S T x y _ _ hx hy
  rewrite [GrassmannArrow.map_comp, GrassmannArrow.map_comp, GrassmannArrow.map_tensorHom]
  exact ((hx.via f).both (hy.via g)).eq
    ((hx.both hy).via (f ⊗ₘ g))
    (fun i p => (GrassmannArrow.map_tensorHom (f.app i) (g.app i) _ _).symm)

lemma tensorComparison_braid (X Y : SimplexOp ⥤ DG.DGCat) :
    tensorComparison X Y ≫ realizationMap (β_ X Y).hom =
      (β_ (realization X) (realization Y)).hom ≫ tensorComparison Y X := by
  refine tensor_ext ?_
  intro _ _ _ _ _ _ hx hy
  rewrite [GrassmannArrow.map_comp, GrassmannArrow.map_comp, GrassmannArrow.map_braiding]
  exact ((hx.both hy).via (β_ X Y).hom).eq
    ((hy.both hx).pre .swap) (fun _ _ => GrassmannArrow.map_braiding ..)

lemma tensorComparison_assoc (X Y Z : SimplexOp ⥤ DG.DGCat) :
    (tensorComparison X Y ⊗ₘ 𝟙 (realization Z)) ≫ tensorComparison (X ⊗ Y) Z ≫
      realizationMap (α_ X Y Z).hom =
      (α_ (realization X) (realization Y) (realization Z)).hom ≫ (𝟙 _ ⊗ₘ tensorComparison Y Z) ≫
        tensorComparison X (Y ⊗ Z) := by
  refine (((generatingFamilyRealization X).pair (generatingFamilyRealization Y)).pair
      (generatingFamilyRealization Z)).ext ?_
  intro w hw
  obtain ⟨v, z, hv, hz, rfl⟩ := GeneratingFamily.split hw
  obtain ⟨x, y, hx, hy, rfl⟩ := GeneratingFamily.split hv
  obtain ⟨_, _, a⟩ := representsArrow_of hx
  obtain ⟨_, _, b⟩ := representsArrow_of hy
  obtain ⟨_, _, d⟩ := representsArrow_of hz
  simp only [GrassmannArrow.map_comp, GrassmannArrow.map_tensorHom, GrassmannArrow.map_id,
      GrassmannArrow.map_associator]
  exact (((a.both b).both d).via (α_ X Y Z).hom).eq
    ((a.both (b.both d)).pre .braid) (fun _ _ => GrassmannArrow.map_associator ..)

def unitMap : 𝟙_ DG.DGCat ⟶ realization (𝟙_ (SimplexOp ⥤ DG.DGCat)) := entryRealization (𝟙_ _)

lemma tensorComparison_left (X : SimplexOp ⥤ DG.DGCat) :
    (λ_ (realization X)).hom =
      (unitMap ⊗ₘ 𝟙 (realization X)) ≫ tensorComparison (𝟙_ _) X ≫ realizationMap (λ_ X).hom := by
  rewrite [← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
  refine SimplicialDGCat.ext ?_
  intro S x φ hx
  simp only [GrassmannArrow.map_id, GrassmannArrow.map_comp, GrassmannArrow.map_leftUnitor_inv,
      GrassmannArrow.map_tensorHom, GrassmannArrow.map_ident]
  exact hx.eq
    ((((representsArrow_ident (𝟙_ _) ()).both hx).via (λ_ X).hom).pre .unitIncl)
    (fun _ _ => (GrassmannArrow.map_leftUnitor _).symm)

lemma tensorComparison_right (X : SimplexOp ⥤ DG.DGCat) :
    (ρ_ (realization X)).hom =
      (𝟙 (realization X) ⊗ₘ unitMap) ≫ tensorComparison X (𝟙_ _) ≫ realizationMap (ρ_ X).hom := by
  rewrite [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
  refine SimplicialDGCat.ext ?_
  intro S x φ hx
  simp only [GrassmannArrow.map_id, GrassmannArrow.map_comp, GrassmannArrow.map_rightUnitor_inv,
      GrassmannArrow.map_tensorHom, GrassmannArrow.map_ident]
  exact hx.eq
    (((hx.both (representsArrow_ident (𝟙_ _) ())).via (ρ_ X).hom).pre .rightUnitIncl)
    (fun _ _ => (GrassmannArrow.map_rightUnitor _).symm)

instance : total.LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom
    unitMap tensorComparison tensorComparison_natural tensorComparison_assoc tensorComparison_left tensorComparison_right
  braided := tensorComparison_braid

lemma tensorComparison_entry (X Y : SimplexOp ⥤ DG.DGCat) :
    entryRealization (X ⊗ Y) = (entryRealization X ⊗ₘ entryRealization Y) ≫
      tensorComparison X Y := by
  refine GrassmannArrow.tensor_ext ?_
  intro x y
  rewrite [GrassmannArrow.map_comp, GrassmannArrow.map_tensorHom]
  exact (representsArrow_entry (X ⊗ Y) (GrassmannArrow.tensor x y)).eq
    (((representsArrow_entry X x).both (representsArrow_entry Y y)).pre .unitIncl)
    (fun i _ => GrassmannArrow.map_tensorHom (X.map (path i)) (Y.map (path i)) x y)

instance : NatTrans.IsMonoidal entry where
  unit := id_comp _
  tensor X Y := (id_comp _).trans (tensorComparison_entry X Y)

lemma total_μ (X Y : SimplexOp ⥤ DG.DGCat) :
    μ total X Y = tensorComparison X Y := rfl

end

end OAI.CategoryTheory.DG.SimplicialDGCat
