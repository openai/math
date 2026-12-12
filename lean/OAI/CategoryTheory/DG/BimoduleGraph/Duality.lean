import OAI.CategoryTheory.DG.BimoduleGraph.Pairing
import OAI.Geometry.Skein.CompositionEnhancement

/-!
Coevaluations compatible with horizontal composition induce duality maps that reverse the order of
composition.
-/

/-! ## Vertical mating -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

section Helpers

variable {X Y Z S T : MarkedDG} {I : Type}

section Chip

universe v w
variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

variable {B : I → C} {U V W P R : C}

private lemma var_iso (D : IndexedTensor B) (i : I) : IsIso (D.var i).map :=
  inferInstanceAs (IsIso (D.singletonIso i).hom)

private lemma pair_iso (D : IndexedTensor B) {a : SupportedMap D.diagram U}
    {b : SupportedMap D.diagram V}
    {d : Disjoint a.support b.support} (ha : IsIso a.map) (hb : IsIso b.map) :
    IsIso (a.pair b d).map := by
  have := D.strong (show DisjointUnion (a.support ∪ b.support) _ _ from ⟨d, rfl⟩)
  dsimp only [SupportedMap.pair, SupportedMap.pairAt]
  infer_instance

private lemma ext_labels {D : IndexedTensor B} (a : SupportedMap D.diagram U) (i : IsIso a.map)
    {f g : U ⟶ V}
    (h : ∀ (F : LaxLabels.{v} C) (x : F.Input D.diagram), F.map f (a.eval x) = F.map g (a.eval x)) :
    f = g := by
  apply (cancel_epi a.map).mp
  apply SubsetDiagram.ext_eval
  intro F x
  rw [LaxLabels.map_comp, LaxLabels.map_comp]
  exact h F x

lemma ext_pair {f g : U ⊗ V ⟶ R}
    (h : ∀ (F : LaxLabels.{v} C) x y, F.map f (F.pair x y) = F.map g (F.pair x y)) :
    f = g := by
  let D := IndexedTensor.choose ![U, V]
  refine ext_labels ((D.var 0).pair (D.var 1) (by simp))
    (pair_iso D (var_iso D _) (var_iso D _)) ?_
  intro F x
  rw [SupportedMap.pair_eval]
  exact h ..

lemma ext_pair_pair {f g : (U ⊗ V) ⊗ (W ⊗ P) ⟶ R}
    (h : ∀ (F : LaxLabels.{v} C) x y z w,
      F.map f (F.pair (F.pair x y) (F.pair z w)) =
        F.map g (F.pair (F.pair x y) (F.pair z w))) :
    f = g := by
  let D := IndexedTensor.choose ![U, V, W, P]
  refine ext_labels (((D.var 0).pair (D.var 1) (by simp)).pair
    ((D.var 2).pair (D.var 3) (by simp)) (by simp))
    (pair_iso D (pair_iso D (var_iso D _) (var_iso D _))
      (pair_iso D (var_iso D _) (var_iso D _))) ?_
  intro F x
  rw [SupportedMap.pair_eval, SupportedMap.pair_eval, SupportedMap.pair_eval]
  exact h ..

end Chip

lemma factorL_map (y : Y.Obj) {i j} (a : X.dg.cohomHom i j) :
    (factorL X y).map a = pair a (Y.dg.one y) := by
  suffices e :
      (factorL X y).cohomology = CohomologyCat.factorL X.cohomologyObj
        (Y := Y.cohomologyObj) y from by
    apply ArrowMonoid.tag_inj
    exact (congrArg (fun f => ArrowMonoid.tag (f.map a)) e).trans
      (congrArg ArrowMonoid.tag (CohomologyCat.factorL_map ..))
  have h :=
    Geometry.Skein.DiskEnhancement.DGModel.over_slotL
      (Geometry.Skein.DiskEnhancement.DGModel.canonical X.cohomologyObj)
      (Geometry.Skein.DiskEnhancement.DGModel.canonical Y.cohomologyObj) y
  change (factorL X y).cohomology ≫ (𝟙 X.cohomologyObj ⊗ₘ 𝟙 Y.cohomologyObj) = 𝟙 _ ≫ _ at h
  rw [id_tensorHom_id, id_comp] at h
  exact (comp_id _).symm.trans h

lemma factorR_map (x : X.Obj) {i j} (b : Y.dg.cohomHom i j) :
    (factorR x Y).map b = pair (X.dg.one x) b := by
  suffices e :
      (factorR x Y).cohomology = CohomologyCat.factorR (X := X.cohomologyObj) x
        Y.cohomologyObj from by
    apply ArrowMonoid.tag_inj
    exact (congrArg (fun f => ArrowMonoid.tag (f.map b)) e).trans
      (congrArg ArrowMonoid.tag (CohomologyCat.factorR_map ..))
  have h :=
    Geometry.Skein.DiskEnhancement.DGModel.over_slotR
      (Geometry.Skein.DiskEnhancement.DGModel.canonical X.cohomologyObj)
      (Geometry.Skein.DiskEnhancement.DGModel.canonical Y.cohomologyObj) x
  change (factorR x Y).cohomology ≫ (𝟙 X.cohomologyObj ⊗ₘ 𝟙 Y.cohomologyObj) = 𝟙 _ ≫ _ at h
  rw [id_tensorHom_id, id_comp] at h
  exact (comp_id _).symm.trans h

section Slide
open ArrowUnit

/-- Named comparison realizing specific arrows. -/
def ComparesBy (f g : X ⟶ Y) (t : ∀ i, Y.dg.cohomHom (f.obj i) (g.obj i)) : Prop :=
  ∃ p, Comparison f g p ∧ ∀ i, (p i : ArrowMonoid Y.dg) = ArrowMonoid.tag (t i)

variable {f g : X ⟶ Y} {t : ∀ i, Y.dg.cohomHom (f.obj i) (g.obj i)}

lemma ComparesBy.refl (f : X ⟶ Y) :
    ComparesBy f f (fun i => Y.dg.one (f.obj i)) :=
  ⟨_, .refl f, fun _ => one_val ..⟩

lemma forward (v : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g.obj i))
    (p : Comparison f g (fun i => ofIso (v i))) :
    ComparesBy f g (fun i => (v i).val) :=
  ⟨_, p, fun _ => val_ofIso _⟩

lemma backward (v : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g.obj i))
    (p : Comparison f g (fun i => ofIso (v i))) :
    ComparesBy g f (fun i => (v i).inv) :=
  forward (fun i => (v i).symm) (p.symm.congr fun _ => (ofIso_symm _).symm)

lemma ComparesBy.pre (v : ComparesBy f g t) (e : S ⟶ X) :
    ComparesBy (e ≫ f) (e ≫ g) (fun i => t (e.obj i)) := by
  obtain ⟨_, p, hp⟩ := v
  exact ⟨_, p.pre e, fun _ => hp _⟩

lemma ComparesBy.post (v : ComparesBy f g t) (e : Y ⟶ Z) :
    ComparesBy (f ≫ e) (g ≫ e) (fun i => e.map (t i)) := by
  obtain ⟨_, p, hp⟩ := v
  exact ⟨_, p.post e, fun _ => arrowUnit_val e (hp _)⟩

lemma ComparesBy.pair {r s : S ⟶ T} {a : ∀ i, T.dg.cohomHom (r.obj i) (s.obj i)}
    (v : ComparesBy f g t) (w : ComparesBy r s a) :
    ComparesBy (f ⊗ₘ r) (g ⊗ₘ s) (fun i => pair (t i.1) (a i.2)) := by
  obtain ⟨_, p, hp⟩ := v
  obtain ⟨_, q, hq⟩ := w
  exact ⟨_, p.tensor q, fun _ => tensorUnitCode_val (p.representsIso _) (q.representsIso _) (hp _)
      (hq _)⟩

lemma ComparesBy.slide (v : ComparesBy f g t)
    (j : I → X.Obj)
    {z : Y.Obj} (b : ∀ i, Y.dg.cohomHom z (f.obj (j i)))
    {m : DGModule X.dgCat} {x : I → FiberClass m}
    (e : ∀ i, (x i).obj = j i)
    (h : RelatesClasses f x (fun i => ofMorphism (Z := Y) (b i))) :
    RelatesClasses g x (fun i => ofMorphism (Z := Y) (t (j i) ⋄ b i)) := by
  obtain rfl : j = (fun i => (x i).obj) := (funext e).symm
  obtain ⟨_, p, hp⟩ := v
  have E (i) : (p.representsIso i).iso.val = t i := by
    apply ArrowMonoid.tag_inj
    rw [← val_ofIso, RepresentsIso.arrowUnit_iso, hp]
  have h' := comparison p (corepresentable (A := Y.dgCat) z) x b h
  simp_rw [E] at h'
  exact h'

end Slide

lemma RelatesClasses.target {f : X ⟶ Y} {m : DGModule X.dgCat} {n : DGModule Y.dgCat}
    {x : I → FiberClass m} {y z : I → FiberClass n}
    (h : RelatesClasses f x y) (e : ∀ i, y i = z i) :
    RelatesClasses f x z := funext e ▸ h

lemma RelatesClasses.tensorClass_tensorHom {f : X ⟶ S} {g : Y ⟶ T}
    {m : DGModule X.dgCat} {n : DGModule Y.dgCat} {p : DGModule S.dgCat} {q : DGModule T.dgCat}
    {x : I → FiberClass m} {y : I → FiberClass n} {u : I → FiberClass p} {v : I → FiberClass q}
    (a : RelatesClasses f x u) (b : RelatesClasses g y v) :
    RelatesClasses (f ⊗ₘ g) (fun i => BimoduleGraph.tensorClass X Y (x i) (y i))
      (fun i => BimoduleGraph.tensorClass S T (u i) (v i)) :=
  a.pair b

private lemma shuffle {U V W A B C : Cochain} (p : BigradedDG.Pairing U V W)
    (q : BigradedDG.Pairing A B C)
    (a : Morita.Cohomology U) {b : Morita.Cohomology A} {d : ℤ} (hb : Morita.Homogeneous (0, d) b)
      (x : Morita.Cohomology V) (y : Morita.Cohomology B) :
    (Tensor.pair p q).H.e (Morita.crossProduct a b) (Morita.crossProduct x y) =
      Morita.crossProduct (p.H.e a x) (q.H.e b y) := by
  induction x using V.coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    rw [Morita.Kunneth.shuffle p q a hb hx]
    simp [koszulSign]

variable {m : DGModule X.dgCat} {y z : Y.Obj}

lemma act_one {i} (x : fiber m i) : act (m := m) (X.dg.one i) x = x :=
  Morita.one_leftAction (P := column m) (j := ()) x

lemma act_identityClass (b : Y.dg.cohomHom y z) :
    act (m := corepresentable (A := Y.dgCat) y) b (Y.dg.one y) = b := Morita.cohomComp_id b

lemma act_tensorClass (x : FiberClass m) (b : Y.dg.cohomHom y z) {d : ℤ}
    (hb : Morita.Homogeneous (0, d) b) :
    (BimoduleGraph.tensorClass X Y x (identityClass (A := Y.dgCat) y)).act
      (pair (X.dg.one x.obj) b) =
      BimoduleGraph.tensorClass X Y x (ofMorphism (Z := Y) b) := by
  have e :
      act (m := externalProduct X Y m (corepresentable (A := Y.dgCat) y)) (pair (X.dg.one x.obj) b)
      (BimoduleGraph.tensorClass X Y x (identityClass (A := Y.dgCat) y)).val =
      MarkedDG.tensorClass (act (m := m) (X.dg.one x.obj) x.val)
        (act (m := corepresentable (A := Y.dgCat) y) b (Y.dg.one y)) :=
    shuffle (m.act x.obj x.obj) (Y.dg.compPair y y z) (X.dg.one x.obj) hb x.val (Y.dg.one y)
  rw [act_one, act_identityClass] at e
  exact congrArg (@FiberClass.mk _ (externalProduct X Y m (corepresentable y)) (x.obj, z)) e

/-- From a germ over insertion of `y`, to all classes starting there. To avoid signs it suffices
here to use the quantum ones. -/
lemma relate_tensorClasses (f : X ⊗ Y ⟶ Z)
    (j : I → X.Obj) (x : I → FiberClass m) (hj : ∀ i, (x i).obj = j i)
    (s : Z.Obj) (a : ∀ i, Z.dg.cohomHom s (f.obj (j i, y)))
    (h : RelatesClasses (factorL X (Y := Y) y ≫ f) x (fun i => ofMorphism (Z := Z) (a i)))
    (k : I → Y.Obj) (b : ∀ i, Y.dg.cohomHom y (k i)) (d : ℤ) (hb : ∀ i, Morita.Homogeneous (0, d)
        (b i)) :
    RelatesClasses f (fun i => BimoduleGraph.tensorClass X Y (x i) (ofMorphism (Z := Y) (b i)))
      (fun i => ofMorphism (Z := Z) (f.map (pair (X.dg.one (j i)) (b i)) ⋄ a i)) := by
  obtain rfl : j = fun i => (x i).obj := (funext hj).symm
  unfold factorL at h
  rw [id_tensorHom] at h
  have l := relate_with_identity y f x _ h
  have t := extend f (corepresentable (A := Z.dgCat) s)
    (fun i => BimoduleGraph.tensorClass X Y (x i) (identityClass (A := Y.dgCat) y)) a l
    (fun i => ((x i).obj, k i))
    (fun i => pair (X.dg.one (x i).obj) (b i))
  simp_rw [act_tensorClass (X := X) (Y := Y) _ _ (hb _)] at t
  exact t

end Helpers

open LaxMonoidal

variable {N : Type*}

structure HorizontalComposition (N : Type*) where
  homCat (x y : N) : MarkedDG
  compose (x y z : N) : homCat x y ⊗ homCat y z ⟶ homCat x z
  unit (x : N) : (homCat x x).Obj

namespace HorizontalComposition

variable (C : HorizontalComposition N) {x y z : N}

abbrev oneMor (x y : N) := (C.homCat x y).Obj

abbrev hom (a b : C.oneMor x y) := (C.homCat x y).dg.cohomHom a b

abbrev compObj (a : C.oneMor x y) (b : C.oneMor y z) : C.oneMor x z :=
  (C.compose x y z).obj (a, b)

def horizontalComp {a a' : C.oneMor x y} {b b' : C.oneMor y z}
    (f : C.hom a a') (g : C.hom b b') : C.hom (C.compObj a b) (C.compObj a' b') :=
  (C.compose x y z).map (pair f g)

def one (a : C.oneMor x y) := (C.homCat x y).dg.one a

end HorizontalComposition

variable (C : HorizontalComposition N)

local notation "L" => C.oneMor
local infixl:66 " ;; " => C.compObj
local infixl:69 " &ᵥ " => C.horizontalComp

/-- Comparisons used. -/
structure CompositionConstraints where
  assoc {x y z w} (a : L x y) (b : L y z) (c : L z w) :
    Morita.CohomologyIso (C.homCat x w).dg (a ;; b ;; c) (a ;; (b ;; c))
  right {x y} (a : L x y) :
    Morita.CohomologyIso (C.homCat x y).dg (a ;; C.unit y) a
  assocComparison (x y z w) : Comparison
    ((C.compose x y z ⊗ₘ 𝟙 (C.homCat z w)) ≫ C.compose x z w)
    ((α_ _ _ _).hom ≫ (𝟙 (C.homCat x y) ⊗ₘ C.compose y z w) ≫ C.compose x y w)
    (fun i => ArrowUnit.ofIso (assoc i.1.1 i.1.2 i.2))
  rightComparison (x y) : Comparison
    (factorL (C.homCat x y) (Y := C.homCat y y) (C.unit y) ≫ C.compose x y y)
    (𝟙 _)
    (fun i => ArrowUnit.ofIso (right i))

variable {C} (W : CompositionConstraints C)

structure Duality where
  dualObj {x y} : L x y → L y x
  degree (x y : N) : ℤ
  degree_add (x y z : N) : degree x y + degree y z = degree x z
  coevaluation {x y} (a : L x y) : C.hom (C.unit x) (a ;; dualObj a)
  unit_degree {x y} (a : L x y) : Morita.Homogeneous (0, degree x y) (coevaluation a)
  universal {x y} (a : L x y) (b : L y x) :
    Bijective (fun g : C.hom (dualObj a) b => (C.one a &ᵥ g) ⋄ coevaluation a)

  dualObj_comp {x y z} (a : L x y) (b : L y z) :
    dualObj (a ;; b) = (dualObj b ;; dualObj a)
  unit_comp {x y z} (a : L x y) (b : L y z) :
    ArrowMonoid.tag (coevaluation (a ;; b)) = ArrowMonoid.tag
      ((W.assoc (a ;; b) (dualObj b) (dualObj a)).val ⋄
        (((W.assoc a b (dualObj b)).inv &ᵥ C.one (dualObj a)) ⋄
          ((C.one a &ᵥ coevaluation b &ᵥ C.one (dualObj a)) ⋄
            (((W.right a).inv &ᵥ C.one (dualObj a)) ⋄ coevaluation a))))

namespace Duality

variable {W} (p : Duality W) {x y z : N}

def pairing (x y) : BimoduleGraph.Pairing (C.homCat x y) (C.homCat y x) (C.homCat x x) where
  pairing := C.compose x y x
  baseObj := C.unit x
  dualObj := p.dualObj
  degree := p.degree x y
  coevaluation := p.coevaluation
  unit_degree := p.unit_degree
  universal := p.universal

def dualMap (x y) : C.homCat x y ⟶ opp.obj (C.homCat y x) :=
  (p.pairing x y).graph.hom

lemma dualMap_map {a b : L x y} (f : C.hom a b) (g : C.hom (p.dualObj b) (p.dualObj a))
    (h : (f &ᵥ C.one (p.dualObj a)) ⋄ p.coevaluation a = (C.one b &ᵥ g) ⋄ p.coevaluation b) :
    (p.dualMap x y).map f = Morita.opposite (C.homCat y x).dg g := by
  dsimp only [HorizontalComposition.one, HorizontalComposition.horizontalComp] at h
  unfold dualMap
  apply (p.pairing x y).mate
  dsimp only [pairing]
  exact h

end Duality

namespace HorizontalComposition
variable (C)

/-- Stack reversed parameters. -/
def reverseComp (x y z : N) : C.homCat y x ⊗ C.homCat z y ⟶ C.homCat z x :=
  (β_ _ _).hom ≫ C.compose z y x

/-- Place a loop between the two outer inputs. -/
def insertEndo (x y : N) :
    (C.homCat x y ⊗ C.homCat y x) ⊗ C.homCat y y ⟶ C.homCat x x :=
  (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
    (C.compose x y y ⊗ₘ 𝟙 _) ≫ C.compose x y x

lemma insertEndo_identityClass (x y : N) :
    factorL _ (Y := C.homCat y y) (C.unit y) ≫ C.insertEndo x y =
    ((factorL _ (Y := C.homCat y y) (C.unit y) ≫ C.compose x y y) ⊗ₘ 𝟙 _) ≫ C.compose x y x := by
  apply ext_pair; intros
  simp [insertEndo, map_factorL]

variable {x y z : N}

lemma insertEndo_factor (a : L x y) (d : L y x) :
    factorR (X := C.homCat x y ⊗ C.homCat y x) (a, d) _ ≫ C.insertEndo x y =
    (factorR (X := C.homCat x y) a _ ≫ C.compose x y y) ≫
      (factorL _ (Y := C.homCat y x) d ≫ C.compose x y x) := by
  apply Geometry.Skein.DiskEnhancement.laxLabels_ext; intros
  simp [insertEndo, map_factorL, map_factorR, labelOfObj_pair]

lemma insertEndo_map (a : L x y) (d : L y x) {s t : L y y} (f : C.hom s t) :
    (C.insertEndo x y).map
      (pair ((C.homCat x y ⊗ C.homCat y x).dg.one (a, d)) f) =
        (C.one a &ᵥ f &ᵥ C.one d) := by
  apply ArrowMonoid.tag_inj
  have h := congrArg (fun g => ArrowMonoid.tag (g.map f)) (C.insertEndo_factor a d)
  simp only [MarkedDG.comp_map, factorL_map, factorR_map] at h
  exact h

abbrev quadruple (x y z : N) : MarkedDG :=
  (C.homCat x y ⊗ C.homCat y x) ⊗ (C.homCat y z ⊗ C.homCat z y)

def perm (x y z : N) :
    C.quadruple x y z ⟶ ((C.homCat x y ⊗ C.homCat y z) ⊗ C.homCat z y) ⊗ C.homCat y x :=
  tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ (β_ _ _).hom) ≫ (α_ _ _ _).inv

def leftAssoc (x y z w : N) :
    (C.homCat x y ⊗ C.homCat y z) ⊗ C.homCat z w ⟶ C.homCat x w :=
  (C.compose x y z ⊗ₘ 𝟙 _) ≫ C.compose x z w

def rightAssoc (x y z w : N) :
    (C.homCat x y ⊗ C.homCat y z) ⊗ C.homCat z w ⟶ C.homCat x w :=
  (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ C.compose y z w) ≫ C.compose x y w

def composeLoop (x y z : N) (f : ((C.homCat x y ⊗ C.homCat y z) ⊗ C.homCat z y) ⟶ C.homCat x y) :
    C.quadruple x y z ⟶ C.homCat x x :=
  C.perm x y z ≫ ((f ⊗ₘ 𝟙 _) ≫ C.compose x y x)

def composeFirst (x y z : N) :
    C.quadruple x y z ⟶ (C.homCat x z ⊗ C.homCat z y) ⊗ C.homCat y x :=
  C.perm x y z ≫ ((C.compose x y z ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _)

lemma reassociate_in (x y z : N) :
    (𝟙 (C.homCat x y ⊗ C.homCat y x) ⊗ₘ C.compose y z y) ≫ C.insertEndo x y =
    C.composeLoop x y z (C.rightAssoc x y z y) := by
  apply ext_pair_pair; intros
  simp [insertEndo, composeLoop, rightAssoc, perm, tensorμ]

lemma reassociate_middle (x y z : N) :
    C.composeLoop x y z (C.leftAssoc x y z y) =
    C.composeFirst x y z ≫ C.leftAssoc x z y x := by
  apply ext_pair_pair; intros
  simp [composeLoop, leftAssoc, composeFirst, perm, tensorμ]

lemma reassociate_out (x y z : N) :
    C.composeFirst x y z ≫ C.rightAssoc x z y x =
    (tensorμ _ _ _ _ ≫ (C.compose x y z ⊗ₘ C.reverseComp x y z)) ≫ C.compose x z x := by
  apply ext_pair_pair; intros
  simp [composeFirst, rightAssoc, perm, tensorμ, HorizontalComposition.reverseComp]

end HorizontalComposition

namespace CompositionConstraints

lemma unit_comparison (x y : N) : ComparesBy
    ((𝟙 _ ⊗ₘ 𝟙 _) ≫ C.compose x y x)
    (((factorL _ (Y := C.homCat y y) (C.unit y) ≫ C.compose x y y) ⊗ₘ 𝟙 _) ≫ C.compose x y x)
    (fun i => (W.right i.1).inv &ᵥ C.one i.2) := by
  unfold HorizontalComposition.one HorizontalComposition.horizontalComp
  exact ((backward _ (W.rightComparison x y)).pair (.refl _)).post _

lemma composeLoop_comparison (x y z : N) : ComparesBy
    (C.composeLoop x y z (C.rightAssoc x y z y))
    (C.composeLoop x y z (C.leftAssoc x y z y))
    (fun i => (W.assoc i.1.1 i.2.1 i.2.2).inv &ᵥ C.one i.1.2) := by
  have b := backward _ (W.assocComparison x y z y)
  unfold HorizontalComposition.composeLoop HorizontalComposition.rightAssoc
    HorizontalComposition.leftAssoc HorizontalComposition.one HorizontalComposition.horizontalComp
  exact ((b.pair (.refl _)).post _).pre _

lemma composeFirst_comparison (x y z : N) : ComparesBy
    (C.composeFirst x y z ≫ C.leftAssoc x z y x)
    (C.composeFirst x y z ≫ C.rightAssoc x z y x)
    (fun i => (W.assoc (i.1.1 ;; i.2.1) i.2.2 i.1.2).val) := by
  unfold HorizontalComposition.leftAssoc HorizontalComposition.rightAssoc
    HorizontalComposition.compObj
  exact (forward _ (W.assocComparison x z y x)).pre _

end CompositionConstraints

namespace Duality

variable {W} (p : Duality W) {x y z : N}

def insertRightUnit (a : L x y) : C.hom (C.unit x) (a ;; C.unit y ;; p.dualObj a) :=
  ((W.right a).inv &ᵥ C.one (p.dualObj a)) ⋄ p.coevaluation a

lemma relates_insertRightUnit (x y) :
    RelatesClasses (factorL _ (Y := C.homCat y y) (C.unit y) ≫ C.insertEndo x y)
      (p.pairing x y).mark (fun a => ofMorphism (Z := C.homCat x x) (p.insertRightUnit a)) := by
  rewrite [C.insertEndo_identityClass]
  have h : RelatesClasses ((𝟙 _ ⊗ₘ 𝟙 _) ≫ C.compose x y x)
      (p.pairing x y).mark (fun a => ofMorphism (Z := C.homCat x x) (p.coevaluation a)) := by
    rw [id_tensorHom_id, id_comp]
    exact (p.pairing x y).relates_unit
  exact (W.unit_comparison x y).slide (fun a => (a, p.dualObj a)) p.coevaluation (fun _ => rfl) h

def unitTensor (a : L x y) (b : L y z) :=
  BimoduleGraph.tensorClass (C.homCat x y ⊗ C.homCat y x) (C.homCat y z ⊗ C.homCat z y)
    ((p.pairing x y).mark a) ((p.pairing y z).mark b)

def insertInnerUnit (a : L x y) (b : L y z) :
    C.hom (C.unit x) (a ;; (b ;; p.dualObj b) ;; p.dualObj a) :=
  (C.one a &ᵥ p.coevaluation b &ᵥ C.one (p.dualObj a)) ⋄ p.insertRightUnit a

variable {I : Type} (A : I → C.oneMor x y) (B : I → C.oneMor y z)

lemma relate_rightAssoc :
    RelatesClasses (C.composeLoop x y z (C.rightAssoc x y z y))
      (fun i => p.unitTensor (x := x) (y := y) (z := z) (A i) (B i))
      (fun i => ofMorphism (Z := C.homCat x x) (p.insertInnerUnit (x := x) (y := y) (z := z) (A i)
            (B i))) := by
  rewrite [← C.reassociate_in]
  have h₁ : RelatesClasses (C.compose y z y) (fun i => (p.pairing y z).mark (B i))
      (fun i => ofMorphism (Z := C.homCat y y) (p.coevaluation (B i))) :=
    (p.pairing y z).relates_unit.reindex B
  apply ((relatesClasses_refl (X := C.homCat x y ⊗ C.homCat y x)
    (fun i => (p.pairing x y).mark (A i))).tensorClass_tensorHom h₁).comp
  have h₂ := relate_tensorClasses (C.insertEndo x y) (y := C.unit y)
    (fun i => (A i, p.dualObj (A i))) (fun i => (p.pairing x y).mark (A i)) (fun _ => rfl)
    (C.unit x) (fun i => p.insertRightUnit (A i)) ((p.relates_insertRightUnit x y).reindex A)
    (fun i => B i ;; p.dualObj (B i)) (fun i => p.coevaluation (B i)) (p.degree y z) (fun i => p.unit_degree _)
  simp_rw [C.insertEndo_map] at h₂
  exact h₂

def reassocUnit (a : L x y) (b : L y z) :
    C.hom (C.unit x) (a ;; b ;; p.dualObj b ;; p.dualObj a) :=
  ((W.assoc a b (p.dualObj b)).inv &ᵥ C.one (p.dualObj a)) ⋄ p.insertInnerUnit a b

lemma relate_leftAssoc :
    RelatesClasses (C.composeFirst x y z ≫ C.leftAssoc x z y x)
      (fun i => p.unitTensor (x := x) (y := y) (z := z) (A i) (B i))
      (fun i => ofMorphism (Z := C.homCat x x) (p.reassocUnit (A i) (B i))) := by

  rewrite [← C.reassociate_middle]
  exact (W.composeLoop_comparison x y z).slide
    (fun i => ((A i, p.dualObj (A i)), (B i, p.dualObj (B i))))
    (fun i => p.insertInnerUnit (A i) (B i)) (fun _ => rfl) (p.relate_rightAssoc A B)

def compositeUnit (a : L x y) (b : L y z) :
    C.hom (C.unit x) ((a ;; b) ;; (p.dualObj b ;; p.dualObj a)) :=
  (W.assoc (a ;; b) (p.dualObj b) (p.dualObj a)).val ⋄ p.reassocUnit a b

private lemma ofMorphism_eq {X : MarkedDG} {i j k} (f : X.dg.cohomHom i j) (g : X.dg.cohomHom i k)
    (e : j = k) (h : ArrowMonoid.tag f = ArrowMonoid.tag g) :
    ofMorphism (Z := X) f = ofMorphism (Z := X) g := by
  subst k
  rw [ArrowMonoid.tag_inj h]

lemma compositeUnit_eq (a : L x y) (b : L y z) :
    ofMorphism (Z := C.homCat x x) (p.compositeUnit a b) =
      ofMorphism (Z := C.homCat x x) (p.coevaluation (a ;; b)) :=
  ofMorphism_eq _ _ (by rw [p.dualObj_comp]) (p.unit_comp a b).symm

lemma relate_composites :
    RelatesClasses ((tensorμ _ _ _ _ ≫ (C.compose x y z ⊗ₘ C.reverseComp x y z)) ≫ C.compose x z x)
      (fun i => p.unitTensor (x := x) (y := y) (z := z) (A i) (B i))
      (fun i => ofMorphism (Z := C.homCat x x) (p.coevaluation (A i ;; B i))) := by
  rewrite [← C.reassociate_out]
  suffices h : RelatesClasses (C.composeFirst x y z ≫ C.rightAssoc x z y x)
      (fun i => p.unitTensor (A i) (B i))
      (fun i => ofMorphism (Z := C.homCat x x) (p.compositeUnit (A i) (B i))) from
    h.target (fun i => p.compositeUnit_eq (A i) (B i))
  exact (W.composeFirst_comparison x y z).slide
    (fun i => ((A i, p.dualObj (A i)), (B i, p.dualObj (B i))))
    (fun i => p.reassocUnit (A i) (B i)) (fun _ => rfl) (p.relate_leftAssoc A B)

theorem square (x y z : N) :
    (((p.dualMap x y ⊗ₘ p.dualMap y z) ≫ μ opp _ _) ≫ opp.map (C.reverseComp x y z)) =
      C.compose x y z ≫ p.dualMap x z :=
  Pairing.tensorRule (p.pairing x y) (p.pairing y z) (p.pairing x z) _ _
    (p.degree_add x y z) p.dualObj_comp
    (p.relate_composites (fun i : (C.homCat x y ⊗ C.homCat y z).Obj => i.1) (fun i => i.2))

end Duality

end BimoduleGraph

end

end OAI.CategoryTheory.DG
