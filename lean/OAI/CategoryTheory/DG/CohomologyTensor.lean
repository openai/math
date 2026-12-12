import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.CategoryTheory.DG.CohomologyCat
import OAI.CategoryTheory.DG.Height

/-!
The tensor product of DG categories induces a symmetric monoidal structure on graded cohomology
categories and a product on the units encoding isomorphisms.
-/

/-! Binary tensor on cohomology functors via Künneth. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open Function (Bijective)

namespace BigradedDG.Morita.CohomologyMap
variable {X Y Z X' Y' Z' : Cochain}

lemma ofMap_id (X : Cochain) : ofMap X.id = id X :=
  DFunLike.ext _ _ (by intro x; obtain ⟨_, _, rfl⟩ := X.surj x; rfl)

lemma ofMap_comp (g : Hom Y Z) (f : Hom X Y) :
    ofMap (g.comp f) = (ofMap g).comp (ofMap f) :=
  DFunLike.ext _ _ (by intro x; obtain ⟨_, _, rfl⟩ := X.surj x; rfl)

/-- A chain map representing an `CohomologyMap`. -/
def chainLift (f : CohomologyMap X Y) : Hom X Y := Y.liftQ.comp f.liftToCohomology

lemma ofMap_chainLift (f : CohomologyMap X Y) : ofMap f.chainLift = f := by
  apply DFunLike.ext
  intro x
  rw [chainLift, ofMap_comp, comp_apply, liftToCohomology_cohomology]
  exact Y.liftQ_cl _

def tensorMap (f : CohomologyMap X Y) (g : CohomologyMap X' Y') :
    CohomologyMap (tensor X X') (tensor Y Y') :=
  ofMap (Tensor.map f.chainLift g.chainLift)

lemma tensorMap_crossProduct (f : CohomologyMap X Y) (g : CohomologyMap X' Y') (x y) :
    tensorMap f g (crossProduct x y) = crossProduct (f x) (g y) := by
  rw [tensorMap, Kunneth.tensorComparison_map, ofMap_chainLift, ofMap_chainLift]

lemma crossProduct_ext {f g : CohomologyMap (tensor X Y) Z}
    (h : ∀ x y, f (crossProduct x y) = g (crossProduct x y)) : f = g :=
  DFunLike.ext _ _ (by
    intro z; induction z using Kunneth.induction with
    | zero => simp
    | add => simp [*]
    | outer => exact h ..)

lemma ofMap_tensorMap (f : Hom X Y) (g : Hom X' Y') :
    ofMap (Tensor.map f g) = tensorMap (ofMap f) (ofMap g) :=
  crossProduct_ext (by intros; rw [Kunneth.tensorComparison_map, tensorMap_crossProduct])

lemma tensorMap_id (X Y : Cochain) :
    tensorMap (id X) (id Y) = id (tensor X Y) :=
  crossProduct_ext (fun _ _ => tensorMap_crossProduct (id _) (id _) _ _)

lemma tensorMap_comp (f : CohomologyMap X Y) (g : CohomologyMap Y Z)
    (f' : CohomologyMap X' Y') (g' : CohomologyMap Y' Z') :
    (g.tensorMap g').comp (f.tensorMap f') =
      (g.comp f).tensorMap (g'.comp f') :=
  crossProduct_ext (by intros; simp only [comp_apply, tensorMap_crossProduct])

lemma tensorMap_bijective {f : CohomologyMap X Y} {g : CohomologyMap X' Y'} (hf : Bijective f)
    (hg : Bijective g) :
    Bijective (tensorMap f g) := by
  have q : f.chainLift.QuasiIso :=
    (quasi_iff_total _).mpr (show Bijective (ofMap f.chainLift) by rwa [ofMap_chainLift])
  have q' : g.chainLift.QuasiIso :=
    (quasi_iff_total _).mpr (show Bijective (ofMap g.chainLift) by rwa [ofMap_chainLift])
  exact mapH_bijective _ (Tensor.quasi _ _ q q')

section coherence
variable {W V : Cochain}

lemma tensorMap_assoc (f : CohomologyMap X X') (g : CohomologyMap Y Y') (h : CohomologyMap Z Z') :
    (ofMap (Tensor.assocIso X' Y' Z').hom).comp ((f.tensorMap g).tensorMap h) =
      (f.tensorMap (g.tensorMap h)).comp (ofMap (Tensor.assocIso X Y Z).hom) := by
  have q := congrArg ofMap (Tensor.pent_nat f.chainLift g.chainLift h.chainLift)
  simpa only [ofMap_comp, ofMap_tensorMap, ofMap_chainLift] using q

lemma tensorMap_swap (f : CohomologyMap X X') (g : CohomologyMap Y Y') :
    (ofMap (Tensor.symmH X' Y')).comp (f.tensorMap g) =
      (g.tensorMap f).comp (ofMap (Tensor.symmH X Y)) := by
  have q := congrArg ofMap (Tensor.swap_nat f.chainLift g.chainLift)
  simpa only [ofMap_comp, ofMap_tensorMap, ofMap_chainLift] using q

open DGCat.TensorUnit

lemma tensorMap_left (f : CohomologyMap X X') :
    (ofMap (leftUnitorIso X').hom).comp ((id scalarComplex).tensorMap f) =
      f.comp (ofMap (leftUnitorIso X).hom) := by
  have q := congrArg ofMap (Tensor.lu_nat f.chainLift)
  simpa only [ofMap_comp, ofMap_tensorMap, ofMap_chainLift, ofMap_id] using q

lemma tensorMap_right (f : CohomologyMap X X') :
    (ofMap (rightUnitorIso X').hom).comp (f.tensorMap (id scalarComplex)) =
      f.comp (ofMap (rightUnitorIso X).hom) := by
  have q := congrArg ofMap (Tensor.ru_nat f.chainLift)
  simpa only [ofMap_comp, ofMap_tensorMap, ofMap_chainLift, ofMap_id] using q

end coherence

variable {W V U W' V' U' : Cochain}

/-- Tensoring squares preserving pairings. -/
lemma tensorMap_pair (p : Pairing X Y Z) (q : Pairing W V U)
    (p' : Pairing X' Y' Z') (q' : Pairing W' V' U')
    (a : CohomologyMap X X') (b : CohomologyMap Y Y') (c : CohomologyMap Z Z')
    (d : CohomologyMap W W') (e : CohomologyMap V V') (f : CohomologyMap U U')
    (hp : ∀ x y, c (p.H.e x y) = p'.H.e (a x) (b y))
    (hq : ∀ x y, f (q.H.e x y) = q'.H.e (d x) (e y))
    (x y) :
    c.tensorMap f ((Tensor.pair p q).H.e x y) =
      (Tensor.pair p' q').H.e (a.tensorMap d x) (b.tensorMap e y) := by
  induction x using Kunneth.homogeneous_induction with
  | zero => simp
  | add => simp [*]
  | outer _ _ _ _ _ hx =>
    induction y using Kunneth.homogeneous_induction with
    | zero => simp
    | add => simp [*]
    | outer _ _ _ _ hy _ =>
      rw [Kunneth.shuffle _ _ _ hx hy, map_smul,
        tensorMap_crossProduct, tensorMap_crossProduct, tensorMap_crossProduct,
        Kunneth.shuffle _ _ _ (d.map_degree hx) (b.map_degree hy), hp, hq]

end BigradedDG.Morita.CohomologyMap

open _root_.CategoryTheory Category Functor MonoidalCategory

namespace DG.CohomologyCat

private def strictAux {A B : DG.DGCat} (f : A ⟶ B) :
    A.marked.cohomologyObj ⟶ B.marked.cohomologyObj where
  obj := f.obj
  map {_ _} := Morita.CohomologyMap.ofMap (f.map _ _)
  map_one i := by
    calc
      _ = (MarkedDG.strict f).map _ := (MarkedDG.strict_map f _).symm
      _ = _ := (MarkedDG.strict f).map_one i
  map_mul y x := by
    refine (MarkedDG.strict_map f _).symm.trans ?_
    exact ((MarkedDG.strict f).map_mul _ _).trans
      (congrArg₂ (fun z w => z ⋄ w) (MarkedDG.strict_map f _) (MarkedDG.strict_map f _))

/-- H-cohomology functor on strict maps. -/
def Q : DG.DGCat ⥤ CohomologyCat where
  obj A := A.marked.cohomologyObj
  map := strictAux
  map_id _ := ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag
    (DFunLike.congr_fun (Morita.CohomologyMap.ofMap_id _) x))
  map_comp f g := ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag
    (DFunLike.congr_fun (Morita.CohomologyMap.ofMap_comp (g.map _ _) (f.map _ _)) x))

lemma strict_cohomology {A B : DG.DGCat} (f : A ⟶ B) :
    (MarkedDG.strict f).cohomology = Q.map f :=
  ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (MarkedDG.strict_map f x))

abbrev dgCat (X : CohomologyCat) : DGCat := X.dg.toCategory

variable {X X' Y Y' Z Z' : CohomologyCat}

private abbrev box (X Y : CohomologyCat) : CohomologyCat := (X.dg ⊠ Y.dg).asBimoduleObject

private def boxMap (f : X ⟶ X') (g : Y ⟶ Y') :
    box X Y ⟶ box X' Y' where
  obj i := (f.obj i.1, g.obj i.2)
  map {_ _} := f.map.tensorMap g.map
  map_one i := (Morita.CohomologyMap.tensorMap_crossProduct f.map g.map (X.dg.one i.1) (Y.dg.one i.2)).trans
    (congrArg₂ (fun a b => Morita.crossProduct a b) (f.map_one _) (g.map_one _))
  map_mul y x :=
    Morita.CohomologyMap.tensorMap_pair (X.dg.compPair ..) (Y.dg.compPair ..)
      (X'.dg.compPair ..) (Y'.dg.compPair ..)
      _ _ _ _ _ _ f.map_mul g.map_mul y x

instance : MonoidalCategoryStruct CohomologyCat where
  tensorObj := box
  tensorHom := boxMap
  whiskerLeft _ _ _ f := boxMap (𝟙 _) f
  whiskerRight f _ := boxMap f (𝟙 _)
  tensorUnit := Q.obj (𝟙_ DG.DGCat)
  associator X Y Z := Q.mapIso (α_ X.dgCat Y.dgCat Z.dgCat)
  leftUnitor X := Q.mapIso (λ_ X.dgCat)
  rightUnitor X := Q.mapIso (ρ_ X.dgCat)

lemma extMap {f g : X ⟶ Y} (ob : f.obj = g.obj)
    (m : ∀ i j, HEq (f.map (i := i) (j := j)) (g.map (i := i) (j := j))) :
    f = g := by
  change Hom X Y at f g
  cases f; cases g; cases ob
  congr; funext i j; exact eq_of_heq (m i j)

private lemma extComparison {f g : X ⟶ Y} (u : X.Obj → Y.Obj)
    (hf : f.obj = u) (hg : g.obj = u)
    (m : ∀ i j, HEq (f.map (i := i) (j := j)) (g.map (i := i) (j := j))) :
    f = g := extMap (hf.trans hg.symm) m

lemma Q_tensor {A A' B B' : DG.DGCat} (f : A ⟶ A') (g : B ⟶ B') :
    Q.map (f ⊗ₘ g) = Q.map f ⊗ₘ Q.map g :=
  extComparison (Prod.map f.obj g.obj) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.ofMap_tensorMap (f.map i.1 j.1) (g.map i.2 j.2)))

lemma Q_whiskerLeft (A : DG.DGCat) {B C : DG.DGCat} (f : B ⟶ C) :
    Q.map (A ◁ f) = Q.obj A ◁ Q.map f := by
  have h := Q_tensor (𝟙 A) f
  rw [Q.map_id] at h; exact h

lemma Q_whiskerRight {A B : DG.DGCat} (f : A ⟶ B) (C : DG.DGCat) :
    Q.map (f ▷ C) = Q.map f ▷ Q.obj C := by
  have h := Q_tensor f (𝟙 C)
  rw [Q.map_id] at h; exact h

private lemma tensor_id (X Y : CohomologyCat) :
    𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  extComparison (fun i => i) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_id (X.dg.homComplex i.1 j.1) (Y.dg.homComplex i.2 j.2)))

private lemma tensor_comp (f : X ⟶ Y) (g : X' ⟶ Y') (h : Y ⟶ Z) (k : Y' ⟶ Z') :
    (f ⊗ₘ g) ≫ (h ⊗ₘ k) = (f ≫ h) ⊗ₘ (g ≫ k) :=
  extComparison (fun i => (h.obj (f.obj i.1), k.obj (g.obj i.2))) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_comp
      (f.map (i := i.1) (j := j.1)) h.map (g.map (i := i.2) (j := j.2)) k.map))

private lemma tensor_assoc (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h) :=
  extComparison (fun i => (f.obj i.1.1, g.obj i.1.2, h.obj i.2)) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_assoc
      (f.map (i := i.1.1) (j := j.1.1)) (g.map (i := i.1.2) (j := j.1.2)) (h.map (i := i.2) (j := j.2))))

private lemma tensor_left (f : X ⟶ Y) :
    (𝟙 (𝟙_ CohomologyCat) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f :=
  extComparison (fun i => f.obj i.2) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_left (f.map (i := i.2) (j := j.2))))

private lemma tensor_right (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ CohomologyCat)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f :=
  extComparison (fun i => f.obj i.1) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_right (f.map (i := i.1) (j := j.1))))

instance : MonoidalCategory CohomologyCat :=
  MonoidalCategory.ofTensorHom tensor_id (by intros; rfl) (by intros; rfl)
    tensor_comp tensor_assoc tensor_left tensor_right
    (by
      intro W X Y Z
      have h := congrArg Q.map (pentagon W.dgCat X.dgCat Y.dgCat Z.dgCat)
      simp only [Functor.map_comp, Q_whiskerLeft, Q_whiskerRight] at h
      exact h)
    (by
      intro X Y
      have h := congrArg Q.map (triangle X.dgCat Y.dgCat)
      simp only [Functor.map_comp, Q_whiskerLeft, Q_whiskerRight] at h
      exact h)

private abbrev braid (X Y : CohomologyCat) : X ⊗ Y ≅ Y ⊗ X :=
  Q.mapIso (β_ X.dgCat Y.dgCat)

private lemma tensor_braid (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (braid X' Y').hom = (braid X Y).hom ≫ (g ⊗ₘ f) :=
  extComparison (fun i => (g.obj i.2, f.obj i.1)) rfl rfl (fun i j =>
    heq_of_eq (Morita.CohomologyMap.tensorMap_swap (f.map (i := i.1) (j := j.1)) (g.map (i := i.2) (j := j.2))))

instance : BraidedCategory CohomologyCat where
  braiding := braid
  braiding_naturality_left f Y := tensor_braid f (𝟙 Y)
  braiding_naturality_right X _ _ g := tensor_braid (𝟙 X) g
  hexagon_forward X Y Z := by
    have h := congrArg Q.map (BraidedCategory.hexagon_forward X.dgCat Y.dgCat Z.dgCat)
    simp only [Functor.map_comp, Q_whiskerLeft, Q_whiskerRight] at h
    exact h
  hexagon_reverse X Y Z := by
    have h := congrArg Q.map (BraidedCategory.hexagon_reverse X.dgCat Y.dgCat Z.dgCat)
    simp only [Functor.map_comp, Q_whiskerLeft, Q_whiskerRight] at h
    exact h

instance : SymmetricCategory CohomologyCat where
  symmetry X Y := by
    have h := congrArg Q.map (SymmetricCategory.symmetry X.dgCat Y.dgCat)
    rw [Functor.map_comp, Q.map_id] at h
    exact h

lemma tensorHom_obj (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).obj = Prod.map f.obj g.obj := rfl

/-- Künneth tensor. -/
abbrev both {i j : X.Obj} {k l : Y.Obj} (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) :
    (X ⊗ Y).dg.cohomHom (i, k) (j, l) := Morita.crossProduct x y

lemma tensorHom_both (f : X ⟶ X') (g : Y ⟶ Y')
    {i j} {k l} (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) :
    (f ⊗ₘ g).map (both x y) = both (f.map x) (g.map y) :=
  Morita.CohomologyMap.tensorMap_crossProduct f.map g.map x y

lemma QuasiFullyFaithful.tensor {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : QuasiFullyFaithful f)
    (hg : QuasiFullyFaithful g) :
    QuasiFullyFaithful (f ⊗ₘ g) :=
  fun i j => Morita.CohomologyMap.tensorMap_bijective (hf i.1 j.1) (hg i.2 j.2)

lemma DKEquivalence.tensor {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : DKEquivalence f) (hg : DKEquivalence g) :
    DKEquivalence (f ⊗ₘ g) where
  qff := hf.qff.tensor hg.qff
  cover z := by
    obtain ⟨i, _, ⟨p, _⟩⟩ := hf.cover z.1
    obtain ⟨j, _, ⟨q, _⟩⟩ := hg.cover z.2
    exact ⟨(i, j), _, ArrowUnit.representsIso_ofIso (p.tensor q)⟩

def state (x : X.Obj) : 𝟙_ CohomologyCat ⟶ X :=
  Q.map (DGCat.TensorUnit.point X.dgCat x)

lemma state_obj (x : X.Obj) (i) : (state x).obj i = x := rfl

lemma unit_scalar (x : (𝟙_ CohomologyCat).dg.cohomHom () ()) :
    ∃ c : ℂ, x = c • (𝟙_ CohomologyCat).dg.one () := by
  obtain ⟨y, _, rfl⟩ := ((𝟙_ CohomologyCat).dg.homComplex () ()).surj x
  use y
  rw [Morita.IndexedCategory.one, ← Cochain.cl_smul]
  exact Cochain.cl_congr _ (@mul_one ℂ _ y).symm

/-- Any point component is natural. -/
lemma comparison_unit {f g : 𝟙_ CohomologyCat ⟶ X} {p}
    (h : ArrowUnit.RepresentsIso (f.obj ()) (g.obj ()) (p ())) : Comparison f g p := by
  refine ⟨fun _ => h, ?_⟩
  obtain ⟨e, he⟩ := h
  rintro ⟨⟩ ⟨⟩ m ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := unit_scalar x
  rw [Hom.monoidMap_tag, Hom.monoidMap_tag, ← he, ArrowUnit.val_ofIso,
      ← ArrowMonoid.tag_mul, ← ArrowMonoid.tag_mul]
  congr 1
  simp only [_root_.map_smul, Hom.map_one, LinearMap.smul_apply, Morita.id_cohomComp, Morita.cohomComp_id]

lemma unit_ext {f g : 𝟙_ CohomologyCat ⟶ X} (h : f.obj () = g.obj ()) : f = g :=
  comparison_one.mp (comparison_unit (ArrowUnit.representsIso_one.mpr h))

lemma state_map (f : X ⟶ Y) (x : X.Obj) :
    state x ≫ f = state (f.obj x) :=
  unit_ext ((show (state x ≫ f).obj () = f.obj x from rfl).trans (state_obj _ _).symm)

end DG.CohomologyCat

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open MonoidalCategory

namespace ArrowUnit

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i j u : I}
  {k l v : J}

private lemma exists_tensorCode (i : I) (k : J) (p : ArrowUnit A) (q : ArrowUnit B) :
    ∃ t : ArrowUnit (A ⊠ B), ∀ j l (e : Morita.CohomologyIso A i j)
      (d : Morita.CohomologyIso B k l),
      ofIso e = p → ofIso d = q → t = ofIso (e.tensor d) := by
  by_cases h : ∃ j l, ∃ (e : Morita.CohomologyIso A i j) (d : Morita.CohomologyIso B k l), ofIso e = p ∧ ofIso d = q
  · obtain ⟨j, l, e, d, rfl, rfl⟩ := h
    refine ⟨ofIso (e.tensor d), ?_⟩
    intro a b f g hf hg
    obtain rfl : j = a := (representsIso_ofIso e).target ⟨_, hf⟩
    obtain rfl : l = b := (representsIso_ofIso d).target ⟨_, hg⟩
    rw [ofIso_inj hf, ofIso_inj hg]
  · exact ⟨1, fun j l e d he hd => (h ⟨j, l, e, d, he, hd⟩).elim⟩

def tensorCode (i : I) (k : J) (p : ArrowUnit A) (q : ArrowUnit B) : ArrowUnit (A ⊠ B) :=
  (exists_tensorCode i k p q).choose

lemma tensorCode_ofIso (e : Morita.CohomologyIso A i j) (d : Morita.CohomologyIso B k l) :
    tensorCode i k (ofIso e) (ofIso d) = ofIso (e.tensor d) :=
  (exists_tensorCode ..).choose_spec _ _ _ _ rfl rfl

lemma tensorCode_one (i : I) (k : J) : tensorCode i k (1 : ArrowUnit A) (1 : ArrowUnit B) = 1 := by
  rw [← ofIso_refl i, ← ofIso_refl k, tensorCode_ofIso, Morita.CohomologyIso.tensor_refl,
      ofIso_refl]

variable {p p' : ArrowUnit A} {q q' : ArrowUnit B}

lemma RepresentsIso.tensorCode (a : RepresentsIso i j p) (b : RepresentsIso k l q) :
    RepresentsIso (i, k) (j, l) (tensorCode i k p q) := by
  obtain ⟨_, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; rw [tensorCode_ofIso]; exact representsIso_ofIso _

lemma tensorCode_mul (a : RepresentsIso i j p) (a' : RepresentsIso j u p') (b : RepresentsIso k l q)
    (b' : RepresentsIso l v q') :
    tensorCode i k (p*p') (q*q') = tensorCode i k p q * tensorCode j l p' q' := by
  obtain ⟨_, rfl⟩ := a; obtain ⟨_, rfl⟩ := a'
  obtain ⟨_, rfl⟩ := b; obtain ⟨_, rfl⟩ := b'
  rw [← ofIso_trans, ← ofIso_trans, tensorCode_ofIso, tensorCode_ofIso, tensorCode_ofIso,
    Morita.CohomologyIso.tensor_trans, ofIso_trans]

end ArrowUnit

open ArrowUnit ArrowMonoid

namespace CohomologyCat

variable {X Y Z X' Y' : CohomologyCat}
variable {i j : X.Obj} {k l : Y.Obj} {u v : Z.Obj}

lemma Hom.arrowUnit_ofIso (f : X ⟶ Y) (e : Morita.CohomologyIso X.dg i j) :
    f.arrowUnit (ofIso e) = ofIso (f.onIso e) := Units.ext rfl

lemma assoc_map (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) (z : Z.dg.cohomHom u v) :
    (α_ X Y Z).hom.map (both (both x y) z) = both x (both y z) := by
  obtain ⟨_, _, rfl⟩ := (X.dg.homComplex i j).surj x
  obtain ⟨_, _, rfl⟩ := (Y.dg.homComplex k l).surj y
  obtain ⟨_, _, rfl⟩ := (Z.dg.homComplex u v).surj z
  rfl

lemma left_map (x : X.dg.cohomHom i j) :
    (λ_ X).inv.map x = both ((𝟙_ CohomologyCat).dg.one ()) x := by
  obtain ⟨_, _, rfl⟩ := (X.dg.homComplex i j).surj x
  rfl

lemma right_map (x : X.dg.cohomHom i j) :
    (ρ_ X).inv.map x = both x ((𝟙_ CohomologyCat).dg.one ()) := by
  obtain ⟨_, _, rfl⟩ := (X.dg.homComplex i j).surj x
  exact Cochain.cl_congr _ (DGCat.TensorUnit.rightUnitor_inv ..)

variable {p : ArrowUnit X.dg} {q : ArrowUnit Y.dg} {r : ArrowUnit Z.dg}

lemma tensorHom_arrowUnit (f : X ⟶ X') (g : Y ⟶ Y') (a : RepresentsIso i j p)
    (b : RepresentsIso k l q) :
    (f ⊗ₘ g).arrowUnit (tensorCode i k p q) = tensorCode (f.obj i) (g.obj k) (f.arrowUnit p)
      (g.arrowUnit q) := by
  obtain ⟨e, rfl⟩ := a; obtain ⟨d, rfl⟩ := b
  rw [tensorCode_ofIso, Hom.arrowUnit_ofIso, Hom.arrowUnit_ofIso, Hom.arrowUnit_ofIso,
      tensorCode_ofIso]
  exact Units.ext (congrArg tag (tensorHom_both f g e.val d.val))

lemma comparison_ofIso (f g : X ⟶ Y) (e : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g.obj i)) :
    Comparison f g (fun i => ofIso (e i)) ↔
      ∀ i j (x : X.dg.cohomHom i j), Morita.CohomologyIso.Square (e i) (e j) (f.map x)
        (g.map x) := by
  constructor
  · intro h i j x
    apply tag_inj
    rw [tag_mul, tag_mul]
    exact (h.natural (represents_tag x)).symm
  · intro h
    refine ⟨fun i => representsIso_ofIso (e i), ?_⟩
    rintro i j m ⟨x, rfl⟩
    rw [Hom.monoidMap_tag, Hom.monoidMap_tag, val_ofIso, val_ofIso, ← tag_mul, ← tag_mul]
    rw [(h i j x).eqn]

lemma Comparison.as_iso {f g : X ⟶ Y} {t} (h : Comparison f g t) :
    ∃ e : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g.obj i), (fun i => ofIso (e i)) = t :=
  ⟨fun i => (h.representsIso i).iso, funext (fun i => (h.representsIso i).arrowUnit_iso)⟩

lemma Comparison.tensor {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {s t}
    (a : Comparison f f' s) (b : Comparison g g' t) :
    Comparison (f ⊗ₘ g) (f' ⊗ₘ g')
      (fun i => tensorCode (f.obj i.1) (g.obj i.2) (s i.1) (t i.2)) := by
  obtain ⟨e, rfl⟩ := a.as_iso
  obtain ⟨d, rfl⟩ := b.as_iso

  rw [comparison_ofIso] at a b
  refine ((comparison_ofIso (f ⊗ₘ g) (f' ⊗ₘ g') (fun i => (e i.1).tensor (d i.2))).mpr ?_).congr
    (fun i => (tensorCode_ofIso (e i.1) (d i.2)).symm)
  rintro ⟨i, k⟩ ⟨j, l⟩ z
  induction z using Morita.Kunneth.induction (X := X.dg.homComplex i j) (Y := Y.dg.homComplex k l) with
  | zero => simp [Morita.CohomologyIso.Square]
  | add x y a b => simp [Morita.CohomologyIso.Square,a.eqn,b.eqn]
  | outer x y =>
    change Morita.CohomologyIso.Square _ _ ((f ⊗ₘ g).map (both x y)) ((f' ⊗ₘ g').map (both x y))
    rw [tensorHom_both, tensorHom_both]
    exact (a i j x).tensor (b k l y)

/-! ## Extending from one free slot -/

def factorL (X : CohomologyCat) (y : Y.Obj) : X ⟶ X ⊗ Y :=
  (ρ_ X).inv ≫ (𝟙 X ⊗ₘ state y)

def factorR (x : X.Obj) (Y : CohomologyCat) : Y ⟶ X ⊗ Y :=
  (λ_ Y).inv ≫ (state x ⊗ₘ 𝟙 Y)

lemma factorR_obj (x : X.Obj) : (factorR x Y).obj = fun y => (x, y) := rfl

lemma factorL_map (y : Y.Obj) (x : X.dg.cohomHom i j) :
    (factorL X y).map x = both x (Y.dg.one y) := by
  unfold factorL
  rw [comp_map, right_map]
  refine (tensorHom_both (𝟙 X) (state y) x ((𝟙_ CohomologyCat).dg.one ())).trans ?_
  rw [id_map, Hom.map_one]; rfl

lemma factorR_map (x : X.Obj) (y : Y.dg.cohomHom k l) :
    (factorR x Y).map y = both (X.dg.one x) y := by
  unfold factorR
  rw [comp_map, left_map]
  refine (tensorHom_both (state x) (𝟙 Y) ((𝟙_ CohomologyCat).dg.one ()) y).trans ?_
  rw [id_map, Hom.map_one]; rfl

lemma both_eq (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) :
    both x y = (X ⊗ Y).dg.mul (i := (i, k)) (j := (i, l)) (k := (j, l)) ((factorL X l).map x)
      ((factorR i Y).map y) := by
  rw [factorL_map, factorR_map]
  exact ((Morita.CohomologyIso.tensor_mul x _ _ y (.inl (Y.dg.one_degree l))).trans (by
    rw [Morita.id_cohomComp, Morita.cohomComp_id])).symm

lemma comparison_slots {f g : X ⊗ Y ⟶ Z} {s}
    (h : ∀ y, Comparison (factorL X y ≫ f) (factorL X y ≫ g) (fun x => s (x, y)))
    (k : ∀ x, Comparison (factorR x Y ≫ f) (factorR x Y ≫ g) (fun y => s (x, y))) :
    Comparison f g s := by
  obtain ⟨e, rfl⟩ :
      ∃ e : ∀ i, Morita.CohomologyIso Z.dg (f.obj i) (g.obj i), (fun i => ofIso (e i)) = s :=
    ⟨fun i => ((h i.2).representsIso i.1).iso, funext (fun i => ((h i.2).representsIso i.1).arrowUnit_iso)⟩
  apply (comparison_ofIso ..).mpr
  rintro ⟨i, w⟩ ⟨j, y⟩ z
  induction z using Morita.Kunneth.induction (X := X.dg.homComplex i j) (Y := Y.dg.homComplex w y) with
  | zero => simp [Morita.CohomologyIso.Square]
  | add x y a b => simp [Morita.CohomologyIso.Square,a.eqn,b.eqn]
  | outer a b =>
    change Morita.CohomologyIso.Square _ _ (f.map (both a b)) (g.map (both a b))
    rw [both_eq, Hom.map_mul, Hom.map_mul]
    have l :=
      (comparison_ofIso (factorL X y ≫ f) (factorL X y ≫ g) (fun i => e (i, y))).mp (h y) _ _ a
    have r :=
      (comparison_ofIso (factorR i Y ≫ f) (factorR i Y ≫ g) (fun w => e (i, w))).mp (k i) _ _ b
    rw [comp_map, comp_map] at l r
    exact Morita.CohomologyIso.Square.mul (q := e (i, y)) l r

lemma slots_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ y, factorL X y ≫ f = factorL X y ≫ g)
    (k : ∀ x, factorR x Y ≫ f = factorR x Y ≫ g) :
    f = g :=
  comparison_one.mp (comparison_slots (fun y => comparison_one.mpr (h y))
      (fun x => comparison_one.mpr (k x)))

end CohomologyCat

end

end OAI.CategoryTheory.DG
