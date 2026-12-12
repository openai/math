import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.Grassmann.ModuleActions
import OAI.CategoryTheory.DG.PointRewrite

/-!
Projective cofibrancy is preserved by tensoring with complexes, external products and restriction to
either factor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open Grassmann DGModule _root_.CategoryTheory.Limits

namespace Grassmann
variable {A : DG.DGCat} {a b : A.Obj} {X Y : Cochain} {M N : DGModule A}

lemma act_tensorChain (x : GrassmannHom A a b) (m : GrassmannFiber M a) (u : Grassmann X) :
    act (M.tensorChain X) x (pair m u) = pair (act M x m) u := by
  have e := (assoc_iff (M.act a b) (product _ X) (product _ X)
    ((M.tensorChain X).act a b)).mpr
      (fun x m u => (tensorChain_act ..).symm) x m u
  rw [bi_product, bi_product] at e
  exact e.symm

lemma act_y {p : A.Obj} (x : GrassmannHom A a b) (m : GrassmannHom A p a) :
    act (corep p) x m = x ⋄ₛ m := rfl

lemma act_free {p : A.Obj} (x : GrassmannHom A a b) (m : GrassmannHom A p a) (u : Grassmann X) :
    act ((free p).obj X) x (pair m u) = pair (x ⋄ₛ m) u :=
  act_tensorChain (M := corep p) x m u

lemma send_free (g : X ⟶ Y) {p : A.Obj} (m : GrassmannHom A p a) (u : Grassmann X) :
    send ((free p).map g) a (pair m u) = pair m (map g u) :=
  map_whiskerLeft g m u

end Grassmann

end

end OAI.CategoryTheory.DG

/-! External product in fixed fibers. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open Grassmann DGModule _root_.CategoryTheory.Limits

variable {A B : DG.DGCat} {M M' M'' : DGModule A} {N N' N'' : DGModule B}

namespace DGModule

def externalMap (f : M ⟶ M') (g : N ⟶ N') : externalTensor M N ⟶ externalTensor M' N' where
  app p := Tensor.map (f.app p.1) (g.app p.2)
  linear {p q} u m := by
    have e := interchange (A.homComplex p.1 q.1).id (f.app _) (f.app _)
      (B.homComplex p.2 q.2).id (g.app _) (g.app _) f.linear g.linear u m
    rw [Tensor.id] at e
    exact e

theorem externalMap_id : externalMap (𝟙 M) (𝟙 N) = 𝟙 _ :=
  Hom.ext (fun _ => Tensor.id)

theorem externalMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    externalMap (f ≫ f') (g ≫ g') = externalMap f g ≫ externalMap f' g' :=
  Hom.ext (fun _ => (Tensor.comp ..).symm)

def externalTensorLeft (M : DGModule A) : DGModule B ⥤ DGModule (A ⊗ B) where
  obj := externalTensor M
  map := externalMap (𝟙 M)
  map_id _ := externalMap_id
  map_comp _ _ := by rw [← externalMap_comp, Category.id_comp]

def externalTensorRight (N : DGModule B) : DGModule A ⥤ DGModule (A ⊗ B) where
  obj M := externalTensor M N
  map f := externalMap f (𝟙 N)
  map_id _ := externalMap_id
  map_comp _ _ := by rw [← externalMap_comp, Category.id_comp]

instance (M : DGModule A) : PreservesColimits (externalTensorLeft (B := B) M) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isColimitOfPointwise fun p =>
    isColimitOfPreserves (ev p.2 ⋙ tensorLeft (M.C p.1)) h⟩⟩⟩⟩

instance (N : DGModule B) : PreservesColimits (externalTensorRight (A := A) N) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isColimitOfPointwise fun p =>
    isColimitOfPreserves (ev p.1 ⋙ tensorRight (N.C p.2)) h⟩⟩⟩⟩

lemma weakEq_externalMap {f : M ⟶ M'} {g : N ⟶ N'} (hf : WeakEq f) (hg : WeakEq g) :
    WeakEq (externalMap f g) :=
  fun p => Tensor.quasi (f.app p.1) (g.app p.2) (hf p.1) (hg p.2)

end DGModule

lemma Grassmann.send_boxVert (f : M ⟶ M') (g : N ⟶ N')
    {a : A.Obj} {b : B.Obj} (m : GrassmannFiber M a) (n : GrassmannFiber N b) :
    send (externalMap f g) (a, b) (externalPair M N m n) =
      externalPair M' N' (send f a m) (send g b n) :=
  map_tensorHom ((ev a).map f) ((ev b).map g) m n

end

end OAI.CategoryTheory.DG

/-! `ProjectivelyCofibrant` and chain tensors. Restriction criterion. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open Grassmann DGModule _root_.CategoryTheory.Limits

namespace DGModule
variable {A B : DG.DGCat}

lemma projCof_free (a : A.Obj) (X : Cochain) : ProjectivelyCofibrant ((free a).obj X) := by
  have := (freeAdj a).isLeftAdjoint
  rw [← free_iff]
  exact (DGModule.preservesCof_free a).cofibrant (Chains.cofibrant X)

def tensorChainAssoc (M : DGModule A) (X Y : Cochain) :
    tensorChain (tensorChain M X) Y ≅ tensorChain M (X ⊗ Y) :=
  assembleIso _ _ (fun a => α_ (M.C a) X Y)
    (by
      intro a b x
      apply pair_ext (by point_spine_rw) (by point_spine_rw)
      intro w y
      revert w
      apply pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [act_tensorChain, map_associator])

instance (X : Cochain) :
    PreservesColimits ((tensored (A := A)).flip.obj X) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isColimitOfPointwise fun a =>
    isColimitOfPreserves (ev a ⋙ tensorRight X) h⟩⟩⟩⟩

instance (M : DGModule A) :
    PreservesColimits (tensored.obj M) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isColimitOfPointwise fun a =>
    isColimitOfPreserves (tensorLeft (M.C a)) h⟩⟩⟩⟩

lemma mono_ev_iff {M N : DGModule A} (f : M ⟶ N) :
    Mono f ↔ ∀ a, Mono ((ev a).map f) :=
  (mono_iff _).trans (forall_congr' fun _ => (Chains.mono_iff _).symm)

lemma preservesCof_tensorChain (X : Cochain) :
    PreservesCof ((tensored (A := A)).flip.obj X) :=
  pushes_if_free_projCof _
    (fun _ _ f _ => (mono_ev_iff _).mpr fun a =>
      inferInstanceAs (Mono ((tensorRight X).map ((ev a).map f))))
    (fun a Y => ProjectivelyCofibrant.transfer (tensorChainAssoc (corep a) Y X).symm
        (projCof_free a _))

lemma ProjectivelyCofibrant.tensor {M : DGModule A} (m : ProjectivelyCofibrant M) (X : Cochain) :
    ProjectivelyCofibrant (tensorChain M X) :=
  m.map _ (preservesCof_tensorChain X)

lemma preservesCof_tensored {M : DGModule A} (m : ProjectivelyCofibrant M) :
    PreservesCof (tensored.obj M) :=
  pushes_if_projCof _
    (fun _ _ f _ => (mono_ev_iff _).mpr fun a =>
      inferInstanceAs (Mono ((tensorLeft (M.C a)).map f))) m.tensor

lemma preservesTrivialCof_tensored {M : DGModule A} (m : ProjectivelyCofibrant M) :
    PreservesTrivialCof (tensored.obj M) :=
  ⟨preservesCof_tensored m, fun _ _ f k =>
    ⟨(preservesCof_tensored m).map k.1,
      weakEq_tensorChainMap (g := f) (WeakEq.id M) k.2⟩⟩

def restrictTensorChain (F : A ⟶ B) (M : DGModule B) (X : Cochain) :
    restrict F (M.tensorChain X) ≅ (restrict F M).tensorChain X :=
  assembleIso _ _ (fun a =>
    CategoryTheory.Iso.refl (M.C (F.obj a) ⊗ X)) (by
      intro a b x
      simp only [CategoryTheory.Iso.refl_hom]
      apply pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [Grassmann.map_id, act_restrict, act_tensorChain])

lemma preservesCof_pull (F : A ⟶ B) (h : ∀ b, ProjectivelyCofibrant (restrict F (corep b))) :
    PreservesCof (pull F) :=
  pushes_if_free_projCof _ (fun _ _ f _ =>
    (mono_ev_iff _).mpr fun a =>
      inferInstanceAs (Mono ((ev (F.obj a)).map f)))
    (fun b X => ProjectivelyCofibrant.transfer (restrictTensorChain F (corep b) X).symm
        (ProjectivelyCofibrant.tensor (h b) X))

lemma preservesTrivialCof_pull (F : A ⟶ B) (h : ∀ b, ProjectivelyCofibrant (restrict F (corep b))) :
    PreservesTrivialCof (pull F) :=
  ⟨preservesCof_pull F h, fun _ _ _ k => ⟨(preservesCof_pull F h).map k.1, homotopical_pull F k.2⟩⟩

end DGModule

end

end OAI.CategoryTheory.DG

/-! Restriction of a module to one slot preserves `ProjectivelyCofibrant`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open Grassmann DGModule _root_.CategoryTheory.Limits

namespace DGModule
variable {A B : DG.DGCat}

private lemma corep_pair {p : (A ⊗ B).Obj} {a c : A.Obj} {b d : B.Obj}
    (x : GrassmannHom A a c) (y' : GrassmannHom B b d)
    (u : GrassmannHom A p.1 a) (v : GrassmannHom B p.2 b) :
    act (corep p) (tensorHom x y') (pair u v) = pair (x ⋄ₛ u) (y' ⋄ₛ v) :=
  mul_tensorHom u v x y'

def corepColumn (p : (A ⊗ B).Obj) (b : B.Obj) :
    (corep p).column b ≅ (free p.1).obj (B.homComplex p.2 b) :=
  assembleIso ((corep p).column b) ((free (A := A) p.1).obj (B.homComplex p.2 b))
    (fun a => CategoryTheory.Iso.refl (A.homComplex p.1 a ⊗ B.homComplex p.2 b)) (by
      intro a a' x
      apply pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [CategoryTheory.Iso.refl_hom, Grassmann.map_id, act_column, corep_pair, ident_mul, act_free])

def corepRow (p : (A ⊗ B).Obj) (a : A.Obj) :
    (corep p).row a ≅ (free p.2).obj (A.homComplex p.1 a) :=
  assembleIso ((corep p).row a) ((free (A := B) p.2).obj (A.homComplex p.1 a))
    (fun b => β_ (A.homComplex p.1 a) (B.homComplex p.2 b)) (by
      intro b b' x
      apply pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [map_braiding, act_row, corep_pair, ident_mul, act_free])

lemma preservesTrivialCof_column (A : DG.DGCat) (b : B.Obj) :
    PreservesTrivialCof (columnFunctor A b) :=
  preservesTrivialCof_pull _ (fun p => ProjectivelyCofibrant.transfer (corepColumn p b).symm
      (projCof_free _ _))

lemma preservesTrivialCof_row (a : A.Obj) (B : DG.DGCat) :
    PreservesTrivialCof (rowFunctor a B) :=
  preservesTrivialCof_pull _ (fun p => ProjectivelyCofibrant.transfer (corepRow p a).symm
      (projCof_free _ _))

variable {M : DGModule (A ⊗ B)}

lemma ProjectivelyCofibrant.column (m : ProjectivelyCofibrant M) (b : B.Obj) :
    ProjectivelyCofibrant (M.column b) :=
  m.map _ (preservesTrivialCof_column A b).preservesCof

lemma ProjectivelyCofibrant.row (m : ProjectivelyCofibrant M) (a : A.Obj) :
    ProjectivelyCofibrant (M.row a) :=
  m.map _ (preservesTrivialCof_row a B).preservesCof

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open Grassmann DGModule _root_.CategoryTheory.Limits

lemma Grassmann.medial {W X Y Z : Cochain} (w : Grassmann W) (x : Grassmann X) (y : Grassmann Y)
    (z : Grassmann Z) :
    Grassmann.map (tensorμ W X Y Z) (pair (pair w x) (pair y z)) =
      pair (pair w y) (pair x z) := by
  unfold tensorμ
  point_spine_rw [Grassmann.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, map_braiding]

namespace DGModule
variable {A B : DG.DGCat} (a : A.Obj) (b : B.Obj) (X Y : Cochain)

local instance (W X Y Z : Cochain) : IsIso (tensorμ W X Y Z) := by
  unfold tensorμ
  infer_instance

private lemma interchange_free (c : A.Obj) (d : B.Obj)
    (x : GrassmannHom A a c) (y : GrassmannHom B b d) (u : Grassmann X) (v : Grassmann Y) :
    Grassmann.map (asIso (tensorμ (A.homComplex a c) X (B.homComplex b d) Y)).hom
      (externalPair ((free a).obj X) ((free b).obj Y) (pair x u) (pair y v)) =
      pair (tensorHom x y) (pair u v) :=
  medial x u y v

def freeExternalTensorFree :
    externalTensor ((free a).obj X) ((free b).obj Y) ≅
    (free (A := A ⊗ B) (a, b)).obj (X ⊗ Y) :=
  assembleIso (externalTensor ((free a).obj X) ((free b).obj Y))
    ((free (A := A ⊗ B) (a, b)).obj (X ⊗ Y))
    (fun p => asIso (tensorμ (A.homComplex a p.1) X (B.homComplex b p.2) Y)) (by
      rintro ⟨c, d⟩ ⟨c', d'⟩ z t
      revert z
      refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
      intro x y
      revert t
      apply externalPair_ext (by point_spine_rw) (by point_spine_rw)
      intro m n
      revert m
      apply Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw)
      intro z u
      revert n
      apply Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [act_externalPair, act_free, interchange_free, mul_tensorHom])

variable {M : DGModule A} {N : DGModule B}

private lemma left_test
    (h : ∀ (b : B.Obj) Y, ProjectivelyCofibrant (externalTensor M ((free b).obj Y))) :
    PreservesCof (externalTensorLeft (B := B) M) :=
  pushes_if_free_projCof _
    (fun _ _ f _ => (mono_ev_iff _).mpr fun p =>
      inferInstanceAs (Mono ((tensorLeft (M.C p.1)).map ((ev p.2).map f)))) h

private lemma right_test
    (h : ∀ (a : A.Obj) X, ProjectivelyCofibrant (externalTensor ((free a).obj X) N)) :
    PreservesCof (externalTensorRight (A := A) N) :=
  pushes_if_free_projCof _
    (fun _ _ f _ => (mono_ev_iff _).mpr fun p =>
      inferInstanceAs (Mono ((tensorRight (N.C p.2)).map ((ev p.1).map f)))) h

lemma pushes_externalTensorLeft (m : ProjectivelyCofibrant M) :
    PreservesCof (externalTensorLeft (B := B) M) :=
  left_test fun b Y =>
    m.map (externalTensorRight ((free b).obj Y)) (right_test fun a X =>
      ProjectivelyCofibrant.transfer (freeExternalTensorFree a b X Y).symm (projCof_free _ _))

lemma ProjectivelyCofibrant.externalTensor (m : ProjectivelyCofibrant M)
    (n : ProjectivelyCofibrant N) :
    ProjectivelyCofibrant (M.externalTensor N) :=
  n.map (externalTensorLeft M) (pushes_externalTensorLeft m)

end DGModule

end

end OAI.CategoryTheory.DG
