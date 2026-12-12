import OAI.CategoryTheory.DG.DerivedBimodule.GraphTensor
import OAI.CategoryTheory.FilteredDG.ColumnModule
import OAI.CategoryTheory.FilteredDG.DiagonalModule
import OAI.CategoryTheory.FilteredDG.TensorComparison
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart

/-!
For a graded-commutative Day algebra, the two-sided action on the diagonal and its layers factors
through multiplication.
-/

/-! On a strict `OAI.CategoryTheory.FilteredDG` representative with Koszul-commutative total,
the enveloping algebra action on the diagonal (and on the layers) strictly factors through
multiplication on the base. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita OAI.CategoryTheory

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Jet.Handles.FilteredEstimate
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG BigradedTrace
open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG.Grassmann

abbrev ChainEnd (A : Morita.DGAlgebra) := GrassmannHom A.toCategory () ()

def ChainComm (A : Morita.DGAlgebra) := ∀ x y : ChainEnd A, x ⋄ₛ y = y ⋄ₛ x

variable {A B : Morita.DGAlgebra}

section
variable {X Y Z : Cochain} (p : Pairing X Y Z) (q : Pairing Y X Z)

lemma swap_test :
    (∀ x y, bi p x y = bi q y x) ↔
      ∀ ⦃i j : Degree⦄ ⦃x y⦄, x ∈ X.G i → y ∈ Y.G j →
        p.e x y = koszulSign i j • q.e y x := by
  simp_rw [← bi_transform q]
  have test : (∀ x y, bi p x y = bi q.braided x y) ↔
      ∀ x y, p.e x y = q.braided.e x y :=
    map_pair_eq_iff (tensorLiftOfPair p) (tensorLiftOfPair q.braided)
  rw [test]
  constructor
  · intro h i j x y hx hy
    rw [h, q.braided_apply hy hx, koszulSign_comm]
  intro h x y
  induction x using X.cx.toGrading.induction with
  | A => simp only [_root_.map_add,LinearMap.add_apply, *]
  | H i x hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp only [_root_.map_add, *]
    | H j y hy => rw [q.braided_apply hy hx,h hx hy,koszulSign_comm]

end

lemma chainComm_iff : ChainComm A ↔ GradedCommutative A :=
  swap_test (A.compPair () () ()) (A.compPair () () ())

lemma ChainComm.transfer (h : ChainComm A) (e : B ≅ A) : ChainComm B := by
  let i : B.toCategory ≅ A.toCategory := Morita.DGAlgebra.asCategory.mapIso e
  have eq (x : ChainEnd B) : via i.inv (via i.hom x) = x := by
    erw [← via_comp, i.hom_inv_id]; exact via_id _
  intro x y
  apply (show Function.Injective (fun z : ChainEnd B => via i.hom z) from
    Function.LeftInverse.injective eq)
  dsimp only
  rw [via_mul, via_mul]
  exact h _ _

lemma ChainComm.tensor (h : ChainComm A) (k : ChainComm B) : ChainComm (A ⊗ B) := by
  let T := A.toCategory ⊗ B.toCategory
  change ∀ x y : GrassmannHom T ((), ()) ((), ()), x ⋄ₛ y = y ⋄ₛ x
  intro x y
  refine tensorHom_ext (evenLinear_mul_left y) (evenLinear_mul_right y) (fun a b => ?_) x
  refine tensorHom_ext (evenLinear_mul_right _) (evenLinear_mul_left _) (fun a' b' => ?_) y
  rw [mul_tensorHom, mul_tensorHom, h, k]

lemma chainComm_unit : ChainComm (𝟙_ Morita.DGAlgebra) := by
  let I : Morita.DGAlgebra := 𝟙_ Morita.DGAlgebra
  let p := I.compPair () () ()
  let e := I.toCategory.unit ()
  have test : p.braided.e e e = p.e e e := by
    rw [p.braided_apply I.toCategory.unit_deg I.toCategory.unit_deg,
      show koszulSign 0 0 = 1 by simp [koszulSign],one_smul]
  have gen (x : I.complex) : x = (show ℂ from x) • e := (@mul_one ℂ _ x).symm
  have : tensorLiftOfPair p = tensorLiftOfPair p.braided := vec_ext2 fun x y => by
    change p.e x y = p.braided.e x y
    rw [gen x, gen y]
    simp only [_root_.map_smul, LinearMap.smul_apply, test]
  intro x y
  change bi p x y = bi p y x
  rw [← bi_transform p y x]
  unfold bi
  rw [this]

attribute [local irreducible] Grassmann.tensorHom

namespace ChainComm

abbrev envelopingCategory (A : Morita.DGAlgebra) := A.toCategory ⊗ A.op.toCategory

def merge (A : Morita.DGAlgebra) :
    GrassmannHom (envelopingCategory A) ((), ()) ((), ()) → ChainEnd A :=
  Grassmann.map (Grassmann.tensorLiftOfPair (A.compPair () () ()))

lemma merge_across (x : ChainEnd A) (y : ChainEnd A.op) :
    merge A (tensorHom x y) = x ⋄ₛ Grassmann.unop (A := A.toCategory) y := by
  unfold Grassmann.mul Grassmann.tensorHom
  rfl

lemma merge_ident (A : Morita.DGAlgebra) :
    merge A (ident (envelopingCategory A) ((), ())) = ident A.toCategory () := by
  unfold envelopingCategory
  rw [ident_tensorHom, merge_across, ident_mul]
  rfl

lemma merge_evenLinear (A : Morita.DGAlgebra) : EvenLinear (merge A) := evenLinear_map _

lemma merge_mul (h : ChainComm A) (x y : GrassmannHom (envelopingCategory A) ((), ()) ((), ())) :
    merge A (x ⋄ₛ y) = merge A x ⋄ₛ merge A y := by
  refine tensorHom_ext
    ((merge_evenLinear A).comp (evenLinear_mul_left y)) ((evenLinear_mul_left _).comp (merge_evenLinear A))
    (fun a b => ?_) x
  refine tensorHom_ext
    ((merge_evenLinear A).comp (evenLinear_mul_right (tensorHom a b)))
    ((evenLinear_mul_right _).comp (merge_evenLinear A)) (fun c d => ?_) y
  dsimp only [Function.comp]
  rw [mul_tensorHom, merge_across, merge_across, merge_across]
  erw [Grassmann.unop_mul (A := A.toCategory)]
  rw [Grassmann.mul_assoc, h c _, Grassmann.mul_assoc]
  rw [Grassmann.mul_assoc, h (Grassmann.unop _), Grassmann.mul_assoc]

def multiplicationFunctor (h : ChainComm A) : envelopingCategory A ⟶ A.toCategory :=
  Grassmann.byHom (fun _ => ()) (fun _ _ => tensorLiftOfPair (A.compPair () () ()))
    (fun _ => merge_ident A) (fun _ _ => h.merge_mul _ _)

abbrev fold (h : ChainComm A) : Morita.envelopingAlgebra A ⟶ A :=
  Morita.DGAlgebra.atObj h.multiplicationFunctor ((), ())

open OAI.CategoryTheory.DG.DerivedBimodule

lemma fold_duo (h : ChainComm A) (x y : Morita.AlgebraCohomology A) :
    (quasiFunctorClass (ho h.fold)).algebraMap (Morita.tensorClass x (Morita.toEnd y.val)) = x *
      y := by
  rw [← (Represents.ho _).ring]
  refine Eq.trans (Morita.toQuasiFunctor_cohomology h.fold () () _) ?_
  change mapH (Morita.DGAlgebra.chainMap h.fold) (Morita.crossProduct x.val y.val) =
    x.val ⋄ y.val
  obtain ⟨a, ha, ea⟩ := A.complex.surj x.val
  obtain ⟨b, hb, eb⟩ := A.complex.surj y.val
  rw [←ea, ←eb]
  rfl

lemma fold_first (h : ChainComm A) (x : Morita.AlgebraCohomology A) :
    (quasiFunctorClass (ho h.fold)).algebraMap ((Morita.includeLeft _ _).ring x) = x := by
  rw [Morita.includeLeft_apply]
  exact (h.fold_duo x 1).trans (mul_one x)

lemma fold_last (h : ChainComm A) (x : Morita.AlgebraCohomology A) :
    (quasiFunctorClass (ho h.fold)).algebraMap ((Morita.includeRight _ _).ring
        (Morita.toEnd x.val)) = x := by
  rw [Morita.includeRight_apply]
  exact (h.fold_duo 1 x).trans (one_mul x)

end ChainComm

open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.FilteredDG

lemma via_sp (i : A ⟶ B) (x : Morita.PointedLeftModule A ()) (y : Morita.PointedLeftModule B ())
    (f : x.bimodule.c () () ⟶ y.bimodule.c () ()) (w : WeakEq f)
    (pt : mapH (chainHom f) x.point = y.point)
    (left : ∀ (a : ChainEnd A) z,
      Grassmann.map f (Grassmann.leftAct x.bimodule a z) =
        Grassmann.leftAct y.bimodule (Grassmann.map (Morita.DGAlgebra.asChain.map i) a) (Grassmann.map f z)) :
    x.toPointedAlgebraHom = graphClass (ho i) ⋈ₘ y.toPointedAlgebraHom := by
  let r : Morita.PointedLeftModule A () := y.restrict i (.id _) () ()
  let F : x.bimodule ⟶ r.bimodule := bimoduleHom _ _ (fun _ _ => f)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ a z
        exact (left a z).trans (leftAct_restrict y.bimodule i _ a _).symm)
    (fun z b => rightAct_naturality x.bimodule r.bimodule f z b)
  have e : x.toPointedAlgebraHom = r.toPointedAlgebraHom :=
    MarkedClass.eq_of ⟨Morita.BimoduleMap.toDerivedIso F (fun _ _ => w), pt⟩
  rw [e, graphClass_ho, ← MarkedClass.comp_eq]
  exact MarkedClass.eq_of ⟨y.bimodule.asRestriction i, y.bimodule.asRestriction_h i _⟩

/-- Right action equals left action. -/
def Balanced (M : Morita.Bimodule A A) :=
  ∀ (z : Grassmann.BimoduleFiber M () ()) (a : ChainEnd A), Grassmann.rightAct M z a =
    Grassmann.leftAct M a z

namespace Balanced

open OAI.CategoryTheory.FilteredDG.EnvelopingModule

variable {M : Morita.Bimodule A A}

attribute [local irreducible] ChainComm.merge

lemma folds (h : FilteredEstimate.Balanced M)
    (k : ChainEnd (Morita.envelopingAlgebra A)) (z : Grassmann.BimoduleFiber M () ()) :
    Grassmann.leftAct (j := ()) (restrictEnveloping M) k z = Grassmann.leftAct M
      (ChainComm.merge A k) z := by
  refine tensorHom_ext (A := A.toCategory) (B := A.op.toCategory) (p := ((), ())) (q := ((), ()))
    (evenLinear_leftAct_left (P := restrictEnveloping M) (i := ()) (i' := ()) (j := ()) z)
    ((evenLinear_leftAct_left z).comp (ChainComm.merge_evenLinear A)) (fun a b => ?_) k
  simp only [ChainComm.merge_across, Grassmann.leftAct_mul]
  rw [← h z]
  exact lact_toLeftModule M a (Grassmann.unop b) z

end Balanced

open Charge.Diagonal

lemma ChainComm.diagonal_factors (h : ChainComm A) :
    diagonalClass A = graphClass (ho h.fold) ⋈ₘ (Morita.pointedCorepresentable A
        ()).toPointedAlgebraHom := by
  apply via_sp h.fold (marked A) (Morita.pointedCorepresentable A ()) (𝟙 A.complex) (WeakEq.id _)
  · exact DFunLike.congr_fun mapH_id _
  intro a z
  erw [Grassmann.map_id, Grassmann.map_id]
  have e : FilteredEstimate.Balanced A.diagonal := fun x y => h x y
  exact e.folds a z

namespace SymmetricLayers
variable {c : GradingBounds} (X : PointedCat c)

lemma base (h : GradedCommutative (PointedCat.total.obj X)) :
    ChainComm (PointedCat.weightZero.obj X) :=
  chainComm_iff.mpr fun {_ _ x y} hx hy =>
    Subtype.ext (h (x := x.val) (y := y.val)
      (((IndexedFiltered.filtration X () ()).weight 0).inclusion.preservesDegree hx) (((IndexedFiltered.filtration X () ()).weight 0).inclusion.preservesDegree hy))

lemma balance (h : GradedCommutative (PointedCat.total.obj X)) (w : Weight) :
    FilteredEstimate.Balanced (IndexedFiltered.weightBimodule X w) :=
  (swap_test ((IndexedFiltered.weightBimodule X w).pairRight () () ())
    ((IndexedFiltered.weightBimodule X w).pairLeft () () ())).mpr
    fun {_ _ x y} hx hy => Subtype.ext (h (x := x.val) (y := y.val)
      (((IndexedFiltered.filtration X () ()).weight w).inclusion.preservesDegree hx) (((IndexedFiltered.filtration X () ()).weight 0).inclusion.preservesDegree hy))

lemma layer (h : GradedCommutative (PointedCat.total.obj X)) (w : Weight) :
    (PointedCat.diagonalLayer X w).zeroMark =
      graphClass (ho (base X h).fold) ⋈ₘ (IndexedFiltered.column X () w).zeroMark := by
  let M := IndexedFiltered.weightBimodule X w
  apply via_sp (base X h).fold ⟨PointedCat.diagonalLayer X w, 0, Morita.Homogeneous.zero⟩
    ⟨IndexedFiltered.column X () w, 0, Morita.Homogeneous.zero⟩ (𝟙 (M.c () ())) (WeakEq.id _)
  · exact DFunLike.congr_fun mapH_id _
  intro a z
  erw [Grassmann.map_id, Grassmann.map_id]
  exact (balance X h w).folds a z

end SymmetricLayers

open Functor.Monoidal

variable {X Y : PointedCat .bigraded}

lemma symmetricLayers_unit : AdmitsCommutativeModel (𝟙_ (PointedCat .bigraded)) :=
  ⟨_, ⟨Iso.refl _⟩, chainComm_iff.mp (chainComm_unit.transfer
        (εIso (PointedCat.total (c := .bigraded))).symm)⟩

lemma symmetricLayers_tensor (hx : AdmitsCommutativeModel X) (hy : AdmitsCommutativeModel Y) :
    AdmitsCommutativeModel (X ⊗ Y) := by
  obtain ⟨U, ⟨i⟩, u⟩ := hx
  obtain ⟨V, ⟨j⟩, v⟩ := hy
  have := DerivedHom.tensor_isIso i.hom j.hom
  exact ⟨U ⊗ V, ⟨asIso (DerivedHom.tensor i.hom j.hom)⟩, chainComm_iff.mp
    (((chainComm_iff.mpr u).tensor (chainComm_iff.mpr v)).transfer
      (μIso PointedCat.total U V).symm)⟩

lemma symmetricLayers_iso (i : Ho.of X ≅ Ho.of Y) (hy : AdmitsCommutativeModel Y) :
    AdmitsCommutativeModel X := by
  obtain ⟨V, ⟨j⟩, v⟩ := hy
  exact ⟨V, ⟨i ≪≫ j⟩, v⟩

/-! ## Transport -/

variable {C D : Morita.DGAlgebra}

attribute [local irreducible] Morita.includeLeft Morita.includeRight

abbrev cohomologyMap (f : DerivedHom A B) := (quasiFunctorClass f).algebraMap

lemma cohomologyMap_comp (f : DerivedHom A B) (g : DerivedHom B C) (x) :
    cohomologyMap (f ≫ g) x = cohomologyMap g (cohomologyMap f x) := by
  rw [cohomologyMap, quasiFunctorClass_comp, Morita.AlgebraMorphismClass.comp_algebraMap]

lemma cohomologyMap_id (x) : cohomologyMap (𝟙 (Ho.of A)) x = x := by
  rw [cohomologyMap, quasiFunctorClass_id, Morita.AlgebraMorphismClass.id_algebraMap]

lemma cohomologyMap_first (f : DerivedHom A B) (g : DerivedHom C D) (x) :
    cohomologyMap (DerivedHom.tensor f g) ((Morita.includeLeft A C).ring x) =
      (Morita.includeLeft B D).ring (cohomologyMap f x) := by
  unfold cohomologyMap
  erw [← ((Represents.representative f).tensor (Represents.representative g)).ring,
      Morita.includeLeft_tensor,
    (Represents.representative f).ring]

lemma cohomologyMap_last (f : DerivedHom A B) (g : DerivedHom C D) (x) :
    cohomologyMap (DerivedHom.tensor f g) ((Morita.includeRight A C).ring x) =
      (Morita.includeRight B D).ring (cohomologyMap g x) := by
  unfold cohomologyMap
  erw [← ((Represents.representative f).tensor (Represents.representative g)).ring,
      Morita.includeRight_tensor,
    (Represents.representative g).ring]

abbrev opClass (x : Morita.AlgebraCohomology A) : Morita.AlgebraCohomology A.op :=
  Morita.toEnd x.val

lemma opClass_ho (f : A ⟶ B) (x) :
    cohomologyMap (DerivedHom.opp (ho f)) (opClass x) = opClass (cohomologyMap (ho f) x) := by
  unfold cohomologyMap
  rw [DerivedHom.opp_ho, ← (Represents.ho _).ring, ← (Represents.ho _).ring]
  change (Morita.toQuasiFunctor (Morita.DGAlgebra.opp.map f)).mapCohomology (opClass x).val =
    opClass (Morita.toEnd ((Morita.toQuasiFunctor f).mapCohomology x.val))
  rw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology]; rfl

lemma cohomologyMap_opClass (f : DerivedHom A B) : ∀ x,
    cohomologyMap (DerivedHom.opp f) (opClass x) = opClass (cohomologyMap f x) := by
  induction f using DerivedHom.induct with
  | arr f => exact opClass_ho f
  | @rev _ _ g w =>
    intro x
    have strict (y) :
        cohomologyMap (DerivedHom.opp w.isoHo.hom) (opClass y) = opClass (cohomologyMap w.isoHo.hom y) := by
      rw [WeakEq.isoHo_hom]; exact opClass_ho _ y
    have eq :
        cohomologyMap (DerivedHom.opp w.isoHo.hom) (opClass (cohomologyMap w.isoHo.inv x)) = opClass x := by
      rw [strict, ← cohomologyMap_comp, Iso.inv_hom_id, cohomologyMap_id]
    rw [← eq, ← cohomologyMap_comp, ← DerivedHom.opp_comp, Iso.hom_inv_id, DerivedHom.opp_id,
        cohomologyMap_id]
  | comp f g p q =>
    intro x
    rw [DerivedHom.opp_comp, cohomologyMap_comp, cohomologyMap_comp, p, q]

lemma enveloping_first (f : DerivedHom A B) (x) :
    cohomologyMap (env f) ((Morita.includeLeft _ _).ring x) = (Morita.includeLeft _ _).ring
      (cohomologyMap f x) :=
  cohomologyMap_first f (DerivedHom.opp f) x

lemma enveloping_last (f : DerivedHom A B) (x) :
    cohomologyMap (env f) ((Morita.includeRight _ _).ring (opClass x)) =
      (Morita.includeRight _ _).ring (opClass (cohomologyMap f x)) :=
  (cohomologyMap_last f (DerivedHom.opp f) (opClass x)).trans
    (congrArg _ (cohomologyMap_opClass f x))

variable {K₀ : Morita.DGAlgebra}

/-- Diagonal factorization over a copy of the base. -/
structure DiagonalFactorization (X : PointedCat .bigraded)
    (e : DerivedHom K₀ (PointedCat.weightZero.obj X)) where
  μ : DerivedHom (Morita.envelopingAlgebra K₀) K₀
  left x : cohomologyMap μ ((Morita.includeLeft _ _).ring x) = x
  right x : cohomologyMap μ ((Morita.includeRight _ _).ring (opClass x)) = x
  point : graphClass (env e) ⋈ₘ diagonalClass (PointedCat.weightZero.obj X) =
    graphClass (μ ≫ e) ⋈ₘ (Morita.pointedCorepresentable (PointedCat.weightZero.obj X) ()).toPointedAlgebraHom
  layer w :
    graphClass (env e) ⋈ₘ (PointedCat.diagonalLayer X w).zeroMark =
      graphClass (μ ≫ e) ⋈ₘ (IndexedFiltered.column X () w).zeroMark

lemma DiagonalFactorization.strict (h : GradedCommutative (PointedCat.total.obj X))
    (e : DerivedHom K₀ (PointedCat.weightZero.obj X)) [IsIso e] :
    Nonempty (DiagonalFactorization X e) := by
  let s := SymmetricLayers.base X h
  let m := ho s.fold
  let μ := (env e ≫ m) ≫ inv e
  have comp : μ ≫ e = env e ≫ m := by
    unfold μ
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨⟨μ, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    unfold μ m
    rw [cohomologyMap_comp, cohomologyMap_comp, enveloping_first]
    rw [show cohomologyMap (ho s.fold) ((Morita.includeLeft _ _).ring (cohomologyMap e x)) =
        cohomologyMap e x from s.fold_first _,
      ← cohomologyMap_comp, IsIso.hom_inv_id, cohomologyMap_id]
  · intro x
    unfold μ m
    rw [cohomologyMap_comp, cohomologyMap_comp, enveloping_last]
    rw [show cohomologyMap (ho s.fold) ((Morita.includeRight _ _).ring
          (opClass (cohomologyMap e x))) = cohomologyMap e x from
      s.fold_last _, ← cohomologyMap_comp, IsIso.hom_inv_id, cohomologyMap_id]
  · rw [s.diagonal_factors, comp, graphClass_comp, MarkedClass.assoc]
  · intro w
    rw [SymmetricLayers.layer X h, comp, graphClass_comp, MarkedClass.assoc]

lemma principal_iso (f : DerivedHom A B) [IsIso f] :
    (Morita.pointedCorepresentable A ()).toPointedAlgebraHom = graphClass f ⋈ₘ
      (Morita.pointedCorepresentable B ()).toPointedAlgebraHom := by
  let scalar (A : Morita.DGAlgebra) : Morita.scalarAlgebra ⟶ A := A.scalar ()
  have eq (A : Morita.DGAlgebra) :
      adjointClass (ho (scalar A)) = (Morita.pointedCorepresentable A ()).toPointedAlgebraHom :=
    adjointClass_ho _
  have u : ho (scalar B) ≫ inv f = ho (scalar A) := dm_unit_unique _ _
  rw [← eq, ← eq, ← u, adjointClass_comp, iso_adjointClass (inv f), IsIso.inv_inv]

lemma DiagonalFactorization.exists_symmetric_layers [HasCofModel (PointedCat .bigraded)]
    (h : AdmitsCommutativeModel X)
    (e : DerivedHom K₀ (PointedCat.weightZero.obj X)) [IsIso e] :
    Nonempty (DiagonalFactorization X e) := by
  obtain ⟨Y, ⟨j⟩, y⟩ := h
  let b := PointedCat.homotopical_weightZero.map j.hom
  have : IsIso b := (PointedCat.homotopical_weightZero.lift.mapIso j).isIso_hom
  obtain ⟨r⟩ := strict y (e ≫ b)
  refine ⟨⟨r.μ, r.left, r.right, ?_, ?_⟩⟩
  · rw [diagonalClass_iso b, principal_iso b, ← MarkedClass.assoc, ← MarkedClass.assoc,
      ← graphClass_comp, ← env_comp, ← graphClass_comp, Category.assoc, r.point]
  · intro w
    change _ = _ ⋈ₘ PointedCat.columnClass X w
    rw [PointedCat.diagonal_iso j, PointedCat.columnClass_iso j, ← MarkedClass.assoc,
        ← MarkedClass.assoc,
      ← graphClass_comp, ← env_comp, ← graphClass_comp, Category.assoc]
    exact r.layer w

end Jet.Handles.FilteredEstimate

end

end OAI.Geometry.ExoticSphere
