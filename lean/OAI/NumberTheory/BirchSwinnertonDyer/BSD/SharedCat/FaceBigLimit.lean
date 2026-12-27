module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Limits for infinite simplices

The positive simplex `co s X` on a block `s` is the limit over any directed
cover by subsets. Hence so is its homology group in any degree, provided those
limits are exact. This yields stabilization at arbitrary cardinal from
finite-block stabilization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

open Opposite HomologicalComplex
namespace BSD.SharedCat.FaceBig

universe w
variable {I : Type w} [LinearOrder I]
    {C : Type*} [Category* C]
    {J : Type*} [Preorder J]

/-- An increasing cover of a block. We encode full coverage by saying
every (nonempty) face lands in one member. -/
structure Cover (J : Type*) [Preorder J] (s : Set I) where
  val : J → Set I
  mono : Monotone val
  subset : ∀ j, val j ⊆ s
  cover : ∀ i : Face s, ∃ j, (i.val : Set I) ⊆ val j

set_option backward.isDefEq.respectTransparency false

namespace Cover

variable {s : Set I} (a : Cover J s) (X : Finset I ⥤ C)

section
variable [Preadditive C] [HasProducts.{w} C]

def tower : Jᵒᵖ ⥤ CochainComplex C ℤ where
  obj j := co (a.val j.unop) X
  map f := res X (a.mono (leOfHom f.unop))
  map_id _ := res_id _ _
  map_comp _ _ := (res_trans _ _ _).symm

def cone : Cone (a.tower X) where
  pt := co s X
  π :=
    { app := fun j => res X (a.subset j.unop)
      naturality := by
        intro j k f
        erw [Functor.const_obj_map, Category.id_comp]
        exact (res_trans X (a.subset j.unop) (a.mono (leOfHom f.unop))).symm }

lemma res_ext {A : C} {n : ℤ} {f g : A ⟶ (co s X).X n}
    (h : ∀ j, f ≫ (res X (a.subset j)).f n = g ≫ (res X (a.subset j)).f n) :
    f = g := by
  apply ext
  intro i _
  obtain ⟨j, hj⟩ := a.cover i
  have hi := res_π X (a.subset j) n ⟨i.val, hj, i.property.2⟩
  change _ = π s X n i at hi
  rw [← hi, ← Category.assoc, h, Category.assoc]

lemma exists_lift [IsDirectedOrder J] {A : C} (n : ℤ)
    (p : ∀ j, A ⟶ (co (a.val j) X).X n)
    (hp : ∀ j k (h : j ≤ k), p k ≫ (res X (a.mono h)).f n = p j) :
    ∃ f : A ⟶ (co s X).X n, ∀ j, f ≫ (res X (a.subset j)).f n = p j := by
  choose k hk using a.cover
  refine ⟨lift s X n (fun i _ => p (k i) ≫ π _ X n ⟨i.val, hk i, i.property.2⟩), ?_⟩
  intro j
  apply ext
  intro i hi
  obtain ⟨l, hj, hl⟩ := exists_ge_ge j (k (sub (a.subset j) i))
  erw [Category.assoc, res_π, lift_π _ _ _ _ (sub (a.subset j) i) hi,
    ← hp _ _ hl,
    Category.assoc, res_π, ← hp _ _ hj, Category.assoc, res_π]
  rfl

def isLimit [IsDirectedOrder J] : IsLimit (a.cone X) := by
  refine isLimitOfEval _ _ fun n => ?_
  let ex (c : Cone (a.tower X ⋙ eval C _ n)) :=
    a.exists_lift X n (fun j => c.π.app (op j))
      (fun _ _ h => c.w (homOfLE h).op)
  exact
    { lift := fun c => (ex c).choose
      fac := fun c j => (ex c).choose_spec j.unop
      uniq := fun c _ h => a.res_ext X fun j =>
        (h (op j)).trans ((ex c).choose_spec j).symm }

end

variable [Abelian C] [HasProducts.{w} C] [IsDirectedOrder J]
  [HasLimitsOfShape Jᵒᵖ C] [HasExactLimitsOfShape Jᵒᵖ C]

lemma exists_homology_limit (n : ℤ) : Nonempty
    (IsLimit ((homologyFunctor C _ n).mapCone (a.cone X))) := by
  have := HomologyLimit.preserves_of_exact
    (C := C) (J := Jᵒᵖ) (c := ComplexShape.up ℤ) n
  exact ⟨isLimitOfPreserves _ (a.isLimit _)⟩

def homologyLimit (n : ℤ) :
    IsLimit ((homologyFunctor C _ n).mapCone (a.cone X)) :=
  (a.exists_homology_limit X n).some

lemma homology_ext (n : ℤ) {A : C} {f g : A ⟶ (co s X).homology n}
    (h : ∀ j, f ≫ homologyMap (res X (a.subset j)) n =
        g ≫ homologyMap (res X (a.subset j)) n) : f = g :=
  (a.homologyLimit X n).hom_ext (fun j => h j.unop)

/-- Finite-stage stabilization implies limit stabilization. -/
lemma stabilize (n : ℤ) (j : J)
    (h : ∀ k (hk : j ≤ k), QuasiIsoAt (res X (a.mono hk)) n) :
    QuasiIsoAt (res X (a.subset j)) n := by
  have : Nonempty J := ⟨j⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have he : (a.tower X ⋙ homologyFunctor C _ n).IsEventuallyConstantTo (op j) :=
    fun k f => (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h _ (leOfHom f.unop))
  exact he.isIso_π_of_isLimit (a.homologyLimit X n)

lemma exact (n : ℤ) (h : ∀ j, (co (a.val j) X).ExactAt n) :
    (co s X).ExactAt n := by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact a.homology_ext X n fun j =>
    ((exactAt_iff_isZero_homology _ _).mp (h j)).eq_of_tgt _ _

end Cover

/-! ## Cover by finite subsets -/

abbrev Subs (s : Set I) := {i : Finset I // (i : Set I) ⊆ s}

instance (s : Set I) : IsDirectedOrder (Subs s) where
  directed i j := ⟨⟨i.val ∪ j.val, by rw [Finset.coe_union]; exact Set.union_subset i.property j.property⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩

instance (s : Set I) : Nonempty (Subs s) := ⟨⟨∅, by simp⟩⟩

def subsCover (s : Set I) : Cover (Subs s) s where
  val i := i.val
  mono _ _ h := Finset.coe_subset.mpr h
  subset i := i.property
  cover a := ⟨⟨a.val, a.property.1⟩, le_rfl⟩

variable [Abelian C] [HasProducts.{w} C] {s t : Set I}
    [HasLimitsOfShape (Subs s)ᵒᵖ C] [HasExactLimitsOfShape (Subs s)ᵒᵖ C]
    (X : Finset I ⥤ C)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

lemma stabilize_fin (n : ℤ) (i : Finset I) (hi : (i : Set I) ⊆ s)
    (h : ∀ k : Finset I, (k : Set I) ⊆ s → ∀ hk : i ⊆ k,
        QuasiIsoAt ((faceRes (C := C) 0 hk).app X) n) :
    QuasiIsoAt (res X hi) n :=
  (subsCover s).stabilize X n ⟨i, hi⟩ (fun k => h _ k.property)

variable [HasLimitsOfShape (Subs t)ᵒᵖ C] [HasExactLimitsOfShape (Subs t)ᵒᵖ C]

lemma stabilize (n : ℤ) (hst : t ⊆ s) (i : Finset I) (hi : (i : Set I) ⊆ t)
    (h : ∀ k : Finset I, (k : Set I) ⊆ s → ∀ hk : i ⊆ k,
        QuasiIsoAt ((faceRes (C := C) 0 hk).app X) n) :
    QuasiIsoAt (res X hst) n := by
  have := stabilize_fin X n i hi fun k hk => h k (hk.trans hst)
  have : QuasiIsoAt (res X hst ≫ res X hi) n := by
    rw [res_trans]
    exact stabilize_fin X n i _ h
  exact quasiIsoAt_of_comp_right _ (res X hi) n

end BSD.SharedCat.FaceBig

namespace BSD.SharedCat

universe w
variable {I : Type w} {C : Type*} [Category* C] [Abelian C]
    [HasProducts.{w} C] [AB4StarOfSize.{w} C]

lemma Cell.cochain_ses [Preorder I] (c : Cell I)
    {X Y Z : I ⥤ C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES (c.cochainMap f) (c.cochainMap g) := by
  have := c.cochain_preserves_finite_colimits (C := C)
  exact (IsSES.of_app h).map c.cochainFunctor

lemma FaceBig.ses [LinearOrder I] (s : Set I)
    {X Y Z : Finset I ⥤ C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ i : Face s, IsSES (f.app i.val) (g.app i.val)) :
    IsSES ((functor s).map f) ((functor s).map g) :=
  (cell s).cochain_ses (Functor.whiskerLeft (incl s) f)
    (Functor.whiskerLeft (incl s) g) h

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
