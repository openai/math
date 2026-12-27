module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Double

/-!
# Hereditary exactness on a sparse uncountable set

The polarization result is for tail subquotients. The tail convention
is convenient in proofs, and there's also an immediate application to
any uncountable set of axes: change the ambient indexing set to that
one. This file supplies that application in a convenient form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}

/-- Serre closure for ring objects. In particular we allow finite sums
(start with zero, use split extensions) and subquotients. -/
inductive Grown (P : RObj R C → Prop) : RObj R C → Prop
  | atom {X : RObj R C} (h : P X) : Grown P X
  | zero {X : RObj R C} (h : IsZero X.X) : Grown P X
  | extension {X Y Z : RObj R C} (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsSES i.hom p.hom) :
      Grown P X → Grown P Z → Grown P Y
  | sub {X Y : RObj R C} (i : X ⟶ Y) (h : Mono i.hom) : Grown P Y → Grown P X
  | quot {X Y : RObj R C} (p : X ⟶ Y) (h : Epi p.hom) : Grown P X → Grown P Y

namespace Sparse

variable {A : Set I}

def wide (s : Set A) : Set I := Subtype.val '' s

lemma sub (s : Set A) : wide s ⊆ A := by
  rintro _ ⟨x,h,rfl⟩; exact x.property

lemma disj {s t : Set A} (h : Disjoint s t) : Disjoint (wide s) (wide t) :=
  h.image Subtype.val_injective.injOn Set.subset_union_left Set.subset_union_right

@[instance_reducible]
def ambient (σ : Supports I R) (A : Set I) : Supports A R where
  R s := σ.R (wide s)
  mono _ _ h := σ.mono (Set.image_mono h)
  commute h := σ.commute (disj h)

def block (a : Block A) : Block I :=
  ⟨wide a.s,a.countable.image _,a.infinite.image Subtype.val_injective.injOn⟩

lemma exists_block (b : Block I) (h : b.s ⊆ A) : ∃ a : Block A, block a = b := by
  let s : Set A := Subtype.val ⁻¹' b.s
  have e : wide s = b.s := Set.image_preimage_eq_of_subset (by simpa)
  have hi : s.Infinite := by
    intro hf; exact b.infinite (e ▸ show (wide s).Finite from hf.image _)
  exact ⟨⟨s,b.countable.preimage Subtype.val_injective, hi⟩,Block.ext e⟩

@[instance_reducible]
def localize (S : Series σ) (A : Set I) : Series (ambient σ A) where
  K a := S.K (block a)
  lo a := S.lo (block a)
  below a := S.below (block a)
  trans _ _ _ := 0

instance (S : Series σ) [S.Bond C] : (localize S A).Bond C where
  relate a b h j := by
    obtain ⟨u⟩ := Series.Bond.relate (S:=S) (C:=C) (block a) (block b) (disj h) j
    have le : (block a).s ∪ (block b).s ⊆ wide (a.s ∪ b.s) :=
      Set.union_subset (Set.image_mono Set.subset_union_left)
        (Set.image_mono Set.subset_union_right)
    exact ⟨Functor.isoWhiskerLeft (RObj.restrict (σ.incl le)) u⟩

open scoped Classical in
def act (X : RObj (σ.R A) C) : Act (ambient σ A) X.X :=
  ⟨fun r => if h : r ∈ σ.R A then X.act ⟨r,h⟩ else 0⟩

variable (X : RObj (σ.R A) C)

lemma valid (t) : (act X).Valid t := by
  refine ⟨Eventually.of_forall fun s => ?_⟩
  have g := σ.mono (sub s)
  refine ⟨?_,fun h h' => ?_,fun h h' => ?_⟩
  · simp [act]; exact X.act_one
  · simp only [act,_root_.dite_eq_left (g h),_root_.dite_eq_left (g h'),_root_.dite_eq_left (g (add_mem h h'))]
    exact X.act_add ⟨_,g h⟩ ⟨_,g h'⟩
  · simp only [act,_root_.dite_eq_left (g h),_root_.dite_eq_left (g h'),_root_.dite_eq_left (g (mul_mem h h'))]
    exact X.act_mul ⟨_,g h⟩ ⟨_,g h'⟩

lemma eqv {X Y : RObj (σ.R A) C} (f : X ⟶ Y) : (act X).Eqv (act Y) ∅ f.hom := by
  refine ⟨Supports.scalars_iff.mpr <| Eventually.of_forall fun s _ h => ?_⟩
  simp only [act,_root_.dite_eq_left (σ.mono (sub s) h)]
  exact f.comm _

variable [Uncountable A] (S : Series σ) [S.Bond C]

lemma compare_fExt (m : Mass C) (b : Block I) (h : b.s ⊆ A) (j : ℤ) :
    (localize S A).fExt m (act X) j = m.ext ((S.H b j).obj (σ.res X h)) := by
  obtain ⟨a,rfl⟩ := exists_block b h
  rw [(localize S A).fExt_H m (valid X a.s)]
  let e : (valid X a.s).obj ≅ σ.res X h := RObj.isoMk (Iso.refl _) (by
    intro r
    change act X r ≫ 𝟙 _ = 𝟙 _ ≫ X.act _
    rw [Category.id_comp,Category.comp_id]
    simp only [act,_root_.dite_eq_left (σ.mono h r.property)]
    rfl)
  exact m.ext.len_iso ((S.H (block a) j).mapIso e)

end Sparse

namespace Series

open Sparse

variable (S : Series σ) [S.Bond C]

theorem hereditary (m : Mass C) {A : Set I} [Uncountable A]
    {P : RObj (σ.R A) C → Prop}
    (atoms : ∀ X, P X → m.Finite X.X ∧
      ∃ b h, ∀ j, m.ext ((S.H b j).obj (σ.res X h)) = 0)
    {X} (g : Grown P X)
    (b : Block I) (h : b.s ⊆ A) (j : ℤ) :
    m.ext ((S.H b j).obj (σ.res X h)) = 0 := by
  rw [← compare_fExt]
  suffices ex : (localize S A).Exact m (act X) from ex.van j
  induction g with
  | atom hx =>
    obtain ⟨t,a,ha,v⟩ := atoms _ hx
    exact ⟨valid _ _, t, fun i => (compare_fExt _ S m a ha i).trans (v i)⟩
  | zero hx =>
    exact (localize S A).exact_of_zero m (valid _ _) (m.ext.len_of_isZero hx)
  | extension i p h _ _ x z =>
    exact .mid (.of (eqv i) (eqv p) h) (valid _ _) x z
  | sub i _ _ y => exact y.mono (eqv i)
  | quot p _ _ x => exact x.epi (eqv p)

end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
