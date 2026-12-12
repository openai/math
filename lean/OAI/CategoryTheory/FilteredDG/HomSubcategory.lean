import OAI.CategoryTheory.FilteredDG.TensorProduct

/-!
The subcategories defined by stage zero, weight zero and their intersection inherit monoidal
structures under suitable tensor closure conditions.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace ChangeBounds

open _root_.CategoryTheory MonoidalCategory BraidedCategory

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
variable [MonoidalCategory C] [SymmetricCategory C]
open Functor.LaxMonoidal

structure LaxSubfunctor {F G : C ⥤ D} [G.LaxBraided] (i : F ⟶ G) where
  mono (X) : Mono (i.app X)
  unitMap : 𝟙_ D ⟶ F.obj (𝟙_ C)
  mul (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)
  unitMap_incl : unitMap ≫ i.app _ = ε G
  mul_i (X Y) : mul X Y ≫ i.app _ = (i.app X ⊗ₘ i.app Y) ≫ μ G X Y

namespace LaxSubfunctor

variable {F G : C ⥤ D} [G.LaxBraided] {i : F ⟶ G} (s : LaxSubfunctor i)

include s in
lemma cancel_mono {Z : D} {X} {f g : Z ⟶ F.obj X} (h : f ≫ i.app X = g ≫ i.app X) : f = g := by
  have := s.mono X
  exact (_root_.CategoryTheory.cancel_mono _).mp h

lemma through (X Y : C) {Z} (f : X ⊗ Y ⟶ Z) :
    s.mul X Y ≫ F.map f ≫ i.app _ =
      (i.app X ⊗ₘ i.app Y) ≫ μ G X Y ≫ G.map f := by
  rw [i.naturality, ← Category.assoc, s.mul_i, Category.assoc]

abbrev lax : F.LaxBraided where
  ε := s.unitMap
  μ := s.mul
  μ_natural_left f X := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, s.mul_i, whiskerRight_comp_tensorHom_assoc, i.naturality,
      ← tensorHom_comp_whiskerRight_assoc, μ_natural_left]
  μ_natural_right X f := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, s.mul_i, whiskerLeft_comp_tensorHom_assoc, i.naturality,
      ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right]
  associativity X Y Z := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, whiskerRight_comp_tensorHom_assoc, s.mul_i,
      ← tensorHom_comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity,
      associator_naturality_assoc, s.mul_i,
      tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom_assoc, s.mul_i]

  left_unitality X := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, whiskerRight_comp_tensorHom_assoc, unitMap_incl,
      tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]
  right_unitality X := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, whiskerLeft_comp_tensorHom_assoc, unitMap_incl,
      tensorHom_def, Category.assoc, ← right_unitality, rightUnitor_naturality]
  braided X Y := by
    apply s.cancel_mono
    simp only [Category.assoc]
    rw [s.through, Functor.LaxBraided.braided, braiding_naturality_assoc, s.mul_i]

lemma isMonoidal : letI := s.lax; NatTrans.IsMonoidal i :=
  letI := s.lax
  ⟨s.unitMap_incl, s.mul_i⟩

end LaxSubfunctor
end ChangeBounds

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}
namespace HomSubcategory
open ChangeBounds FilteredCat

variable {c : GradingBounds} (D : HomSubcategory c)

def TensorClosed : Prop :=
  ∀ (A B : FilteredCat c) (i j : A.Obj × B.Obj) x y,
    x ∈ (D.part A i.1 j.1).σ → y ∈ (D.part B i.2 j.2).σ →
    (FilteredCat.tensorTruncation A B i j).proj ((product _ _).e x y) ∈
      (D.part (A ⊗ B) i j).σ

lemma incl_mono (A : FilteredCat c) : Mono (D.incl.app A) :=
  ⟨fun _ _ h => (D.slice A).ext (fun a => DGCat.obj_congr h a) h⟩

abbrev unitMap : 𝟙_ DG.DGCat ⟶ D.subcategoryFunctor.obj (𝟙_ (FilteredCat c)) :=
  DGCat.point ()

lemma unitMap_i :
    D.unitMap ≫ D.incl.app _ = 𝟙 _ :=
  DGCat.unit_ext rfl

abbrev unitMapInverseData : InverseData D.unitMap :=
  ⟨D.incl.app _, D.unitMap_i, by
    have := D.incl_mono (𝟙_ (FilteredCat c))
    apply (cancel_mono (D.incl.app (𝟙_ (FilteredCat c)))).mp
    rw [Category.assoc, unitMap_i, Category.id_comp]
    rfl⟩

variable {D}

abbrev TensorClosed.mul (h : D.TensorClosed) (A B : FilteredCat c) :
    D.subcategoryFunctor.obj A ⊗ D.subcategoryFunctor.obj B ⟶ D.subcategoryFunctor.obj (A ⊗ B) :=
  (D.slice (A ⊗ B)).lift
    ((D.incl.app A ⊗ₘ D.incl.app B) ≫ tensorComparison A B) id (fun _ => rfl) (by
      intro i j z
      induction z using Tensor.induction with
      | _zero => rw [map_zero]; exact zero_mem _
      | _add a b x y => rw [map_add]; exact add_mem x y
      | _prod x y => exact h A B i j x.val y.val x.property y.property)

abbrev TensorClosed.laxSubfunctor (h : D.TensorClosed) : LaxSubfunctor D.incl :=
  ⟨D.incl_mono, D.unitMap, h.mul, D.unitMap_i, fun _ _ => rfl⟩

abbrev TensorClosed.lax (h : D.TensorClosed) : D.subcategoryFunctor.LaxBraided :=
  h.laxSubfunctor.lax

private lemma tensor_injective {f : U ⟶ X} {g : V ⟶ Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f ⊗ₘ g) := by
  obtain ⟨a, ha⟩ := f.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨b, hb⟩ := g.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  suffices Function.LeftInverse (TensorProduct.map a b) (f ⊗ₘ g) from this.injective
  intro x
  change ((TensorProduct.map a b).comp (TensorProduct.map f.map g.map)) x = x
  rw [← TensorProduct.map_comp, ha, hb, TensorProduct.map_id]
  rfl

variable (D)

abbrev tensorPiece (A B : FilteredCat c) (i j : A.Obj × B.Obj) :
    (D.part A i.1 j.1).S ⊗ (D.part B i.2 j.2).S ⟶
      A.underlying.homComplex i.1 j.1 ⊗ B.underlying.homComplex i.2 j.2 :=
  Tensor.map (D.part A i.1 j.1).inclusion (D.part B i.2 j.2).inclusion

def TensorPieceRange (A B : FilteredCat c) (i j : A.Obj × B.Obj) :=
  LinearMap.range (D.tensorPiece A B i j).map

lemma pair_in_range (A B : FilteredCat c) (i j : A.Obj × B.Obj) {x y}
    (hx : x ∈ (D.part A i.1 j.1).σ) (hy : y ∈ (D.part B i.2 j.2).σ) :
    (product _ _).e x y ∈ D.TensorPieceRange A B i j :=
  ⟨(product (D.part A i.1 j.1).S (D.part B i.2 j.2).S).e
    ⟨x, hx⟩ ⟨y, hy⟩, rfl⟩

structure TensorCompatible : Prop where
  tensorClosed : D.TensorClosed
  recover (A B : FilteredCat c) (i j : A.Obj × B.Obj) (x y) :
    x ∈ (D.part A i.1 j.1).σ → y ∈ (D.part B i.2 j.2).σ →
    (FilteredCat.tensorTruncation A B i j).sectionMap ((FilteredCat.tensorTruncation A B i j).proj ((product _ _).e x y)) =
      (product _ _).e x y
  span (A B : FilteredCat c) (i j : A.Obj × B.Obj) (z) :
    z ∈ (D.part (A ⊗ B) i j).σ →
    (FilteredCat.tensorTruncation A B i j).sectionMap z ∈ D.TensorPieceRange A B i j

variable {D}

lemma TensorCompatible.bij (h : D.TensorCompatible) (A B : FilteredCat c) (i j : A.Obj × B.Obj) :
    Function.Bijective ((h.tensorClosed.mul A B).map i j) := by
  let f := D.tensorPiece A B i j
  let s := FilteredCat.tensorTruncation A B i j
  have k (z) : s.sectionMap (s.proj (f z)) = f z := by
    induction z using Tensor.induction with
    | _zero => simp
    | _add a b x y => rw [map_add, map_add, map_add, x, y]
    | _prod x y => exact h.recover A B i j x.val y.val x.property y.property
  constructor
  · intro x y e
    have hf : Function.Injective f :=
      tensor_injective Subtype.val_injective Subtype.val_injective
    apply hf
    rw [← k, ← k y]
    exact congrArg (fun z => s.sectionMap z.val) e
  · intro z
    obtain ⟨x, hx⟩ := h.span A B i j z.val z.property
    exact ⟨x, Subtype.ext ((congrArg s.proj hx).trans (s.split z.val))⟩

abbrev TensorCompatible.mulInverseData (h : D.TensorCompatible) (A B : FilteredCat c) :
    InverseData (h.tensorClosed.mul A B) :=
  dgInverseData _ (Equiv.refl _) (fun _ => rfl)
    (fun i j => InverseData.ofIso ((Chains.iso_iff _).mpr (h.bij A B i j)))

abbrev TensorCompatible.strong (h : D.TensorCompatible) : D.subcategoryFunctor.Braided :=
  letI := h.tensorClosed.lax
  toBraided _ D.unitMapInverseData h.mulInverseData

end HomSubcategory

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration X) (Q : WeightFiltration Y)

lemma stage_weight_induction (n : ℕ) {motive : X → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (wage : ∀ w x, x ∈ P.F n → x ∈ P.weightSpace w → motive x) :
    ∀ x, x ∈ P.F n → motive x :=
  fun x hx => P.stage_induction n (motive := fun x => motive x.val) zero
    (fun _ _ => add _ _) (fun w x => wage w _ x.property) ⟨x, hx⟩

lemma convolution_piece_induction (n : ℕ) (w) {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (pair : ∀ i j, i+j ≤ n → ∀ u v, u+v = w →
      ∀ x y, x ∈ P.F i → x ∈ P.weightSpace u → y ∈ Q.F j → y ∈ Q.weightSpace v →
        motive ((product X Y).e x y))
    (z) (hz : z ∈ (P.convolution Q).F n) (hw : z ∈ (P.convolution Q).weightSpace w) : motive z := by
  rw [← (P.convolution Q).component_of hw]
  clear hw
  revert z
  refine P.tensorStage_ind Q n (by simpa) (fun _ _ a b => by rw [map_add]; exact add _ _ a b) ?_
  intro i j hij x y hx hy
  revert x
  refine P.stage_weight_induction i (by simpa)
    (fun _ _ a b => by rw [map_add, LinearMap.add_apply, map_add]; exact add _ _ a b) ?_
  intro u x hx ku
  revert y
  refine Q.stage_weight_induction j (by simpa)
    (fun _ _ a b => by rw [map_add, map_add]; exact add _ _ a b) ?_
  intro v y hy kv
  have h := P.product_mem_convolution_eigenspace Q ku kv
  by_cases e : u+v = w
  · subst w; rw [component_of _ h]; exact pair i j hij u v rfl x y hx ku hy kv
  · rw [component_complementWeight _ h e]; exact zero

end WeightFiltration

variable {c : GradingBounds}

namespace FilteredCat

lemma tensorTruncation_stageZero (A B : FilteredCat c) (i j : A.Obj × B.Obj) (z)
    (hz : z ∈ ((A ⊗ B).filtration i j).F 0) :
    (tensorTruncation A B i j).sectionMap z ∈
      ((A.filtration i.1 j.1).convolution (B.filtration i.2 j.2)).F 0 := by
  by_cases h : c.AtCutoff 0
  · rw [WeightFiltration.convolution_full ((A.fits ..).top h) ((B.fits ..).top h)]
    trivial
  · exact (tensorTruncation A B i j).section_mem h hz

end FilteredCat

namespace HomSubcategory
open FilteredCat

lemma stageZero_tensorClosed : (HomSubcategory.stageZero c).TensorClosed :=
  fun A B i j _ _ hx hy =>
    (tensorTruncation A B i j).filteredMap.mem
      (WeightFiltration.product_mem_convolution _ _ (show 0+0 ≤ 0 by decide) hx hy)

lemma stageZero_tensorCompatible [c.AddClosed] : (HomSubcategory.stageZero c).TensorCompatible where
  tensorClosed := stageZero_tensorClosed
  recover A B i j x y _ _ :=
    DFunLike.congr_fun ((tensorTruncation A B i j).cancel
      ((A.fits ..).convolution_mask (B.fits ..))) _
  span A B i j z hz := by
    refine WeightFiltration.tensorStage_ind _ _ 0
      (motive := (· ∈ (HomSubcategory.stageZero c).TensorPieceRange A B i j))
      (zero_mem _) (fun _ _ => add_mem) ?_ _ (tensorTruncation_stageZero A B i j z hz)
    intro n m h x y hx hy
    obtain ⟨rfl,rfl⟩ : n=0 ∧ m=0 := by omega
    exact (HomSubcategory.stageZero c).pair_in_range A B i j hx hy

private lemma eigenspace_zero {u v : Weight} (e : u + v = 0) :
    u = 0 ∧ v = 0 := by
  have a : u.1 + v.1 = 0 := congrArg Prod.fst e
  have b : u.2 + v.2 = 0 := congrArg Prod.snd e
  constructor <;> ext <;> simp <;> omega

lemma weightZero_tensorCompatible : (HomSubcategory.weightZero c).TensorCompatible where
  tensorClosed := fun A B i j _ _ hx hy =>
    (tensorTruncation A B i j).filteredMap.eigenspace
      (WeightFiltration.product_mem_convolution_eigenspace _ _ (u := 0) (v := 0) hx hy)
  recover A B i j _ _ hx hy :=
    (tensorTruncation A B i j).leftInvOnWeights c.zero_mem
      (WeightFiltration.product_mem_convolution_eigenspace _ _ (u := 0) (v := 0) hx hy)
  span A B i j z hz := by
    refine WeightFiltration.convolution_eigenspace_induction _ _ 0
      (motive := (· ∈ (HomSubcategory.weightZero c).TensorPieceRange A B i j))
      (zero_mem _) (fun _ _ => add_mem) ?_ _
      ((tensorTruncation A B i j).preservesWeights.eigenspace hz)

    intro u v e x y hx hy
    obtain ⟨rfl, rfl⟩ := eigenspace_zero e
    exact (HomSubcategory.weightZero c).pair_in_range A B i j hx hy

lemma zeroPiece_tensorCompatible : (HomSubcategory.zeroPiece c).TensorCompatible where
  tensorClosed := fun A B i j x y hx hy =>
    ⟨stageZero_tensorClosed A B i j x y hx.1 hy.1, weightZero_tensorCompatible.tensorClosed A B i j x y hx.2 hy.2⟩
  recover A B i j x y hx hy :=
    weightZero_tensorCompatible.recover A B i j x y hx.2 hy.2
  span A B i j z hz := by
    refine WeightFiltration.convolution_piece_induction _ _ 0 0
      (motive := (· ∈ (HomSubcategory.zeroPiece c).TensorPieceRange A B i j))
      (zero_mem _) (fun _ _ => add_mem) ?_ _
      (tensorTruncation_stageZero A B i j z hz.1)
      ((tensorTruncation A B i j).preservesWeights.eigenspace hz.2)
    intro n m h u v e x y hx ku hy kv
    obtain ⟨rfl,rfl⟩ : n=0 ∧ m=0 := by omega
    obtain ⟨rfl, rfl⟩ := eigenspace_zero e
    exact (HomSubcategory.zeroPiece c).pair_in_range A B i j ⟨hx, ku⟩ ⟨hy, kv⟩

end HomSubcategory

namespace FilteredCat

instance : (stageZero c).LaxBraided :=
  HomSubcategory.stageZero_tensorClosed.lax

instance [c.AddClosed] : (stageZero c).Braided :=
  HomSubcategory.stageZero_tensorCompatible.strong

instance : (weightZero c).Braided :=
  HomSubcategory.weightZero_tensorCompatible.strong

instance : (zeroPiece c).Braided :=
  HomSubcategory.zeroPiece_tensorCompatible.strong

lemma weightZero_isMonoidal :
    NatTrans.IsMonoidal (show weightZero c ⟶ total c from (HomSubcategory.weightZero c).incl) :=
  HomSubcategory.weightZero_tensorCompatible.tensorClosed.laxSubfunctor.isMonoidal

lemma zeroPiece_isMonoidal :
    NatTrans.IsMonoidal (show zeroPiece c ⟶ total c from (HomSubcategory.zeroPiece c).incl) :=
  HomSubcategory.zeroPiece_tensorCompatible.tensorClosed.laxSubfunctor.isMonoidal

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
