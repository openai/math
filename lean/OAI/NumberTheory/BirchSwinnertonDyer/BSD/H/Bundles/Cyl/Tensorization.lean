module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Tensorization problem with retained cuts
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat

variable {R A : Type u}
  [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
  [SmallCategory A] [Abelian A]
  {F : R ⥤ A}
  {X Y Z X' Y' Z' : R}

namespace Cyl

variable [Length A] (c : Cyl F)

/-- The cuts which should be retained in tensorization. It is enough to
state closure under lattice operations, pullback and cylinders. The rectangle
law on these cuts is what makes them into a *tensor* family. -/
structure Retains (K : ∀ X : R, Set (Subobject (F.obj X))) : Prop where
  closed (X : R) : IsClosed (K X)
  bot (X : R) : ⊥ ∈ K X
  top (X : R) : ⊤ ∈ K X
  sup {X : R} {a b} : a ∈ K X → b ∈ K X → a ⊔ b ∈ K X
  inf {X : R} {a b} : a ∈ K X → b ∈ K X → a ⊓ b ∈ K X
  pull {X Y : R} (f : X ⟶ Y) {b} : b ∈ K Y → b.pull (F.map f) ∈ K X
  left {X : R} (Y : R) {a} : a ∈ K X → c.left Y a ∈ K _
  len_unit : len (F.obj (𝟙_ R)) = 1
  size_rect {X Y : R} {a b} : a ∈ K X → b ∈ K Y →
    size (c.rect a b) = size a * size b

variable [Preadditive R]

/-- Tensor structure reconstruction. The theorem on retained cuts will realize
exactly those cuts via a tensorization. -/
structure Tensorization where
  G : Type u
  [cat : SmallCategory G]
  [abelian : Abelian G]
  [monoidal : MonoidalCategory G]
  [symmetric : SymmetricCategory G]
  [tensorExact : TensorExact G]
  [length : Length G]
  [multiplicative : Length.Multiplicative G]
  [complete : Length.Complete G]

  E : R ⥤ G
  [additive : E.Additive]
  [braided : E.Braided]
  subquot (Z : G) : ∃ (X : R) (W : G) (i : W ⟶ E.obj X) (p : W ⟶ Z), Mono i ∧ Epi p

  π : G ⥤ A
  [lex : PreservesFiniteLimits π]
  [rex : PreservesFiniteColimits π]
  len_π : π.LenPres
  e : E ⋙ π ≅ F

  compat_left {X : R} (Y : R) (a : Subobject (E.obj X)) :
    ((leftCut E Y a).fmap π).push (e.hom.app _) =
      c.left Y ((a.fmap π).push (e.hom.app _))
  compat_right (X : R) {Y : R} (b : Subobject (E.obj Y)) :
    ((rightCut E X b).fmap π).push (e.hom.app _) =
      c.right X ((b.fmap π).push (e.hom.app _))

namespace Tensorization

attribute [instance] cat abelian monoidal symmetric tensorExact length
  multiplicative complete additive braided lex rex

variable {c} (T : c.Tensorization)

instance : T.π.Additive := T.π.additive_of_preserves_binary_products
instance : T.π.Faithful := T.len_π.faithful

/-- Component of realization. -/
def iso (X : R) : T.π.obj (T.E.obj X) ≅ F.obj X := T.e.app X

@[reassoc]
lemma iso_naturality (f : X ⟶ Y) :
    T.π.map (T.E.map f) ≫ (T.iso Y).hom = (T.iso X).hom ≫ F.map f :=
  T.e.hom.naturality f

lemma len_obj (X : R) : len (T.E.obj X) = len (F.obj X) :=
  (T.len_π _).symm.trans (len_iso (T.iso X))

/-- Realized cut. -/
def cut (a : Subobject (T.E.obj X)) : Subobject (F.obj X) :=
  (a.fmap T.π).push (T.iso X).hom

/-- Realizable cuts. -/
def cuts (X : R) : Set (Subobject (F.obj X)) :=
  Set.range T.cut

lemma cut_leftCut (Y : R) (a : Subobject (T.E.obj X)) :
    T.cut (leftCut T.E Y a) = c.left Y (T.cut a) :=
  T.compat_left ..

lemma cut_rightCut (X : R) (b : Subobject (T.E.obj Y)) :
    T.cut (rightCut T.E X b) = c.right X (T.cut b) :=
  T.compat_right ..

lemma size_cut (a : Subobject (T.E.obj X)) : size (T.cut a) = size a := by
  rw [cut, size_push_of_mono, T.len_π.size_fmap]

@[simp]
lemma cut_top : T.cut (X := X) ⊤ = ⊤ := by
  rw [cut, Subobject.fmap_top, Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

@[simp]
lemma cut_bot : T.cut (X := X) ⊥ = ⊥ := by
  rw [cut, Subobject.fmap_bot, Subobject.push_bot]

lemma cut_inf (a b : Subobject (T.E.obj X)) :
    T.cut (a ⊓ b) = T.cut a ⊓ T.cut b := by
  simp only [cut, Subobject.fmap_inf, Subobject.push_inf]

lemma cut_sup (a b : Subobject (T.E.obj X)) :
    T.cut (a ⊔ b) = T.cut a ⊔ T.cut b := by
  simp only [cut, Subobject.fmap_sup, Subobject.push_sup]

lemma isometry_cut : Isometry (T.cut (X := X)) := Isometry.of_dist_eq fun a b => by
  rw [LengthLattice.dist_eq, ← cut_sup, ← cut_inf, size_cut, size_cut, LengthLattice.dist_eq]

lemma cut_injective : Function.Injective (T.cut (X := X)) := T.isometry_cut.injective

@[simp]
lemma cut_le_cut {a b : Subobject (T.E.obj X)} : T.cut a ≤ T.cut b ↔ a ≤ b := by
  rw [← inf_eq_left, ← cut_inf, T.cut_injective.eq_iff, inf_eq_left]

lemma cut_mono : Monotone (T.cut (X := X)) := fun _ _ h ↦ T.cut_le_cut.mpr h

lemma cut_push (f : X ⟶ Y) (a : Subobject (T.E.obj X)) :
    T.cut (a.push (T.E.map f)) = (T.cut a).push (F.map f) := by
  rw [cut, Subobject.fmap_push, ← Subobject.push_comp, T.iso_naturality, Subobject.push_comp]
  rfl

lemma cut_pull (f : X ⟶ Y) (b : Subobject (T.E.obj Y)) :
    T.cut (b.pull (T.E.map f)) = (T.cut b).pull (F.map f) := by
  have inv_nat : F.map f ≫ (T.iso Y).inv = (T.iso X).inv ≫ T.π.map (T.E.map f) :=
    T.e.inv.naturality f
  simp only [cut, Subobject.fmap_pull, Subobject.push_iso, ← Subobject.pull_comp, inv_nat]

lemma cut_image (f : X ⟶ Y) :
    T.cut (imageSubobject (T.E.map f)) = imageSubobject (F.map f) := by
  rw [← Subobject.push_top, cut_push, cut_top, Subobject.push_top]

lemma cut_kernel (f : X ⟶ Y) :
    T.cut (kernelSubobject (T.E.map f)) = kernelSubobject (F.map f) := by
  rw [← Subobject.pull_bot, cut_pull, cut_bot, Subobject.pull_bot]

variable [HasBinaryBiproducts R]

lemma cut_sumCut (a : Subobject (T.E.obj X)) (b : Subobject (T.E.obj Y)) :
    T.cut (sumCut T.E a b) = sumCut F (T.cut a) (T.cut b) := by
  simp only [sumCut, cut_sup, cut_push]

lemma cut_graph [F.Additive] (f : X ⟶ Y) :
    T.cut (graphCut T.E (T.E.map f)) = graphCut F (F.map f) := by
  simp only [graphCut, ← T.E.map_comp, ← F.map_comp, ← T.E.map_add, ← F.map_add, cut_image]

variable [MonoidalPreadditive R] [F.Additive] {D : Decoration R}

/-- Restrict a scheme along a tensorization. -/
def restrict (s : Scheme D F) : Scheme D T.E where
  degree {_} x :=
    { toFun := fun a ↦ s.degree x (T.cut a)
      bot := by rw [T.cut_bot, Degree.bot]
      top := by rw [T.cut_top]; exact (s.degree x).top
      bounded := (s.degree x).bounded.imp (fun _ h a ↦ h (T.cut a))
      supermodular := fun a b ↦ by
        rw [T.cut_inf, T.cut_sup]
        exact (s.degree x).supermodular ..
      closed := fun r ↦ ((s.degree x).closed r).preimage T.isometry_cut.continuous }
  sum x y a b := by
    change s.degree _ (T.cut _) = _
    rw [cut_sumCut, s.sum]
  invariant h a := by
    change s.degree _ (T.cut _) = _
    rw [cut_push, s.invariant h]

lemma restrict_degree (s : Scheme D F) (x : D.Mark X) (a : Subobject (T.E.obj X)) :
    (T.restrict s).degree x a = s.degree x (T.cut a) := rfl

end Tensorization

namespace Tensorization

variable {c} (T : c.Tensorization)

instance : T.π.ReflectsIsomorphisms where
  reflects f _ :=
    have : Mono f := T.π.mono_of_mono_map inferInstance
    have : Epi f := T.π.epi_of_epi_map inferInstance
    isIso_of_mono_of_epi _

/-- Rationality at the unit implies rational linearity of the tensorization. -/
@[instance_reducible] def ratLinear (h : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 (F.obj (𝟙_ R)))) : Linear ℚ T.G := by
  apply SharedCat.ratLinear
  intro n hn Z
  have := h n hn
  let i : T.π.obj (𝟙_ T.G) ≅ F.obj (𝟙_ R) :=
    T.π.mapIso (Functor.Monoidal.εIso T.E) ≪≫ T.iso _
  have : IsIso (T.π.map (n • 𝟙 (𝟙_ T.G))) := by
    have eq : T.π.map (n • 𝟙 (𝟙_ T.G)) = i.hom ≫ (n • 𝟙 _) ≫ i.inv := by
      simp [Functor.map_nsmul]
    rw [eq]
    infer_instance
  have := isIso_of_reflects_iso (n • 𝟙 (𝟙_ T.G)) T.π
  let j : (tensorRight Z).obj (𝟙_ _) ≅ Z := λ_ Z
  have eq : n • 𝟙 Z = j.inv ≫ (tensorRight Z).map (n • 𝟙 (𝟙_ _)) ≫ j.hom := by
    rw [Functor.map_nsmul, (tensorRight Z).map_id]
    simp
  rw [eq]
  infer_instance

instance [Linear ℚ A] : Linear ℚ T.G :=
  T.ratLinear (fun n hn ↦ isIso_nsmul_id n hn _)

end Tensorization
end Cyl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
