import OAI.CategoryTheory.DG.SplitColimits
import OAI.CategoryTheory.FilteredDG.HomSubcategory
import OAI.CategoryTheory.GroupoidCoefficients.WeightSpaces

/-!
Restriction of diagrams and lifting endomorphisms to the weight filtration.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DG FilteredDG
open Functor LaxMonoidal OplaxMonoidal Category

set_option backward.isDefEq.respectTransparency false

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

section Mono

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalCategory D] [SymmetricCategory D]
  {F G : C ⥤ D} [F.Braided] [G.Braided]
  {X : SplitDiagram J D} {Y : SplitDiagram J C}

def liftAlongMono (i : F ⟶ G) [NatTrans.IsMonoidal i] (mono : ∀ A, Mono (i.app A))
    (f : X ⟶ (SplitDiagram.post J G).obj Y)
    (g : ∀ x, X.obj x ⟶ F.obj (Y.obj x))
    (h : ∀ x, g x ≫ i.app _ = f.app x) :
    X ⟶ Y.postObj F where
  app := g
  natural {x y _} k := by
    change X.map k ≫ g y = g x ≫ F.map (Y.map k)
    rw [← cancel_mono (i.app (Y.obj y)), assoc, h, assoc, i.naturality, ← assoc, h]
    exact f.natural k
  unit {x} k := by
    change g x ≫ F.map (Y.unit k).hom ≫ η F = _
    apply (cancel_mono (ε F ≫ i.app _)).mp
    rw [assoc, assoc, ← assoc (η F), Monoidal.η_ε, Category.id_comp, i.naturality,
      NatTrans.IsMonoidal.unit, ← assoc, h]
    rw [← f.unit k]
    rw [SplitDiagram.post_obj_unit, assoc, assoc, Monoidal.η_ε, Category.comp_id]
  split {x a b _ _} k := by
    change g x ≫ F.map (Y.split k) ≫ δ F _ _ = X.split k ≫ (g a ⊗ₘ g b)
    rw [← cancel_mono (μ F (Y.obj a) (Y.obj b) ≫ i.app _), assoc, assoc,
      Monoidal.δ_μ_assoc, i.naturality, ← assoc, h]
    rw [assoc (X.split k), NatTrans.IsMonoidal.tensor, ← assoc (_ ⊗ₘ _),
      tensorHom_comp_tensorHom, h, h, ← assoc, ← f.split k]
    rw [SplitDiagram.post_obj_split, assoc, assoc, Monoidal.δ_μ, Category.comp_id]

end Mono

namespace HomRestriction

variable {c : GradingBounds}
variable (D : HomSubcategory c)

lemma mono_incl (A : FilteredCat c) : Mono (D.incl.app A) where
  right_cancellation _ _ h := by
    have k := DGCat.obj_congr h
    exact (D.slice A).ext k h

def liftRestriction {X : DG.DGCat} {A : FilteredCat c}
    (f : X ⟶ A.underlying)
    (k : ∀ i j x, f.map i j x ∈ (D.part A _ _).σ) :
    X ⟶ D.subcategoryFunctor.obj A :=
  (D.slice A).lift f f.obj (fun _ => rfl) k

lemma liftRestriction_incl {X : DG.DGCat} {A : FilteredCat c}
    (f : X ⟶ A.underlying) (k) :
    liftRestriction D f k ≫ D.incl.app A = f := rfl

variable [c.AddClosed] {X : SplitDiagram J DG.DGCat} {Y : SplitDiagram J (FilteredCat c)}

def restrict [D.subcategoryFunctor.Braided] (hi : NatTrans.IsMonoidal D.incl)
    (f : X ⟶ Y.postObj (FilteredCat.total c))
    (k : ∀ x i j u, (f.app x).map i j u ∈ (D.part (Y.obj x) _ _).σ) :
    X ⟶ Y.postObj D.subcategoryFunctor :=
  liftAlongMono D.incl (mono_incl D) f
    (fun x => liftRestriction D (f.app x) (k x))
    (fun _ => liftRestriction_incl D _ _)

def toBase (f : X ⟶ Y.postObj (FilteredCat.total c))
    (k : ∀ x i j u, (f.app x).map i j u ∈ ((Y.obj x).filtration _ _).weightSpace 0) :
    X ⟶ Y.postObj (FilteredCat.weightZero c) :=
  restrict (HomSubcategory.weightZero c) FilteredCat.weightZero_isMonoidal f k

end HomRestriction

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DG FilteredDG
universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {c : GradingBounds}

/-- Flags for each hom, satisfying `FilteredDG` bounds. -/
structure WeightFiltration (c : GradingBounds) (X : DG.DGCat) where
  filtration : ∀ a b, FilteredDG.WeightFiltration (X.homComplex a b)
  fits : ∀ a b, (filtration a b).Fits c
  weightOperator_comp : ∀ ⦃a b d⦄ (x : X.homComplex b d) (y : X.homComplex a b),
    (filtration a d).weightOperator ((X.comp a b d).e x y) =
      (X.comp a b d).e ((filtration b d).weightOperator x) ((filtration a b).weightOperator y)
  weightOperator_unit : ∀ a, (filtration a a).weightOperator (X.unit a) = X.unit a
  comp_mem : ∀ ⦃a b d m n⦄ ⦃x : X.homComplex b d⦄ ⦃y : X.homComplex a b⦄,
    x ∈ (filtration b d).F m → y ∈ (filtration a b).F n →
    (X.comp a b d).e x y ∈ (filtration a d).F (m+n)
  unit_mem : ∀ a, X.unit a ∈ (filtration a a).F 0

namespace WeightFiltration

variable {X Y Z : DG.DGCat}

def filteredCategory (M : GroupoidCoefficients.WeightFiltration c X) : FilteredCat c := { M with underlying := X }

def of (A : FilteredCat c) : GroupoidCoefficients.WeightFiltration c A.underlying := { A with }

variable (M : GroupoidCoefficients.WeightFiltration c X)
  (N : GroupoidCoefficients.WeightFiltration c Y)

def PreservesWeights (f : X ⟶ Y) : Prop :=
  ∀ a b, PreservesFiltration (M.filtration a b) (N.filtration _ _) (f.map a b)

def lift (f : X ⟶ Y) (h : M.PreservesWeights N f) :
    M.filteredCategory ⟶ N.filteredCategory := ⟨f, h⟩

lemma preservesWeights_of_unit (i : X ≅ 𝟙_ DG.DGCat) (f : X ⟶ Y) : M.PreservesWeights N f := by
  intro a b
  cases (DGCat.obj_bijective i.hom).1 (a₁ := a) (a₂ := b) rfl
  have smul (x : X.homComplex a a) : ∃ r : ℂ, x = r • X.unit a := by
    let j := DGCat.on i.hom (a := a) (b := a) rfl rfl
    refine ⟨j x, (DGCat.chain_iso_bijective j).1 ?_⟩
    rw [map_smul, DGCat.on_unit]
    let z : ℂ := j x
    exact (mul_one z).symm
  constructor
  · intro x
    obtain ⟨r, rfl⟩ := smul x
    simp only [map_smul]
    rw [M.weightOperator_unit, f.map_unit, N.weightOperator_unit]
  · intro n x _
    obtain ⟨r, rfl⟩ := smul x
    rw [map_smul, f.map_unit]
    exact Submodule.smul_mem _ _ ((N.filtration _ _).F_mono (Nat.zero_le n) (N.unit_mem _))

def unit (i : X ≅ 𝟙_ DG.DGCat) : M.filteredCategory ≅ 𝟙_ (FilteredCat c) where
  hom := M.lift (of (𝟙_ (FilteredCat c))) i.hom (preservesWeights_of_unit _ _ i _)
  inv := (of (𝟙_ (FilteredCat c))).lift M i.inv (preservesWeights_of_unit _ _ (.refl _) _)
  hom_inv_id := FilteredCat.hom_ext i.hom_inv_id
  inv_hom_id := FilteredCat.hom_ext i.inv_hom_id

variable [c.AddClosed]

def pair (M : GroupoidCoefficients.WeightFiltration c.strictBounds X)
    (N : GroupoidCoefficients.WeightFiltration c.strictBounds Y) :
    GroupoidCoefficients.WeightFiltration c.strictBounds (X ⊗ Y) := of (M.filteredCategory ⊗
        N.filteredCategory)

lemma pair_operator (M : GroupoidCoefficients.WeightFiltration c.strictBounds X)
    (N : GroupoidCoefficients.WeightFiltration c.strictBounds Y)
    (a b : X.Obj × Y.Obj) :
    ((M.pair N).filtration a b).weightOperator =
      (M.filtration a.1 b.1).weightOperator ⊗ₘ (N.filtration a.2 b.2).weightOperator := rfl

lemma preservesWeights_pair (K : GroupoidCoefficients.WeightFiltration c.strictBounds Z)
    (M : GroupoidCoefficients.WeightFiltration c.strictBounds X)
    (N : GroupoidCoefficients.WeightFiltration c.strictBounds Y) (f : Z ⟶ X ⊗ Y)
    (dial : ∀ a b x, f.map a b ((K.filtration a b).weightOperator x) =
      ((M.filtration (f.obj a).1 (f.obj b).1).weightOperator ⊗ₘ
        (N.filtration (f.obj a).2 (f.obj b).2).weightOperator) (f.map a b x))
    (mem : ∀ a b n, ¬ c.AtCutoff n → ∀ x ∈ (K.filtration a b).F n,
      f.map a b x ∈ (M.filtration (f.obj a).1 (f.obj b).1).tensorStage
        (N.filtration (f.obj a).2 (f.obj b).2) n) :
    K.PreservesWeights (M.pair N) f := by
  intro a b
  constructor
  · rw [pair_operator]
    exact dial a b
  intro n x hx
  by_cases hn : c.AtCutoff n
  · rw [((M.pair N).fits ..).top hn]; trivial
  exact (FilteredCat.tensorTruncation M.filteredCategory N.filteredCategory _ _).filteredMap.mem
    (mem a b n hn x hx)

end WeightFiltration

structure DiagramFiltration (c : GradingBounds) [c.AddClosed] (X : SplitDiagram J DG.DGCat) where
  atObj : ∀ x, GroupoidCoefficients.WeightFiltration c.strictBounds (X.obj x)
  map : ∀ {x y f} (h : Active f), (atObj x).PreservesWeights (atObj y) (X.map h)
  split : ∀ {x a b p q} (k : Cuts p q),
    (atObj x).PreservesWeights ((atObj a).pair (atObj b)) (X.split k)

namespace DiagramFiltration

variable [c.AddClosed] {X Y : SplitDiagram J DG.DGCat}
variable (M : DiagramFiltration c X) (N : DiagramFiltration c Y)

def filteredDiagram : SplitDiagram J (FilteredCat c.strictBounds) where
  obj x := (M.atObj x).filteredCategory
  map h := (M.atObj _).lift (M.atObj _) (X.map h) (M.map h)
  unit h := (M.atObj _).unit (X.unit h)
  split k := (M.atObj _).lift ((M.atObj _).pair (M.atObj _)) (X.split k) (M.split k)
  map_id x := FilteredCat.hom_ext (X.map_id x)
  map_comp h g := FilteredCat.hom_ext (X.map_comp h g)
  unit_natural h i j := FilteredCat.hom_ext (X.unit_natural h i j)
  natural k r h a b e g := FilteredCat.hom_ext (X.natural k r h a b e g)
  flip k := FilteredCat.hom_ext (X.flip k)
  cons k h e := FilteredCat.hom_ext (X.cons k h e)
  coassoc p q r s e f g := FilteredCat.hom_ext (X.coassoc p q r s e f g)

def lift (f : X ⟶ Y)
    (h : ∀ x, (M.atObj x).PreservesWeights (N.atObj x) (f.app x)) :
    M.filteredDiagram ⟶ N.filteredDiagram where
  app x := (M.atObj x).lift (N.atObj x) (f.app x) (h x)
  natural k := FilteredCat.hom_ext (f.natural k)
  unit k := FilteredCat.hom_ext (f.unit k)
  split k := FilteredCat.hom_ext (f.split k)

lemma post_unit {x : J} (e : IsEmpty (Slot x)) :
    ((M.filteredDiagram.postObj (FilteredCat.total c.strictBounds)).unit e).hom = (X.unit e).hom :=
  rfl

def unzip : M.filteredDiagram.postObj (FilteredCat.total c.strictBounds) ≅ X where
  hom := {
    app := fun x => 𝟙 (X.obj x)
    natural := fun _ => rfl
    unit := fun k => (M.post_unit k).symm
    split := by
      intro _ _ _ _ _ k
      exact (𝟙 X : X ⟶ X).split k
  }
  inv := {
    app := fun x => 𝟙 (X.obj x)
    natural := fun _ => rfl
    unit := fun k => M.post_unit k
    split := by
      intro _ _ _ _ _ k
      exact (𝟙 X : X ⟶ X).split k
  }
  hom_inv_id := rfl
  inv_hom_id := rfl

end DiagramFiltration

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DG FilteredDG

set_option backward.isDefEq.respectTransparency false

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

structure WeightedEndomorphism {A : DG.DGCat} (a : A ⟶ A) : Prop where
  obj : ∀ i, a.obj i = i
  diagonalizable : ∀ i j, Diagonalizable (DGCat.on a (obj i) (obj j)).map

namespace WeightedEndomorphism
variable {A B C : DG.DGCat} {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C}

def weightFiltration (h : WeightedEndomorphism a) :
    GroupoidCoefficients.WeightFiltration GradingBounds.bigraded A where
  filtration i j := (h.diagonalizable i j).filtration _
  fits i j := (h.diagonalizable i j).fits_filtration _
  weightOperator_comp _ _ _ _ _ := DGCat.on_mul a _ _ _ _ _
  weightOperator_unit _ := DGCat.on_unit a _
  comp_mem _ _ _ _ _ _ _ _ _ := trivial
  unit_mem _ := trivial

def filteredCategory (h : WeightedEndomorphism a) := h.weightFiltration.filteredCategory

def mapHoms (h : WeightedEndomorphism a) (i j : A.Obj) : A.homComplex i j ⟶ A.homComplex i j :=
  DGCat.on a (h.obj i) (h.obj j)

lemma commute_aux (p : ∀ i, a.obj i = i) (q : ∀ i, b.obj i = i)
    (f : A ⟶ B) (e : a ≫ f = f ≫ b) (i j : A.Obj) :
    DGCat.on a (p i) (p j) ≫ f.map i j =
      f.map i j ≫ DGCat.on b (q _) (q _) :=
  (DGCat.on_comp a f _ _ rfl rfl).trans <|
    (DGCat.on_congr e ..).trans (DGCat.on_comp f b rfl rfl _ _).symm

lemma preservesWeights (h : WeightedEndomorphism a) (k : WeightedEndomorphism b) (f : A ⟶ B)
    (e : a ≫ f = f ≫ b) : h.weightFiltration.PreservesWeights k.weightFiltration f :=
  fun i j => ⟨fun x => DFunLike.congr_fun (commute_aux h.obj k.obj f e i j) x,
    fun _ _ _ => trivial⟩

def lift (h : WeightedEndomorphism a) (k : WeightedEndomorphism b) (f : A ⟶ B)
    (e : a ≫ f = f ≫ b) : h.filteredCategory ⟶ k.filteredCategory :=
  ⟨f, h.preservesWeights k f e⟩

lemma preservesWeights_pair (h : WeightedEndomorphism a) (k : WeightedEndomorphism b)
    (l : WeightedEndomorphism c)
    (f : A ⟶ B ⊗ C) (e : a ≫ f = f ≫ (b ⊗ₘ c)) :
    h.weightFiltration.PreservesWeights (k.weightFiltration.pair (c := GradingBounds.bigraded)
        l.weightFiltration) f := by
  have u (i : B.Obj × C.Obj) : (b ⊗ₘ c).obj i = i :=
    Prod.ext (k.obj _) (l.obj _)
  refine WeightFiltration.preservesWeights_pair (c := GradingBounds.bigraded) _ _ _ _ ?_ ?_
  · intro i j x
    have p := commute_aux h.obj u f e i j
    erw [DGCat.on_tensor b c (k.obj _) (k.obj _) (l.obj _) (l.obj _)] at p
    exact DFunLike.congr_fun p x
  intro i j n hn
  exact (hn ⟨0, rfl, Nat.zero_le _⟩).elim

structure CapturesBase (h : WeightedEndomorphism a) (f : B ⟶ A) : Prop where
  obj : Bijective f.obj
  entry : ∀ i j, IdentifiesEigenspace (h.mapHoms _ _).map 0 (f.map i j).map

variable {h : WeightedEndomorphism a} {f : B ⟶ A}

def CapturesBase.toBase (k : h.CapturesBase f) :
    B ⟶ (FilteredCat.weightZero _).obj h.filteredCategory :=
  HomRestriction.liftRestriction (HomSubcategory.weightZero _) (A := h.filteredCategory) f
    (fun i j x => (k.entry i j).mem x)

lemma CapturesBase.toBase_iso (k : h.CapturesBase f) : IsIso k.toBase := by
  refine DGCat.iso_of k.toBase k.obj ?_
  rintro i j _ _ rfl rfl
  rw [Chains.iso_iff, DGCat.on_rfl]
  refine ⟨fun _ _ e => (k.entry i j).inj (congrArg Subtype.val e), ?_⟩
  intro x
  obtain ⟨y, e⟩ := (k.entry i j).lift x.property
  exact ⟨y, Subtype.ext e⟩

end WeightedEndomorphism

def WeightedDiagram {X : SplitDiagram J DG.DGCat} (d : X ⟶ X) : Prop :=
  ∀ x, WeightedEndomorphism (d.app x)

namespace WeightedDiagram

variable {X Y Z : SplitDiagram J DG.DGCat} {d : X ⟶ X} {e : Y ⟶ Y}

def diagramFiltration (h : WeightedDiagram d) : DiagramFiltration GradingBounds.bigraded X where
  atObj x := (h x).weightFiltration
  map k := (h _).preservesWeights (h _) _ (d.natural k).symm
  split k := (h _).preservesWeights_pair (h _) (h _) _ (d.split k)

def filteredDiagram (h : WeightedDiagram d) : SplitDiagram J (FilteredCat GradingBounds.bigraded) :=
  h.diagramFiltration.filteredDiagram

def liftApp (h : WeightedDiagram d) (k : WeightedDiagram e) (f : X ⟶ Y)
    (p : ∀ x, d.app x ≫ f.app x = f.app x ≫ e.app x) : h.filteredDiagram ⟶ k.filteredDiagram :=
  h.diagramFiltration.lift k.diagramFiltration f fun x => (h x).preservesWeights (k x) (f.app x)
    (p x)

def lift (h : WeightedDiagram d) (k : WeightedDiagram e) (f : X ⟶ Y)
    (p : d ≫ f = f ≫ e) : h.filteredDiagram ⟶ k.filteredDiagram :=
  h.liftApp k f fun x => congrArg (fun m : X ⟶ Y => m.app x) p

def IdentifiesBase (h : WeightedDiagram d) (f : Y ⟶ X) : Prop :=
  ∀ x, (h x).CapturesBase (f.app x)

variable {h : WeightedDiagram d} {f : Y ⟶ X}

def IdentifiesBase.toBase (k : h.IdentifiesBase f) :
    Y ⟶ h.filteredDiagram.postObj (FilteredCat.weightZero _) :=
  HomRestriction.toBase (f ≫ h.diagramFiltration.unzip.inv) (fun x i j y => ((k x).entry i j).mem y)

lemma iso_of_apps {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y : SplitDiagram J C} (f : X ⟶ Y) [∀ x, IsIso (f.app x)] : IsIso f := by
  refine ⟨{
    app := fun x => CategoryTheory.inv (f.app x)
    natural := fun hg => by
      rw [← cancel_epi (f.app _), ← f.natural_assoc hg,
        IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    unit := fun e => by rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.unit]
    split := fun c => by
      rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.split_assoc,
        tensorHom_comp_tensorHom, IsIso.hom_inv_id, IsIso.hom_inv_id]
      simp
  }, SplitDiagram.Hom.ext (funext (fun x => IsIso.hom_inv_id (f.app x))),
     SplitDiagram.Hom.ext (funext (fun x => IsIso.inv_hom_id (f.app x)))⟩

lemma IdentifiesBase.toBase_iso (k : h.IdentifiesBase f) : IsIso k.toBase :=
  have : ∀ x, IsIso (k.toBase.app x) := fun x => (k x).toBase_iso
  iso_of_apps k.toBase

end WeightedDiagram

end

end OAI.CategoryTheory.GroupoidCoefficients
