import OAI.CategoryTheory.DG.DGCat.Limits

/-!
Each Hom complex carries an exhaustive increasing filtration and a grading by pairs of natural
numbers. Composition adds weights and filtration levels.
-/

/-! ## Filtered graded dg categories -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

abbrev Weight := ℕ × ℕ

def eigenvalue (w : Weight) : ℂ := 2 ^ w.1 * 3 ^ w.2

lemma eigenvalue_zero : eigenvalue 0 = 1 := by simp [eigenvalue]

lemma eigenvalue_add (u v : Weight) : eigenvalue (u + v) = eigenvalue u * eigenvalue v := by
  simp only [eigenvalue, Prod.fst_add, Prod.snd_add, pow_add]
  ring

structure GradingBounds where
  weights : Set Weight
  zero_mem : 0 ∈ weights
  lower : IsLowerSet weights
  cutoff : Option ℕ
  strict : Bool
  add_mem : strict = true → ∀ ⦃u v⦄, u ∈ weights → v ∈ weights → u + v ∈ weights

namespace GradingBounds

abbrev full : GradingBounds where
  weights := Set.univ
  zero_mem := Set.mem_univ _
  lower := fun _ _ _ _ => Set.mem_univ _
  cutoff := none
  strict := true
  add_mem := fun _ _ _ _ _ => Set.mem_univ _

abbrev filtered : GradingBounds where
  weights := {0}
  zero_mem := rfl
  lower := by
    rintro a b h (rfl : _ = _)
    exact le_antisymm h ⟨Nat.zero_le _, Nat.zero_le _⟩
  cutoff := none
  strict := true
  add_mem := by
    rintro _ u v (rfl : _ = _) (rfl : _ = _)
    rfl

abbrev arrow : GradingBounds := { filtered with cutoff := some 1 }

abbrev gradedFiltered : GradingBounds where
  weights := {w | w.2 = 0}
  zero_mem := rfl
  lower := by
    intro u v h e
    exact Nat.eq_zero_of_le_zero (le_trans h.2 (le_of_eq e))
  cutoff := none
  strict := true
  add_mem := by
    intro _ u v hu hv
    exact congrArg₂ Nat.add hu hv

abbrev unfiltered (c : GradingBounds) : GradingBounds := { c with cutoff := some 0 }

/-- First grading. -/
abbrev graded : GradingBounds := gradedFiltered.unfiltered

/-- Second grading. -/
abbrev bigraded : GradingBounds := full.unfiltered

abbrev truncateFirst (c : GradingBounds) : GradingBounds where
  weights := {w | w ∈ c.weights ∧ w.1 ≤ 1}
  zero_mem := ⟨c.zero_mem, Nat.zero_le _⟩
  lower := by
    intro _ _ h e
    exact ⟨c.lower h e.1, le_trans h.1 e.2⟩
  cutoff := c.cutoff
  strict := false
  add_mem := by intro h; cases h

end GradingBounds

variable {V V' : Cochain}

def eigenspace (d : V ⟶ V) (w : Weight) : Submodule ℂ V :=
  LinearMap.ker (d.map - eigenvalue w • LinearMap.id)

lemma mem_eigenspace {d : V ⟶ V} {w : Weight} {x : V} :
    x ∈ eigenspace d w ↔ d x = eigenvalue w • x := sub_eq_zero

structure WeightFiltration (V : Cochain) where
  weightOperator : V ⟶ V
  span : (⨆ w : Weight, eigenspace weightOperator w) = ⊤
  F : ℕ → Submodule ℂ V
  F_mono : Monotone F
  exhaustive : ∀ x, ∃ n, x ∈ F n
  stable : ∀ n, V.cx.IsGraded (F n)
  diff_mem : ∀ ⦃n x⦄, x ∈ F n → V.d x ∈ F n
  weightOperator_mem : ∀ ⦃n x⦄, x ∈ F n → weightOperator x ∈ F n

abbrev WeightFiltration.weightSpace (P : WeightFiltration V) : Weight → Submodule ℂ V :=
  eigenspace P.weightOperator

structure WeightFiltration.Fits (P : WeightFiltration V) (c : GradingBounds) : Prop where
  mask : ∀ w, w ∉ c.weights → P.weightSpace w = ⊥
  cut : ∀ n, c.cutoff = some n → P.F n = ⊤

/-- Compatibility predicate for chain maps. -/
structure PreservesFiltration (P : WeightFiltration V) (Q : WeightFiltration V') (f : V ⟶ V') :
    Prop where
  weightOperator : ∀ x, f (P.weightOperator x) = Q.weightOperator (f x)
  mem : ∀ ⦃n x⦄, x ∈ P.F n → f x ∈ Q.F n

lemma PreservesFiltration.id (P : WeightFiltration V) : PreservesFiltration P P (𝟙 V) :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

lemma PreservesFiltration.comp {V'' : Cochain} {P : WeightFiltration V} {Q : WeightFiltration V'}
    {R : WeightFiltration V''}
    {f : V ⟶ V'} {g : V' ⟶ V''} (h : PreservesFiltration P Q f) (k : PreservesFiltration Q R g) :
    PreservesFiltration P R (f ≫ g) :=
  ⟨fun x => (congrArg g (h.weightOperator x)).trans (k.weightOperator _),
    fun _ _ e => k.mem (h.mem e)⟩

lemma PreservesFiltration.eigenspace {P : WeightFiltration V} {Q : WeightFiltration V'} {f : V ⟶ V'}
    (h : PreservesFiltration P Q f)
    {w : Weight} {x : V} (hx : x ∈ P.weightSpace w) : f x ∈ Q.weightSpace w := by
  rw [mem_eigenspace, ← h.weightOperator, mem_eigenspace.mp hx, map_smul]

structure FilteredCat (c : GradingBounds) where
  underlying : DG.DGCat
  filtration : ∀ a b, WeightFiltration (underlying.homComplex a b)
  weightOperator_comp : ∀ ⦃a b d⦄ (x : underlying.homComplex b d) (y : underlying.homComplex a b),
    (filtration a d).weightOperator ((underlying.comp a b d).e x y) =
      (underlying.comp a b d).e ((filtration b d).weightOperator x) ((filtration a b).weightOperator y)
  weightOperator_unit : ∀ a, (filtration a a).weightOperator (underlying.unit a) = underlying.unit a
  comp_mem : ∀ ⦃a b d m n⦄ ⦃x : underlying.homComplex b d⦄ ⦃y : underlying.homComplex a b⦄,
    x ∈ (filtration b d).F m → y ∈ (filtration a b).F n →
    (underlying.comp a b d).e x y ∈ (filtration a d).F (m+n)
  unit_mem : ∀ a, underlying.unit a ∈ (filtration a a).F 0
  fits : ∀ a b, (filtration a b).Fits c

namespace FilteredCat

variable {c c' : GradingBounds}

abbrev Obj (A : FilteredCat c) := A.underlying.Obj

lemma comp_eigenspace (A : FilteredCat c)
    {a b d : A.Obj} {u v : Weight} {x : A.underlying.homComplex b d}
      {y : A.underlying.homComplex a b}
    (hx : x ∈ (A.filtration b d).weightSpace u) (hy : y ∈ (A.filtration a b).weightSpace v) :
    (A.underlying.comp a b d).e x y ∈ (A.filtration a d).weightSpace (u+v) := by
  rw [mem_eigenspace, weightOperator_comp, mem_eigenspace.mp hx, mem_eigenspace.mp hy,
      eigenvalue_add, map_smul (A.underlying.comp a b d).e,
    LinearMap.smul_apply, map_smul, smul_smul]

lemma unit_eigenspace (A : FilteredCat c) (a : A.Obj) :
    A.underlying.unit a ∈ (A.filtration a a).weightSpace 0 := by
  rw [mem_eigenspace, weightOperator_unit, eigenvalue_zero, one_smul]

structure Map {S T : DG.DGCat} (P : ∀ a b, WeightFiltration (S.homComplex a b))
    (Q : ∀ a b, WeightFiltration (T.homComplex a b)) where
  underlying : S ⟶ T
  filteredMap : ∀ a b, PreservesFiltration (P a b) (Q _ _) (underlying.map a b)

lemma Map.ext {S T : DG.DGCat} {P : ∀ a b, WeightFiltration (S.homComplex a b)}
    {Q : ∀ a b, WeightFiltration (T.homComplex a b)} {f g : Map P Q} (e : f.underlying =
        g.underlying) : f = g := by
  cases f; cases g; cases e; rfl

instance : Category (FilteredCat c) where
  Hom A B := Map A.filtration B.filtration
  id A := ⟨𝟙 A.underlying, fun _ _ => PreservesFiltration.id _⟩
  comp f g := ⟨f.underlying ≫ g.underlying, fun a b => (f.filteredMap a b).comp (g.filteredMap _ _)⟩
  id_comp f := Map.ext (Category.id_comp f.underlying)
  comp_id f := Map.ext (Category.comp_id f.underlying)
  assoc f g h := Map.ext (Category.assoc f.underlying g.underlying h.underlying)

lemma hom_ext {A B : FilteredCat c} {f g : A ⟶ B} (e : f.underlying = g.underlying) : f = g :=
  Map.ext e

lemma filteredMap_on {A B : FilteredCat c} (f : A ⟶ B)
    {a b x y} (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    PreservesFiltration (A.filtration a b) (B.filtration x y) (DGCat.on f.underlying ha hb) := by
  cases ha; cases hb; exact f.filteredMap ..

abbrev total (c : GradingBounds) : FilteredCat c ⥤ DG.DGCat where
  obj := underlying
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (total c).Faithful := ⟨hom_ext⟩

abbrev incl (c : GradingBounds) : FilteredCat c ⥤ FilteredCat GradingBounds.full where
  obj A := { A with
    fits := fun _ _ =>
      ⟨fun _ h => (h (Set.mem_univ _)).elim, fun _ e => by cases e⟩ }
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev inclFullyFaithful : (incl c).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat DG.DGCat.Subcomplexes

variable {V V' : Cochain}

namespace WeightFiltration

abbrev stage (P : WeightFiltration V) (n : ℕ) : Subcomplex V :=
  ⟨P.F n, P.stable n, fun h => P.diff_mem h⟩

abbrev weight (P : WeightFiltration V) (w : Weight) : Subcomplex V where
  σ := P.weightSpace w
  graded i x hx := by
    rw [mem_eigenspace]
    exact (hom_proj P.weightOperator i x).trans
      ((congrArg (V.cx.proj i) (mem_eigenspace.mp hx)).trans (map_smul _ _ _))
  d_mem := by
    intro x hx
    rw [mem_eigenspace]
    exact (P.weightOperator.comm x).trans
      ((congrArg V.d (mem_eigenspace.mp hx)).trans (map_smul _ _ _))

abbrev piece (P : WeightFiltration V) (n : ℕ) (w : Weight) : Subcomplex V :=
  meet (P.stage n) (P.weight w)

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration V'} {f : V ⟶ V'}
  (h : PreservesFiltration P Q f)

include h

abbrev stage (n : ℕ) : (P.stage n).S ⟶ (Q.stage n).S :=
  submap _ _ f fun _ k => h.mem k

abbrev weight (w : Weight) : (P.weight w).S ⟶ (Q.weight w).S :=
  submap _ _ f fun _ => h.eigenspace

abbrev piece (n : ℕ) (w : Weight) : (P.piece n w).S ⟶ (Q.piece n w).S :=
  submap _ _ f fun x hx => ⟨h.mem (x := x) (n := n) hx.1, h.eigenspace (x := x) (w := w) hx.2⟩

end PreservesFiltration

structure HomSubcategory (c : GradingBounds) where
  part : ∀ (A : FilteredCat c) (a b : A.Obj), Subcomplex (A.underlying.homComplex a b)
  mul : ∀ (A : FilteredCat c) a b d x y,
    x ∈ (part A b d).σ → y ∈ (part A a b).σ →
    (A.underlying.comp a b d).e x y ∈ (part A a d).σ
  unit : ∀ (A : FilteredCat c) a, A.underlying.unit a ∈ (part A a a).σ
  map : ∀ {A B : FilteredCat c} (f : A ⟶ B) a b x,
    x ∈ (part A a b).σ → f.underlying.map a b x ∈ (part B _ _).σ

namespace HomSubcategory

variable {c : GradingBounds} (D : HomSubcategory c)

abbrev slice (A : FilteredCat c) : Slice A.underlying A.Obj :=
  ⟨id, D.part A, D.mul A, D.unit A⟩

abbrev subcategoryFunctor : FilteredCat c ⥤ DG.DGCat where
  obj A := (D.slice A).cat
  map {A B} f := (D.slice B).lift ((D.slice A).inclusion ≫ f.underlying)
    f.underlying.obj (fun _ => rfl) fun _ _ x => D.map f _ _ _ x.property
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev incl : D.subcategoryFunctor ⟶ FilteredCat.total c where
  app A := (D.slice A).inclusion
  naturality _ _ _ := rfl

variable (c)

abbrev stageZero : HomSubcategory c where
  part A a b := (A.filtration a b).stage 0
  mul A a b d x y h k := A.comp_mem (a := a) (b := b) (d := d) (m := 0) (n := 0) (x := x) (y := y) h k
  unit A := A.unit_mem
  map f a b x h := (f.filteredMap a b).mem (n := 0) (x := x) h

abbrev weightZero : HomSubcategory c where
  part A a b := (A.filtration a b).weight 0
  mul A a b d x y h k := A.comp_eigenspace (a := a) (b := b) (d := d) (u := 0) (v := 0) (x := x) (y := y) h k
  unit A := A.unit_eigenspace
  map f a b x h := (f.filteredMap a b).eigenspace (w := 0) (x := x) h

abbrev zeroPiece : HomSubcategory c where
  part A a b := (A.filtration a b).piece 0 0
  mul A a b d x y h k :=
    ⟨A.comp_mem (a := a) (b := b) (d := d) (m := 0) (n := 0) (x := x) (y := y) h.1 k.1,
     A.comp_eigenspace (a := a) (b := b) (d := d) (u := 0) (v := 0) (x := x) (y := y) h.2 k.2⟩
  unit A a := ⟨A.unit_mem a, A.unit_eigenspace a⟩
  map f a b x h := ⟨(f.filteredMap a b).mem (n := 0) (x := x) h.1, (f.filteredMap a b).eigenspace (w := 0) (x := x) h.2⟩

end HomSubcategory

namespace FilteredCat

variable (c : GradingBounds)

abbrev stageZero : FilteredCat c ⥤ DGCat := (HomSubcategory.stageZero c).subcategoryFunctor

/-- `Weight` zero subcategory. -/
abbrev weightZero : FilteredCat c ⥤ DGCat := (HomSubcategory.weightZero c).subcategoryFunctor

abbrev zeroPiece : FilteredCat c ⥤ DGCat := (HomSubcategory.zeroPiece c).subcategoryFunctor

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
