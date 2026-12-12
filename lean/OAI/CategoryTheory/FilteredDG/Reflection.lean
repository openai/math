import OAI.CategoryTheory.FilteredDG.SplitTruncation

/-!
Truncating each Hom complex gives a left adjoint to the inclusion of categories satisfying tighter
bounds.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace ChangeBounds

structure FixedObjects (I : Type) where
  dg : Morita.IndexedCategory I
  filtration (a b) : WeightFiltration (dg.homComplex a b)
  weightOperator_comp : ∀ ⦃a b d⦄ (x : dg.homComplex b d) (y : dg.homComplex a b),
    (filtration a d).weightOperator ((dg.compPair a b d).e x y) =
      (dg.compPair a b d).e ((filtration b d).weightOperator x) ((filtration a b).weightOperator y)
  weightOperator_unit : ∀ a, (filtration a a).weightOperator (dg.id a) = dg.id a
  comp_mem : ∀ ⦃a b d m n⦄ ⦃x : dg.homComplex b d⦄ ⦃y : dg.homComplex a b⦄,
    x ∈ (filtration b d).F m → y ∈ (filtration a b).F n →
      (dg.compPair a b d).e x y ∈ (filtration a d).F (m+n)
  unit_mem : ∀ a, dg.id a ∈ (filtration a a).F 0

variable {c : GradingBounds} {I J K L : Type}

abbrev FixedObjects.underlying (A : FixedObjects I) : DGCat := A.dg.toCategory

abbrev FixedObjects.Fits (A : FixedObjects I) (d : GradingBounds) : Prop :=
  ∀ a b, (A.filtration a b).Fits d

abbrev FixedObjects.filteredCat (A : FixedObjects I) (h : A.Fits c) : FilteredCat c :=
  ⟨A.underlying, A.filtration, @A.weightOperator_comp, A.weightOperator_unit, @A.comp_mem,
      A.unit_mem, h⟩

abbrev fixedObjects (A : FilteredCat c) : FixedObjects A.Obj :=
  ⟨Morita.IndexedCategory.ofCategory A.underlying, A.filtration, @A.weightOperator_comp,
      A.weightOperator_unit, @A.comp_mem, A.unit_mem⟩

namespace FixedObjects

lemma fits_full (A : FixedObjects I) : A.Fits GradingBounds.full :=
  fun _ _ => ⟨fun _ h => (h trivial).elim, fun _ h => by cases h⟩

abbrev unboundedCat (A : FixedObjects I) := A.filteredCat A.fits_full

abbrev Hom (A : FixedObjects I) (B : FixedObjects J) := A.unboundedCat ⟶ B.unboundedCat

abbrev id (A : FixedObjects I) : FixedObjects.Hom A A := 𝟙 _

abbrev weightOperator (A : FixedObjects I) : A.underlying ⟶ A.underlying where
  obj a := a
  map a b := (A.filtration a b).weightOperator
  map_comp x y := A.weightOperator_comp x y
  map_unit := A.weightOperator_unit

abbrev tensorUnit : FixedObjects Unit where
  dg := Morita.IndexedCategory.ofCategory (𝟙_ DG.DGCat)
  filtration _ _ := WeightFiltration.unitFiltration
  weightOperator_comp := by intros; rfl
  weightOperator_unit := by intros; rfl
  comp_mem := by intros; trivial
  unit_mem := by intros; trivial

lemma tensorUnit_fits (d : GradingBounds) : tensorUnit.Fits d :=
  fun _ _ => WeightFiltration.plain_fits d

private abbrev convolutionFiltration (A : FixedObjects I) (B : FixedObjects J) (a b : I × J) :=
  (A.filtration a.1 b.1).convolution (B.filtration a.2 b.2)

private theorem convolution_comp_mem (A : FixedObjects I) (B : FixedObjects J) (a b d : I × J)
    (m n : ℕ) (x y)
    (hx : x ∈ (convolutionFiltration A B b d).F m) (hy : y ∈ (convolutionFiltration A B a b).F n) :

    (Tensor.pair (A.dg.compPair _ _ _) (B.dg.compPair _ _ _)).e x y ∈
      (convolutionFiltration A B a d).F (m+n) := by
  revert x
  refine WeightFiltration.tensorStage_ind_deg (A.filtration b.1 d.1) (B.filtration b.2 d.2) m
    (by simp)
    (fun _ _ h k => by rw [map_add, LinearMap.add_apply]; exact add_mem h k) ?_
  intro i j _ _ h u v hu hv _ gv
  revert y
  refine WeightFiltration.tensorStage_ind_deg (A.filtration a.1 b.1) (B.filtration a.2 b.2) n
    (by simp)
    (fun _ _ h' k => by rw [map_add]; exact add_mem h' k) ?_
  intro p q _ _ h' w z hw hz gw _
  rw [Tensor.pair_eq _ _ gv gw]
  exact Submodule.smul_mem _ _ <| WeightFiltration.product_mem_convolution _ _
    (show i+p+(j+q) ≤ m+n by omega) (A.comp_mem hu hw) (B.comp_mem hv hz)

abbrev convolution (A : FixedObjects I) (B : FixedObjects J) : FixedObjects (I × J) where
  dg := Morita.IndexedCategory.ofCategory (A.underlying ⊗ B.underlying)
  filtration := convolutionFiltration A B
  weightOperator_comp := fun _ _ _ x y => (A.weightOperator ⊗ₘ B.weightOperator).map_comp x y
  weightOperator_unit := (A.weightOperator ⊗ₘ B.weightOperator).map_unit
  comp_mem := fun a b d m n x y => convolution_comp_mem A B a b d m n x y
  unit_mem a := WeightFiltration.product_mem_convolution _ _ (show 0+0 ≤ 0 by decide)
    (A.unit_mem a.1) (B.unit_mem a.2)

abbrev convolutionMap {A : FixedObjects I} {B : FixedObjects J} {A' : FixedObjects K}
    {B' : FixedObjects L}
    (f : FixedObjects.Hom A A') (g : FixedObjects.Hom B B') : FixedObjects.Hom (A.convolution B)
      (A'.convolution B') where
  underlying := f.underlying ⊗ₘ g.underlying
  filteredMap a b := (f.filteredMap a.1 b.1).convolution (g.filteredMap a.2 b.2)

variable (A : FixedObjects I) (B : FixedObjects J) (C : FixedObjects K)

abbrev left : FixedObjects.Hom (tensorUnit.convolution A) A :=
  ⟨(λ_ A.underlying).hom, fun a b => (A.filtration a.2 b.2).left_convolution⟩

abbrev leftInv : FixedObjects.Hom A (tensorUnit.convolution A) :=
  ⟨(λ_ A.underlying).inv, fun a b => (A.filtration a b).left_convolution_inv⟩

abbrev right : FixedObjects.Hom (A.convolution tensorUnit) A :=
  ⟨(ρ_ A.underlying).hom, fun a b => (A.filtration a.1 b.1).right_convolution⟩

abbrev rightInv : FixedObjects.Hom A (A.convolution tensorUnit) :=
  ⟨(ρ_ A.underlying).inv, fun a b => (A.filtration a b).right_convolution_inv⟩

abbrev flip : FixedObjects.Hom (A.convolution B) (B.convolution A) :=
  ⟨(β_ A.underlying B.underlying).hom, fun _ _ => WeightFiltration.braid_convolution _ _⟩

abbrev assoc :
    FixedObjects.Hom ((A.convolution B).convolution C) (A.convolution (B.convolution C)) :=
  ⟨(α_ A.underlying B.underlying C.underlying).hom, fun _ _ => WeightFiltration.assoc_convolution _
      _ _⟩

abbrev assocInv :
    FixedObjects.Hom (A.convolution (B.convolution C)) ((A.convolution B).convolution C) :=
  ⟨(α_ A.underlying B.underlying C.underlying).inv,
      fun _ _ => WeightFiltration.assoc_convolution_inv _ _ _⟩

end FixedObjects
end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y : Cochain}
namespace ChangeBounds

section
variable {A B C D : DG.DGCat}

structure SurjectiveDG (f : A ⟶ B) : Prop where
  obj : Function.Surjective f.obj
  onto (a b) : Function.Surjective (f.map a b)

lemma SurjectiveDG.id (A : DG.DGCat) : SurjectiveDG (𝟙 A) :=
  ⟨fun a => ⟨a, rfl⟩, fun _ _ x => ⟨x, rfl⟩⟩

lemma SurjectiveDG.epi {f : A ⟶ B} (h : SurjectiveDG f) : Epi f := by
  constructor
  intro E g k e
  have he (a : B.Obj) : g.obj a = k.obj a := by
    obtain ⟨a, rfl⟩ := h.obj a
    exact DGCat.obj_congr e a
  apply DGCat.hom_ext he
  intro a b
  obtain ⟨a, rfl⟩ := h.obj a
  obtain ⟨b, rfl⟩ := h.obj b
  have q : Epi (DGCat.on f (a := a) (b := b) rfl rfl) :=
    (Chains.epi_iff _).mpr (h.onto a b)
  apply (cancel_epi (DGCat.on f rfl rfl)).mp
  rw [DGCat.on_comp, DGCat.on_comp]
  exact DGCat.on_congr e ..

lemma SurjectiveDG.comp {f : A ⟶ B} {g : B ⟶ C} (h : SurjectiveDG f) (k : SurjectiveDG g) :
    SurjectiveDG (f ≫ g) :=
  ⟨k.obj.comp h.obj, fun _ _ => (k.onto _ _).comp (h.onto _ _)⟩

lemma tensorSurj {f : X ⟶ U} {g : Y ⟶ V} (h : Function.Surjective f)
    (k : Function.Surjective g) : Function.Surjective (f ⊗ₘ g) := by
  intro z
  induction z using Tensor.induction with
  | _zero => exact ⟨0,map_zero _⟩
  | _add _ _ a b =>
    obtain ⟨x, rfl⟩ := a
    obtain ⟨y, rfl⟩ := b
    exact ⟨x+y, map_add ..⟩
  | _prod x y =>
    obtain ⟨x, rfl⟩ := h x
    obtain ⟨y, rfl⟩ := k y
    exact ⟨(product X Y).e x y, rfl⟩

lemma SurjectiveDG.tensor {f : A ⟶ B} {g : C ⟶ D} (h : SurjectiveDG f) (k : SurjectiveDG g) :
    SurjectiveDG (f ⊗ₘ g) where
  obj := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := h.obj a
    obtain ⟨b, rfl⟩ := k.obj b
    exact ⟨(a, b), rfl⟩
  onto a b := tensorSurj (h.onto a.1 b.1) (k.onto a.2 b.2)

end

variable {c d : GradingBounds} {I J K : Type} {A B C : FixedObjects I} {Z : FixedObjects J}

structure HomQuotient (c : GradingBounds) (A B : FixedObjects I) where
  fiber (a b) : SplitTruncation c (A.filtration a b) (B.filtration a b)
  comp : ∀ ⦃a b d⦄ x y,
    (fiber a d).proj ((A.dg.compPair a b d).e x y) =
      (B.dg.compPair a b d).e ((fiber b d).proj x) ((fiber a b).proj y)
  unit (a) : (fiber a a).proj (A.dg.id a) = B.dg.id a

namespace HomQuotient

abbrev refl (c : GradingBounds) (A : FixedObjects I) : HomQuotient c A A :=
  ⟨fun _ _ => .refl .., fun _ _ _ _ _ => rfl, fun _ => rfl⟩

variable (s : HomQuotient c A B)

abbrev map : FixedObjects.Hom A B where
  underlying :=
       { obj := id
         map := fun a b => (s.fiber a b).proj
         map_comp := fun x y => s.comp x y
         map_unit := s.unit }
  filteredMap a b := (s.fiber a b).filteredMap

lemma full : SurjectiveDG s.map.underlying :=
  ⟨fun a => ⟨a, rfl⟩, fun a b => (s.fiber a b).onto⟩

abbrev trans (t : HomQuotient c B C) : HomQuotient c A C where
  fiber a b := (s.fiber a b).trans (t.fiber a b)
  comp := fun _ _ _ x y => (s.map.underlying ≫ t.map.underlying).map_comp x y
  unit := (s.map.underlying ≫ t.map.underlying).map_unit

abbrev convolution {W : FixedObjects J} (t : HomQuotient c W Z) :
    HomQuotient c (A.convolution W) (B.convolution Z) where
  fiber a b := (s.fiber a.1 b.1).convolution (t.fiber a.2 b.2)
  comp := fun _ _ _ x y => (s.map.underlying ⊗ₘ t.map.underlying).map_comp x y
  unit := (s.map.underlying ⊗ₘ t.map.underlying).map_unit

variable (h : Z.Fits c) (f : FixedObjects.Hom A Z)

private abbrev descHom (a b) :
    B.dg.homComplex a b ⟶ Z.dg.homComplex (f.underlying.obj a) (f.underlying.obj b) :=
  (s.fiber a b).sectionMap ≫ f.underlying.map a b

include h in
private theorem descHom_p (a b x) :
    s.descHom f a b ((s.fiber a b).proj x) = f.underlying.map a b x :=
  (s.fiber a b).desc_proj (f.filteredMap a b) (h _ _) x

abbrev descend : FixedObjects.Hom B Z where
  underlying := {
    obj := f.underlying.obj
    map := s.descHom f
    map_comp := by
      intro a b d x y
      obtain ⟨x, rfl⟩ := (s.fiber b d).onto x
      obtain ⟨y, rfl⟩ := (s.fiber a b).onto y
      erw [← s.comp, s.descHom_p h, s.descHom_p h, s.descHom_p h]
      exact f.underlying.map_comp x y
    map_unit := by
      intro a
      change (s.descHom f a a) (B.dg.id a) = _
      erw [← s.unit, s.descHom_p h]
      exact f.underlying.map_unit a
  }
  filteredMap a b := (s.fiber a b).filteredMap_desc (f.filteredMap a b) (h _ _)

lemma map_descend :
    s.map.underlying ≫ (s.descend h f).underlying = f.underlying :=
  DGCat.hom_ext (fun _ => rfl) fun a b =>
    DFunLike.ext _ _ fun x => s.descHom_p h f a b x

end HomQuotient

structure Truncation (c : GradingBounds) (A : FixedObjects I) where
  fixedObjects : FixedObjects I
  fits : fixedObjects.Fits c
  homQuotient : HomQuotient c A fixedObjects

namespace Truncation

abbrev filteredCat (s : Truncation c A) := s.fixedObjects.filteredCat s.fits

abbrev μ (s : Truncation c A) := s.homQuotient.map.underlying

abbrev send (s : Truncation c A) (t : Truncation c Z) (f : FixedObjects.Hom A Z) :
    s.filteredCat ⟶ t.filteredCat :=
  s.homQuotient.descend t.fits (f ≫ t.homQuotient.map)

lemma μ_send (s : Truncation c A) (t : Truncation c Z) (f : FixedObjects.Hom A Z) :
    s.μ ≫ (s.send t f).underlying = f.underlying ≫ t.μ :=
  s.homQuotient.map_descend t.fits _

end Truncation
end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG

/-! ## Fiber reflection on categories -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

/-- Building maps out of the convolution tensor. -/
lemma PreservesFiltration.from_convolution {P : WeightFiltration X} {Q : WeightFiltration Y}
    {R : WeightFiltration Z}
    {f : tensor X Y ⟶ Z}
    (dial : ∀ x y, f ((product X Y).e (P.weightOperator x) (Q.weightOperator y)) =
      R.weightOperator (f ((product X Y).e x y)))
    (mem : ∀ i j x y, x ∈ P.F i → y ∈ Q.F j →
      f ((product X Y).e x y) ∈ R.F (i+j)) :
    PreservesFiltration (P.convolution Q) R f where
  weightOperator z := by
    induction z using Tensor.induction with
    | _zero => simp
    | _add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | _prod x y => exact dial x y
  mem := by
    intro n z hz
    revert z
    refine P.tensorStage_ind Q n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro i j h x y hx hy
    exact R.F_mono h (mem i j x y hx hy)

namespace ChangeBounds

lemma FixedObjects.filteredMap_comp {I : Type} (A : FixedObjects I) (a b d) :
    PreservesFiltration ((A.filtration b d).convolution (A.filtration a b)) (A.filtration a d)
      (Tensor.lift (A.dg.compPair a b d)) :=
  .from_convolution (fun x y => (A.weightOperator_comp x y).symm)
    (fun _ _ _ _ hx hy => A.comp_mem hx hy)

namespace TruncateHoms

variable {c : GradingBounds} {I : Type} (A : FixedObjects I) {M : I → I → Cochain}
  {R : ∀ i j, WeightFiltration (M i j)}
  (s : ∀ i j, SplitTruncation c (A.filtration i j) (R i j))
  (fit : ∀ i j, (R i j).Fits c)

def comp (a b d : I) : tensor (M b d) (M a b) ⟶ M a d :=
  ((s b d).convolution (s a b)).sectionMap ≫ Tensor.lift (A.dg.compPair a b d) ≫ (s a d).proj

include fit in
lemma filteredMap_comp (a b d : I) :
    PreservesFiltration ((R b d).convolution (R a b)) (R a d) (comp A s a b d) :=
  ((s b d).convolution (s a b)).filteredMap_desc
    ((A.filteredMap_comp a b d).comp (s a d).filteredMap) (fit a d)

def pair (a b d : I) := (product (M b d) (M a b)).post (comp A s a b d)

include fit

lemma pair_p (a b d : I) (x y) :
    (pair A s a b d).e ((s b d).proj x) ((s a b).proj y) =
      (s a d).proj ((A.dg.compPair a b d).e x y) :=
  ((s b d).convolution (s a b)).desc_proj ((A.filteredMap_comp a b d).comp (s a d).filteredMap)
    (fit a d) ((product (A.dg.homComplex b d) (A.dg.homComplex a b)).e x y)

abbrev fixedObjects : FixedObjects I where
  dg := {
    homComplex := M
    compPair := pair A s
    id := fun a => (s a a).proj (A.dg.id a)

    assoc := by
      intro i j k l x y z
      obtain ⟨x, rfl⟩ := (s _ _).onto x
      obtain ⟨y, rfl⟩ := (s _ _).onto y
      obtain ⟨z, rfl⟩ := (s _ _).onto z
      rw [pair_p A s fit, pair_p A s fit, pair_p A s fit, pair_p A s fit, A.dg.assoc]
    id_degree := fun a => (s a a).proj.preservesDegree (A.dg.id_degree a)
    id_closed := fun a => by rw [← (s a a).proj.commute_d, A.dg.id_closed]; exact map_zero (s a a).proj
    id_comp := by
      intro i j x
      obtain ⟨x, rfl⟩ := (s i j).onto x
      rw [pair_p A s fit, A.dg.id_comp]
    comp_id := by
      intro i j x
      obtain ⟨x, rfl⟩ := (s i j).onto x
      rw [pair_p A s fit, A.dg.comp_id]
  }
  filtration := R
  weightOperator_comp := fun a b d x y =>
    ((filteredMap_comp A s fit a b d).weightOperator ((product (M b d) (M a b)).e x y)).symm
  weightOperator_unit := fun a =>
    ((s a a).filteredMap.weightOperator _).symm.trans (congrArg _ (A.weightOperator_unit a))
  comp_mem := fun a b d _ _ _ _ hx hy =>
    (filteredMap_comp A s fit a b d).mem
      ((R b d).product_mem_convolution (R a b) le_rfl hx hy)
  unit_mem := fun a => (s a a).filteredMap.mem (A.unit_mem a)

abbrev truncation : Truncation c A where
  fixedObjects := TruncateHoms.fixedObjects A s fit
  fits := fit
  homQuotient := ⟨s, fun a b d x y => (pair_p A s fit a b d x y).symm,
    fun _ => rfl⟩

end TruncateHoms

def Truncation.canon (c : GradingBounds) {I : Type} (A : FixedObjects I) : Truncation c A :=
  TruncateHoms.truncation A (fun _ _ => (A.filtration _ _).splitTruncation c)
    (fun _ _ => WeightFiltration.trim_fits ..)

end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG

/-! ## `GradingBounds` change by quotient -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}

namespace SplitTruncation

open DG.DGCat.Subcomplexes
variable {P : WeightFiltration X} {Q : WeightFiltration Y} {R : WeightFiltration U}
  {S : WeightFiltration V}
variable (s : SplitTruncation d P R) (t : SplitTruncation d Q S)
variable {f : X ⟶ Y} {g : U ⟶ V}

lemma section_square (h : s.proj ≫ g = f ≫ t.proj) (pf : PreservesFiltration P Q f)
    (fit : R.Fits d) : s.sectionMap ≫ f = g ≫ t.sectionMap := by
  have q (x) : g (s.proj x) = t.proj (f x) := DFunLike.congr_fun h x
  apply DFunLike.ext
  intro y
  change f (s.sectionMap y) = t.sectionMap (g y)
  induction y using R.induction with
  | zero => simp
  | add y z a b => rw [map_add,map_add,map_add,map_add,a,b]
  | weight w y hw =>
    by_cases k : w ∈ d.weights
    · have q' : g y = t.proj (f (s.sectionMap y)) := by rw [← q,s.split]
      rw [q', t.leftInvOnWeights k (pf.eigenspace (s.preservesWeights.eigenspace hw))]
    · rw [fit.eq_zero_of_excluded k hw]; simp

lemma square_weakEq (h : s.proj ≫ g = f ≫ t.proj) (pf : PreservesFiltration P Q f)
    (pg : PreservesFiltration R S g)
    (a : R.Fits d) (b : S.Fits d)
    (w : ∀ n, WeakEq (pf.stage n)) (n) : WeakEq (pg.stage n) := by
  have sq := s.section_square t h pf a
  by_cases k : d.AtCutoff n
  · exact (pg.weakEq_top (a.top k) (b.top k)).mpr
      (weakEq_section (pf.weakEq_total w) _ _ _ _ s.section_comp t.section_comp sq h)
  · exact weakEq_section (w n)
      (submap _ _ s.sectionMap (fun _ h => s.section_mem k h)) (s.filteredMap.stage n)
      (submap _ _ t.sectionMap (fun _ h => t.section_mem k h)) (t.filteredMap.stage n)
      (DFunLike.ext _ _ fun _ => Subtype.ext (s.split _))
      (DFunLike.ext _ _ fun _ => Subtype.ext (t.split _))
      (DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun sq x.val))
      (DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun h x.val))

lemma square_surj (h : s.proj ≫ g = f ≫ t.proj) (pf : PreservesFiltration P Q f)
    (pg : PreservesFiltration R S g)
    (a : R.Fits d)
    (w : ∀ n, Function.Surjective (pf.stage n)) (n) :
    Function.Surjective (pg.stage n) := by
  intro y
  obtain ⟨j, hj, hj'⟩ :
      ∃ j, t.sectionMap y.val ∈ Q.F j ∧ (d.AtCutoff n ∨ j = n) := by
    by_cases k : d.AtCutoff n
    · obtain ⟨j, e⟩ := Q.exhaustive (t.sectionMap y.val)
      exact ⟨j, e, .inl k⟩
    · exact ⟨n, t.section_mem k y.property, .inr rfl⟩

  obtain ⟨x, hx⟩ := w j ⟨_, hj⟩
  have xs : s.proj x.val ∈ R.F n := by
    rcases hj' with k|rfl
    · rw [a.top k]; trivial
    · exact s.filteredMap.mem x.property
  have e : f x.val = t.sectionMap y.val := congrArg Subtype.val hx
  have k : g (s.proj x.val) = t.proj (f x.val) := DFunLike.congr_fun h x.val
  exact ⟨⟨_, xs⟩, Subtype.ext (k.trans (by rw [e, t.split]))⟩

end SplitTruncation

abbrev FilteredCat.loosen (h : d.Tighter c) : FilteredCat d ⥤ FilteredCat c where
  obj A := { A with fits := fun a b => (A.fits a b).looser h }
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

lemma FilteredCat.weakEq_loosen_iff (h : d.Tighter c) {A B} (f : A ⟶ B) :
    WeakEq ((FilteredCat.loosen h).map f) ↔ WeakEq f := Iff.rfl

namespace ChangeBounds

structure TruncationFamily (c d : GradingBounds) where
  truncation (A : FilteredCat c) : Truncation d (fixedObjects A)

namespace TruncationFamily

variable (E : TruncationFamily c d) {A B C : FilteredCat c}

abbrev obj (A : FilteredCat c) : FilteredCat d := (E.truncation A).filteredCat

abbrev μ (A : FilteredCat c) : A.underlying ⟶ (E.obj A).underlying :=
  (E.truncation A).μ

lemma full (A : FilteredCat c) : SurjectiveDG (E.μ A) := (E.truncation A).homQuotient.full

abbrev map (f : A ⟶ B) : E.obj A ⟶ E.obj B :=
  (E.truncation A).send (E.truncation B) f

lemma natural (f : A ⟶ B) :
    E.μ A ≫ (E.map f).underlying = f.underlying ≫ E.μ B :=
  (E.truncation A).μ_send (E.truncation B) f

lemma natural_assoc (f : A ⟶ B) {X : DG.DGCat} (k : (E.obj B).underlying ⟶ X) :
    E.μ A ≫ (E.map f).underlying ≫ k = f.underlying ≫ E.μ B ≫ k := by
  rw [← Category.assoc, natural, Category.assoc]

lemma map_id (A : FilteredCat c) : E.map (𝟙 A) = 𝟙 _ := by
  apply FilteredCat.hom_ext
  have := (E.full A).epi
  rw [← cancel_epi (E.μ A), natural]
  exact Category.id_comp _ |>.trans (Category.comp_id _).symm

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    E.map (f ≫ g) = E.map f ≫ E.map g := by
  apply FilteredCat.hom_ext
  have := (E.full A).epi
  rw [← cancel_epi (E.μ A), natural]
  change (_ ≫ _) ≫ _ = _ ≫ (E.map f).underlying ≫ (E.map g).underlying
  rw [Category.assoc, natural_assoc, natural]

abbrev cast : FilteredCat c ⥤ FilteredCat d where
  obj := E.obj
  map := E.map
  map_id := E.map_id
  map_comp := E.map_comp

abbrev reflectionMap : FilteredCat.incl c ⟶ E.cast ⋙ FilteredCat.incl d where
  app A := (E.truncation A).homQuotient.map
  naturality _ _ f := FilteredCat.hom_ext (E.natural f).symm

abbrev fiber (A : FilteredCat c) (a b : A.Obj) := (E.truncation A).homQuotient.fiber a b

lemma square (f : A ⟶ B) (a b : A.Obj) :
    (E.fiber A a b).proj ≫ (E.map f).underlying.map a b =
      f.underlying.map a b ≫ (E.fiber B _ _).proj :=
  DGCat.on_congr (E.natural f) (a := a) (b := b) rfl rfl rfl rfl

lemma weakEq_fiber (f : A ⟶ B) (a b : A.Obj)
    (w : ∀ n, WeakEq ((f.filteredMap a b).stage n)) :
    ∀ n, WeakEq (((E.cast.map f).filteredMap a b).stage n) :=
  (E.fiber A a b).square_weakEq _ (E.square f a b)
    (f.filteredMap a b) ((E.map f).filteredMap a b)
    ((E.obj A).fits a b) ((E.obj B).fits ..) w

lemma surj_fiber (f : A ⟶ B) (a b : A.Obj)
    (w : ∀ n, Function.Surjective ((f.filteredMap a b).stage n)) :
    ∀ n, Function.Surjective (((E.cast.map f).filteredMap a b).stage n) :=
  (E.fiber A a b).square_surj _ (E.square f a b)
    (f.filteredMap a b) ((E.map f).filteredMap a b)
    ((E.obj A).fits a b) w

lemma homotopical : Homotopical E.cast := by
  intro A B f wf
  refine ⟨fun a b => E.weakEq_fiber f a b (wf.1 a b), ?_⟩
  intro b
  obtain ⟨a, e⟩ := wf.2 b
  exact ⟨a, e.map (DGCat.quasiFunctor ((FilteredCat.stageZero GradingBounds.full).map
          (E.reflectionMap.app B)))⟩

variable (h : d.Tighter c)

abbrev unitNat : 𝟭 (FilteredCat c) ⟶ E.cast ⋙ FilteredCat.loosen h where
  app A := E.reflectionMap.app A
  naturality _ _ f := E.reflectionMap.naturality f

abbrev counitApp (Z : FilteredCat d) : E.obj ((FilteredCat.loosen h).obj Z) ⟶ Z :=
  let I := (FilteredCat.loosen h).obj Z
  (E.truncation I).homQuotient.descend (Z := fixedObjects Z) Z.fits (fixedObjects Z).id

lemma counitApp_comp_eq_id (Z : FilteredCat d) :
    E.μ ((FilteredCat.loosen h).obj Z) ≫ (E.counitApp h Z).underlying = 𝟙 _ :=
  (E.truncation ((FilteredCat.loosen h).obj Z)).homQuotient.map_descend (Z := fixedObjects Z) Z.fits
    (fixedObjects Z).id

lemma counitApp_comp_eq_id_assoc (Z : FilteredCat d) {X : DG.DGCat} (k : Z.underlying ⟶ X) :
    E.μ ((FilteredCat.loosen h).obj Z) ≫ (E.counitApp h Z).underlying ≫ k = k := by
  rw [← Category.assoc, counitApp_comp_eq_id]
  exact Category.id_comp _

lemma counitApp_iso (Z : FilteredCat d) : IsIso (E.counitApp h Z) := by
  let I := (FilteredCat.loosen h).obj Z
  refine ⟨(E.truncation I).homQuotient.map, ?_, FilteredCat.hom_ext (E.counitApp_comp_eq_id h Z)⟩
  apply FilteredCat.hom_ext
  have := (E.full I).epi
  change (E.counitApp h Z).underlying ≫ E.μ I = 𝟙 _
  rw [← cancel_epi (E.μ I), Category.comp_id]
  unfold I
  rw [counitApp_comp_eq_id_assoc]

abbrev counitNat : FilteredCat.loosen h ⋙ E.cast ⟶ 𝟭 (FilteredCat d) where
  app := E.counitApp h
  naturality := by
    intro Z W f
    have := (E.full ((FilteredCat.loosen h).obj Z)).epi
    apply FilteredCat.hom_ext
    change (E.map ((FilteredCat.loosen h).map f)).underlying ≫ _ = _ ≫ _
    rw [← cancel_epi (E.μ ((FilteredCat.loosen h).obj Z)), natural_assoc,
      counitApp_comp_eq_id, counitApp_comp_eq_id_assoc]
    exact Category.comp_id _

def adj : E.cast ⊣ FilteredCat.loosen h where
  unit := E.unitNat h
  counit := E.counitNat h
  left_triangle_components A := by
    apply FilteredCat.hom_ext
    change (E.map ((E.unitNat h).app A)).underlying ≫ (E.counitApp h (E.obj A)).underlying = 𝟙 _
    have := (E.full A).epi
    rw [← cancel_epi (E.μ A)]
    erw [E.natural_assoc ((E.unitNat h).app A), E.counitApp_comp_eq_id h (E.obj A)]
    rfl
  right_triangle_components Z := FilteredCat.hom_ext (E.counitApp_comp_eq_id h Z)

instance : IsIso (E.adj h).counit := by
  have : ∀ Z, IsIso ((E.adj h).counit.app Z) := fun Z => E.counitApp_iso h Z
  exact NatIso.isIso_of_isIso_app _

end TruncationFamily

abbrev Truncation.refl {I : Type} (A : FixedObjects I) (h : A.Fits c) : Truncation c A :=
  ⟨A, h, .refl ..⟩

abbrev TruncationFamily.loosen (h : d.Tighter c) : TruncationFamily d c where
  truncation A := .refl (fixedObjects A) ((FilteredCat.loosen h).obj A).fits

abbrev splitTruncationCut (d : GradingBounds) (P : WeightFiltration X) :
    SplitTruncation d P (P.cut d) where
  proj := 𝟙 _
  filteredMap := P.toCut d
  sectionMap := 𝟙 _
  split _ := rfl
  preservesWeights := rfl
  section_mem := by
    intro n k x hx
    change x ∈ P.cutF d n at hx
    rw [WeightFiltration.cut_eq _ _ k] at hx
    exact hx
  leftInvOnWeights := fun _ _ _ _ => rfl

/-- A cutoff quotient with the same underlying chains. -/
abbrev Truncation.cut (d : GradingBounds) {I : Type} (A : FixedObjects I)
    (mask : ∀ a b w, w ∉ d.weights → (A.filtration a b).weightSpace w = ⊥) :
    Truncation d A where
  fixedObjects := {
    dg := A.dg
    filtration := fun a b => (A.filtration a b).cut d
    weightOperator_comp := A.weightOperator_comp
    weightOperator_unit := A.weightOperator_unit
    comp_mem := fun _ _ _ _ _ _ _ => FilteredCat.comp_cut GradingBounds.full d A.unboundedCat
    unit_mem := fun a => (A.filtration a a).le_cut d 0 (A.unit_mem a)
  }

  fits := fun a b =>
    ⟨mask a b, fun n hn => (A.filtration a b).cut_top d ⟨n, hn, le_rfl⟩⟩
  homQuotient := ⟨fun _ _ => splitTruncationCut d _, fun _ _ _ _ _ => rfl, fun _ => rfl⟩

abbrev TruncationFamily.cut (h : c.weights ⊆ d.weights) : TruncationFamily c d where
  truncation A := Truncation.cut d (fixedObjects A)
    (fun a b w hw => (A.fits a b).mask w (fun k => hw (h k)))

def TruncationFamily.reflect (c d : GradingBounds) : TruncationFamily c d where
  truncation A := Truncation.canon d (fixedObjects A)

end ChangeBounds

namespace FilteredCat
open ChangeBounds

def reflect (c d : GradingBounds) : FilteredCat c ⥤ FilteredCat d :=
  (TruncationFamily.reflect c d).cast

lemma homotopical_reflect (c d : GradingBounds) : Homotopical (reflect c d) :=
  (TruncationFamily.reflect c d).homotopical

def reflectAdj (h : d.Tighter c) : reflect c d ⊣ loosen h :=
  (TruncationFamily.reflect c d).adj h

instance (h : d.Tighter c) : IsIso (reflectAdj h).counit :=
  inferInstanceAs (IsIso ((TruncationFamily.reflect c d).adj h).counit)

abbrev reflectFiber (d : GradingBounds) (A : FilteredCat c) (a b : A.Obj) :
    SplitTruncation d (A.filtration a b) (((reflect c d).obj A).filtration a b) :=
  (A.filtration a b).splitTruncation d

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
