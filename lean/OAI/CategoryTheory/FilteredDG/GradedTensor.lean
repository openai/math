import OAI.CategoryTheory.FilteredDG.GradedTensorProjection
import OAI.CategoryTheory.FilteredDG.MonoidalReflection

/-!
The leading-term tensor comparison descends through compatible truncations and gives the monoidal
structure on the associated graded functor.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}

namespace WeightFiltration

variable (P : WeightFiltration X) (u : Weight)

lemma gr_induction_at (v) {motive : P.gr → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (lc : ∀ (n : ℕ) w, w + n • u = v → ∀ x hx, x ∈ P.weightSpace w →
      motive (P.leadingTerm n x hx)) (z) (hz : z ∈ (P.grading u).weightSpace v) : motive z := by
  rw [← (P.grading u).component_of hz]
  clear hz
  induction z using P.gr_weight_induction with
  | zero => simpa
  | add x y a b => rw [map_add]; exact add _ _ a b
  | lc n w x hx hw =>
    have k := P.leadingTerm_weight u n x hx w hw
    by_cases e : w + n • u = v
    · subst v; rw [component_of _ k]; exact lc n w rfl x hx hw
    · rw [component_complementWeight _ k e]; exact zero

end WeightFiltration

namespace SplitTruncation

variable {P : WeightFiltration X} {Q : WeightFiltration Y} {R : WeightFiltration Z}
variable (s : SplitTruncation d P Q)

attribute [local irreducible] WeightFiltration.gr WeightFiltration.leadingTerm
  PreservesFiltration.gr

abbrev grading (h : PreservesFiltration Q P s.sectionMap) (u : Weight) :
    SplitTruncation d (P.grading u) (Q.grading u) where
  proj := s.filteredMap.gr
  filteredMap := s.filteredMap.grading u
  sectionMap := h.gr
  split := by
    intro y
    induction y using Q.gr_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,a,b]
    | lc n y hy =>
      rw [PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm]
      exact Q.leadingTerm_congr rfl (s.split y) _ _
  preservesWeights := WeightFiltration.preservesWeights_of_filteredMap (h.grading u)
  section_mem := by intros; trivial
  leftInvOnWeights := by
    intro v hv
    refine P.gr_induction_at u v (by simp)
      (fun _ _ a b => by rw [map_add, map_add, a, b]) ?_
    intro n w e x hx hw
    subst v
    rw [PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm]
    exact P.leadingTerm_congr rfl (s.leftInvOnWeights (d.lower
      (show w ≤ w + n • u by constructor <;> simp) hv) hw) _ _

lemma section_preservesFiltration [GradingBounds.UnboundedOrZero c.cutoff]
    (t : SplitTruncation c (P.convolution Q) R)
    (p : P.Fits c) (q : Q.Fits c) :
    PreservesFiltration R (P.convolution Q) t.sectionMap where
  weightOperator := WeightFiltration.preservesWeights_iff.mp t.preservesWeights
  mem := by
    intro n z hz
    rcases GradingBounds.UnboundedOrZero.cases (cut := c.cutoff) with e|e
    · exact t.section_mem (GradingBounds.not_atCutoff e _) hz
    · rw [WeightFiltration.convolution_full (p.cut _ e) (q.cut _ e)]
      trivial

open ChangeBounds

/-- An isomorphism with full source filtration. -/
abbrev ofTrivialFiltration (d : GradingBounds) (f : X ⟶ Y) (ret : InverseData f)
    (p : PreservesFiltration P Q f)
    (h : ∀ n, P.F n = ⊤) : SplitTruncation d P Q where
  proj := f
  filteredMap := p
  sectionMap := ret.inv
  split := ret.hom_inv_apply
  preservesWeights := WeightFiltration.PreservesWeights.inv (e := ret.iso) (WeightFiltration.preservesWeights_of_filteredMap p)
  section_mem := fun n _ _ _ => by rw [h]; trivial
  leftInvOnWeights := fun _ _ x _ => DFunLike.congr_fun ret.hom_inv x

end SplitTruncation

end

end OAI.CategoryTheory.FilteredDG

/-!
## Grading raw tensor

The leading-coefficient comparisons assemble to dg functors.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

attribute [local irreducible] WeightFiltration.gr WeightFiltration.grMul PreservesFiltration.gr
  WeightFiltration.leadingTerm

namespace ChangeBounds.TotalGrTensor
open FilteredCat FilteredCat.Grade

local notation "C" => FilteredCat GradingBounds.full
local notation "F" => grTotal GradingBounds.full

variable (A B : C)

abbrev fiber (a b : A.Obj × B.Obj) :=
  (A.filtration a.1 b.1).grMul (B.filtration a.2 b.2)

lemma fiber_leadingTerm (a b : A.Obj × B.Obj) (m n x y hx hy) :
    fiber A B a b ((product _ _).e ((A.filtration a.1 b.1).leadingTerm m x hx)
      ((B.filtration a.2 b.2).leadingTerm n y hy)) =
      ((A ⊗ B).filtration a b).leadingTerm (m+n) ((product _ _).e x y)
        (WeightFiltration.product_mem_convolution _ _ le_rfl hx hy) :=
  WeightFiltration.grMul_leadingTerm _ _ _ _ _ _ _ _

lemma mul (a b d : A.Obj × B.Obj) (s t) :
    fiber A B a d
        ((Tensor.pair (comp A a.1 b.1 d.1) (comp B a.2 b.2 d.2)).e s t) =
      (comp (A ⊗ B) a b d).e (fiber A B b d s) (fiber A B a b t) := by
  induction s using (A.filtration b.1 d.1).tensor_gr_induction (B.filtration b.2 d.2) with
  | zero => simp
  | add x y p q => simp only [map_add,LinearMap.add_apply,p,q]
  | pair i j _ _ x y hx hy _ dy =>
    induction t using (A.filtration a.1 b.1).tensor_gr_induction (B.filtration a.2 b.2) with
    | zero => simp
    | add s t p q => simp only [map_add,p,q]
    | pair k l _ _ w z hw hz dw _ =>
      rewrite [Tensor.pair_eq _ _ ((B.filtration ..).leadingTerm_in_G hy dy)
        ((A.filtration ..).leadingTerm_in_G hw dw),
        map_smul, comp_leadingTerm, comp_leadingTerm, fiber_leadingTerm, fiber_leadingTerm, fiber_leadingTerm, comp_leadingTerm]
      symm
      exact ((A ⊗ B).filtration a d).leadingTerm_smul_congr (by omega : i+j+(k+l) = i+k+(j+l))
        (Tensor.pair_eq (A.underlying.comp _ _ _) (B.underlying.comp _ _ _) dy dw x z) _ _

abbrev mulMap : (F).obj A ⊗ (F).obj B ⟶ (F).obj (A ⊗ B) where
  obj x := x
  map := fiber A B
  map_comp := mul A B _ _ _
  map_unit a := fiber_leadingTerm A B a a 0 0 _ _ (A.unit_mem _) (B.unit_mem _)

local notation "U₀" => 𝟙_ C

abbrev unitMap : 𝟙_ DG.DGCat ⟶ (F).obj U₀ where
  obj x := x
  map _ _ := WeightFiltration.grUnit
  map_comp := by
    intro a b d x y
    unfold WeightFiltration.grUnit
    erw [WeightFiltration.leadingTermPlain_apply, WeightFiltration.leadingTermPlain_apply,
        WeightFiltration.leadingTermPlain_apply]
    exact (comp_leadingTerm U₀ a b d 0 0 x y trivial trivial).symm
  map_unit a := WeightFiltration.leadingTermPlain_apply _ _

lemma natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ((F).map f ⊗ₘ (F).map g) ≫ mulMap A' B' = mulMap A B ≫ (F).map (f ⊗ₘ g) :=
  DGCat.hom_ext (fun _ => rfl) fun a b =>
    (A.filtration a.1 b.1).grMul_natural (B.filtration a.2 b.2)
      (f.filteredMap ..) (g.filteredMap ..)

lemma left :
    (λ_ ((F).obj A)).hom =
      whiskerRight unitMap ((F).obj A) ≫ mulMap U₀ A ≫ (F).map (λ_ A).hom :=
  DGCat.hom_ext (fun _ => rfl) fun a b => (A.filtration a.2 b.2).grMul_left

lemma right :
    (ρ_ ((F).obj A)).hom =
      whiskerLeft ((F).obj A) unitMap ≫ mulMap A U₀ ≫ (F).map (ρ_ A).hom :=
  DGCat.hom_ext (fun _ => rfl) fun a b => (A.filtration a.1 b.1).grMul_right

lemma assoc (D : C) :
    whiskerRight (mulMap A B) ((F).obj D) ≫ mulMap (A ⊗ B) D ≫
        (F).map (α_ A B D).hom =
      (α_ _ _ _).hom ≫ whiskerLeft ((F).obj A) (mulMap B D) ≫ mulMap A (B ⊗ D) :=
  DGCat.hom_ext (fun _ => rfl) fun a b =>
    (A.filtration a.1.1 b.1.1).grMul_assoc (B.filtration a.1.2 b.1.2) (D.filtration a.2 b.2)

lemma braid :
    mulMap A B ≫ (F).map (β_ A B).hom =
      (β_ _ _).hom ≫ mulMap B A :=
  DGCat.hom_ext (fun _ => rfl) fun a b =>
    (A.filtration a.1 b.1).grMul_braid (B.filtration a.2 b.2)

abbrev lax : (F).LaxBraided where
  ε := unitMap
  μ := mulMap
  μ_natural_left f X := by
    have h := natural f (𝟙 X)
    rw [(F).map_id X, tensorHom_id, tensorHom_id] at h
    exact h
  μ_natural_right X f := by
    have h := natural (𝟙 X) f
    rw [(F).map_id X, id_tensorHom, id_tensorHom] at h
    exact h
  left_unitality := left
  right_unitality := right
  associativity := TotalGrTensor.assoc
  braided := braid

abbrev unitInverseData : InverseData unitMap :=
  dgInverseData _ (Equiv.refl _) (fun _ => rfl)
    (fun _ _ => InverseData.ofIso (inferInstanceAs (IsIso WeightFiltration.grUnit)))

abbrev mulInverseData : InverseData (mulMap A B) :=
  dgInverseData _ (Equiv.refl _) (fun _ => rfl)
    (fun a b => InverseData.ofIso (inferInstanceAs (IsIso (fiber A B a b))))

abbrev braided : (F).Braided :=
  letI := lax
  toBraided _ unitInverseData mulInverseData

end ChangeBounds.TotalGrTensor

end

end OAI.CategoryTheory.FilteredDG

/-! ## Associated grading (total) -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace ChangeBounds.TotalGrTensor
open FilteredCat

attribute [local instance] braided

abbrev laxTotal (c : GradingBounds) :
    (grTotal c).LaxBraided := by
  exact (inferInstance : (incl c ⋙ grTotal GradingBounds.full).LaxBraided)

abbrev strongTotal (c : GradingBounds) [c.TensorCompatible GradingBounds.full] :
    (grTotal c).Braided := by
  exact (inferInstance : (incl c ⋙ grTotal GradingBounds.full).Braided)

end ChangeBounds.TotalGrTensor

namespace FilteredCat

open ChangeBounds Functor.LaxMonoidal
variable {c : GradingBounds}

instance : (grTotal c).LaxBraided := TotalGrTensor.laxTotal c

instance [c.TensorCompatible GradingBounds.full] : (grTotal c).Braided :=
  TotalGrTensor.strongTotal c

variable (A B : FilteredCat c)

lemma grTotal_μ_leadingTerm (i j : A.Obj × B.Obj) (m n x y hx hy) :
    (μ (grTotal c) A B).map i j
        ((product (A.filtration i.1 j.1).gr (B.filtration i.2 j.2).gr).e
          ((A.filtration i.1 j.1).leadingTerm m x hx) ((B.filtration i.2 j.2).leadingTerm n y hy)) =
      ((A ⊗ B).filtration i j).leadingTerm (m+n) ((FilteredCat.tensorTruncation A B i j).proj
          ((product _ _).e x y))
        ((FilteredCat.tensorTruncation A B i j).filteredMap.mem
            (WeightFiltration.product_mem_convolution _ _ le_rfl hx hy)) :=
  (congrArg (FilteredCat.tensorTruncation A B i j).filteredMap.gr
    (WeightFiltration.grMul_leadingTerm _ _ m n x y hx hy)).trans ((FilteredCat.tensorTruncation A B i j).filteredMap.gr_leadingTerm ..)

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace ChangeBounds.GradingTensor

open FilteredCat Functor.LaxMonoidal

variable {c d : GradingBounds} {u : Weight}
variable (m : ShiftAllowed c d u)
variable (A B : FilteredCat c)

local notation "G" => grading c d u m

abbrev mulSource :=
  (fixedObjects ((G).obj A)).convolution (fixedObjects ((G).obj B))

abbrev rawMul : FixedObjects.Hom (mulSource m A B) (fixedObjects ((G).obj (A ⊗ B))) where
  underlying := μ (grTotal c) A B
  filteredMap i j :=
    (WeightFiltration.grMul_filteredMap (A.filtration i.1 j.1) (B.filtration i.2 j.2) u).comp
      ((FilteredCat.tensorTruncation A B i j).filteredMap.grading u)

abbrev sourceTruncation : Truncation d (mulSource m A B) :=
  (ChangeBounds.tensorTruncation d).pair ((G).obj A) ((G).obj B)

abbrev mul :
    (G).obj A ⊗ (G).obj B ⟶ (G).obj (A ⊗ B) :=
  (sourceTruncation m A B).homQuotient.descend
    (Z := fixedObjects ((G).obj (A ⊗ B))) ((G).obj (A ⊗ B)).fits (rawMul m A B)

lemma mul_eq :
    tensorComparison ((G).obj A) ((G).obj B) ≫ (mul m A B).underlying =
      μ (grTotal c) A B :=
  (sourceTruncation m A B).homQuotient.map_descend
    (Z := fixedObjects ((G).obj (A ⊗ B))) ((G).obj (A ⊗ B)).fits (rawMul m A B)

abbrev unit : 𝟙_ (FilteredCat d) ⟶ (G).obj (𝟙_ (FilteredCat c)) :=
  ⟨TotalGrTensor.unitMap, fun _ _ => WeightFiltration.leadingTermPlain_filteredMap _ u⟩

abbrev idTo :
    grTotal c ⟶ (G) ⋙ total d :=
  𝟙 _

abbrev triangle :
    (tensorLift d).Triangle (grTotal c) (G) where
  η := idTo m
  cover X := SurjectiveDG.id _
  unit := unit m
  mul := mul m
  e_unit := DGCat.unit_ext rfl
  e_mul X Y := by
    change ((𝟙 ((G).obj X).underlying ⊗ₘ 𝟙 ((G).obj Y).underlying) ≫ tensorComparison _ _) ≫
      (mul m X Y).underlying = μ (grTotal c) X Y
    rw [id_tensorHom_id, Category.id_comp]
    exact mul_eq m X Y

abbrev unitTruncation : Truncation d FixedObjects.tensorUnit where
  fixedObjects := fixedObjects ((G).obj (𝟙_ (FilteredCat c)))
  fits := ((G).obj (𝟙_ (FilteredCat c))).fits
  homQuotient := {
    fiber := fun _ _ => SplitTruncation.ofTrivialFiltration d WeightFiltration.grUnit (InverseData.ofIso inferInstance)
      (WeightFiltration.leadingTermPlain_filteredMap _ u) (fun _ => rfl)
    comp := fun a b _ x y => (unit m).underlying.map_comp (a := a) (b := b) x y
    unit := (unit m).underlying.map_unit
  }

abbrev unitInverseData : InverseData (unit m) :=
  MonoidalChange.comparisonInverse (.refl FixedObjects.tensorUnit (FixedObjects.tensorUnit_fits d))
    (unitTruncation m)

variable [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d]

abbrev fiberTruncation (i j : A.Obj × B.Obj) :
    SplitTruncation d ((mulSource m A B).filtration i j) (((G).obj (A ⊗ B)).filtration i j) :=
  let P := A.filtration i.1 j.1
  let Q := B.filtration i.2 j.2
  let t := FilteredCat.tensorTruncation A B i j
  let p := A.fits i.1 j.1
  let q := B.fits i.2 j.2
  (SplitTruncation.ofTrivialFiltration d (P.grMul Q) (InverseData.ofIso inferInstance)
      (P.grMul_filteredMap Q u)
    (WeightFiltration.convolution_full rfl rfl)).trans
    ((changeTensorBounds t p q d).grading (t.section_preservesFiltration p q) u)

abbrev targetTruncation : Truncation d (mulSource m A B) where
  fixedObjects := fixedObjects ((G).obj (A ⊗ B))
  fits := ((G).obj (A ⊗ B)).fits
  homQuotient := {
    fiber := fiberTruncation m A B
    comp := fun _ _ _ x y => (rawMul m A B).underlying.map_comp x y
    unit := (rawMul m A B).underlying.map_unit
  }

abbrev mulInverseData : InverseData (mul m A B) :=
  MonoidalChange.comparisonInverse (sourceTruncation m A B) (targetTruncation m A B)

end ChangeBounds.GradingTensor

end

end OAI.CategoryTheory.FilteredDG

/-! ## Monoidality of associated grading -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds} {u : Weight}

lemma GradingBounds.TensorCompatible.truncateFirst [c.TensorCompatible d] :
    c.truncateFirst.TensorCompatible d.truncateFirst where
  addWeights := fun _ _ a b h => ⟨GradingBounds.TensorCompatible.addWeights a.1 b.1 h.1, h.2⟩
  compatibleCutoff := GradingBounds.TensorCompatible.compatibleCutoff (c := c) (d := d)

instance :
    GradingBounds.gradedFiltered.truncateFirst.TensorCompatible
      GradingBounds.bigraded.truncateFirst :=
  GradingBounds.TensorCompatible.truncateFirst (c := GradingBounds.gradedFiltered)
    (d := GradingBounds.bigraded)

namespace FilteredCat
open ChangeBounds Functor.LaxMonoidal

variable (m : ShiftAllowed c d u)

instance : (grading c d u m).LaxBraided :=
  (GradingTensor.triangle m).lax

instance [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d] :
    (grading c d u m).Braided :=
  toBraided _ (GradingTensor.unitInverseData m) (fun X Y => GradingTensor.mulInverseData m X Y)

variable (A B : FilteredCat c)

lemma grading_μ :
    tensorComparison ((grading c d u m).obj A) ((grading c d u m).obj B) ≫
        (μ (grading c d u m) A B).underlying =
      μ (grTotal c) A B :=
  GradingTensor.mul_eq m A B

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

/-! ## Associated grading and varying bounds -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace FilteredCat

variable {c d c' d' : GradingBounds} {u : Weight}

open Functor.LaxMonoidal

lemma underlyingTensorMap_grading (m : ShiftAllowed c d u) (A B : FilteredCat c) :
    underlyingTensorMap (grading c d u m) A B = μ (grTotal c) A B :=
  grading_μ m A B

lemma grTotal_loosen_μ (h : c.Tighter d) (A B : FilteredCat c) :
    μ (grTotal d) ((loosen h).obj A) ((loosen h).obj B) ≫
        (grTotal d).map (μ (loosen h) A B) =
      μ (grTotal c) A B := by
  let f := μ (incl d) ((loosen h).obj A) ((loosen h).obj B)
  let g := (incl d).map (μ (loosen h) A B)
  have e : f ≫ g = μ (incl c) A B := hom_ext (loosen_μ h A B)
  change ChangeBounds.TotalGrTensor.mulMap ((incl c).obj A) ((incl c).obj B) ≫
    (grTotal GradingBounds.full).map f ≫ (grTotal GradingBounds.full).map g =
      ChangeBounds.TotalGrTensor.mulMap ((incl c).obj A) ((incl c).obj B) ≫
        (grTotal GradingBounds.full).map (μ (incl c) A B)
  rw [← (grTotal GradingBounds.full).map_comp, e]

variable (h : c.Tighter c') (k : d.Tighter d')
variable (m : ShiftAllowed c d u) (m' : ShiftAllowed c' d' u)

abbrev grLoosen :
    loosen h ⋙ grading c' d' u m' ≅ grading c d u m ⋙ loosen k :=
  Iso.refl _

lemma grLoosen_isMonoidal :
    NatTrans.IsMonoidal (grLoosen h k m m').hom := by
  apply isMonoidal_of_underlyingTensorMap _ rfl
  intro X Y
  rw [underlyingTensorMap_comp_loosen, underlyingTensorMap_grading, underlyingTensorMap_comp,
      underlyingTensorMap_grading]
  change (𝟙 ((grTotal c).obj X) ⊗ₘ 𝟙 ((grTotal c).obj Y)) ≫ _ =
    μ (grTotal c') _ _ ≫ (grTotal c').map (μ (loosen h) X Y)
  rw [grTotal_loosen_μ, id_tensorHom_id]
  rfl

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
