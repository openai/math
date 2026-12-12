import OAI.CategoryTheory.FilteredDG.AssociatedGraded

/-!
Composition descends to the associated graded Hom complexes. The filtration index can be added to
either weight coordinate.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

namespace Grade

variable {c : GradingBounds} (A : FilteredCat c)

abbrev gradedHom (a b : A.Obj) := (A.filtration a b).gr

def comp (a b d : A.Obj) : Pairing (gradedHom A b d) (gradedHom A a b) (gradedHom A a d) :=
  (A.filtration b d).grPair (A.filtration a b) (A.filtration a d) (A.underlying.comp a b d)
    (fun _ _ _ _ hx hy => A.comp_mem hx hy)

lemma comp_leadingTerm (a b d : A.Obj) (m n : ℕ) (x y hx hy) :
    (comp A a b d).e ((A.filtration b d).leadingTerm m x hx)
      ((A.filtration a b).leadingTerm n y hy) =
      (A.filtration a d).leadingTerm (m+n) ((A.underlying.comp a b d).e x y) (A.comp_mem hx hy) :=
  (A.filtration b d).grPair_leadingTerm (A.filtration a b) (A.filtration a d)
    (A.underlying.comp a b d)
    (fun _ _ _ _ hx hy => A.comp_mem hx hy) m n x y hx hy

def unit (a : A.Obj) : gradedHom A a a :=
  (A.filtration a a).leadingTerm 0 (A.underlying.unit a) (A.unit_mem a)

lemma unit_cycle (a : A.Obj) : unit A a ∈ (gradedHom A a a).cx.cycles 0 := by
  refine ((A.filtration a a).lead 0).maps_cycles ?_
  exact ⟨((A.underlying.homComplex a a).cx.mem_restrict _).mpr A.underlying.unit_deg,
    Subtype.ext (A.underlying.unit_closed a)⟩

attribute [local irreducible] WeightFiltration.gr WeightFiltration.leadingTerm comp

lemma assoc {a b d e : A.Obj} (z : gradedHom A d e) (y : gradedHom A b d) (x : gradedHom A a b) :
    (comp A a d e).e z ((comp A a b d).e y x) =
      (comp A a b e).e ((comp A b d e).e z y) x := by
  induction z using (A.filtration d e).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | lc i z hz =>
    induction y using (A.filtration b d).gr_induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
    | lc j y hy =>
      induction x using (A.filtration a b).gr_induction with
      | zero => simp
      | add _ _ h k => simp only [map_add,h,k]
      | lc k x hx =>
        rewrite [comp_leadingTerm, comp_leadingTerm, comp_leadingTerm, comp_leadingTerm]
        exact (A.filtration a e).leadingTerm_congr (add_assoc ..).symm
          (A.underlying.assoc' z y x) _ _

lemma comp_unit (a b : A.Obj) (x : gradedHom A a b) :
    (comp A a a b).e x (unit A a) = x := by
  induction x using (A.filtration a b).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | lc n x hx =>
    rewrite [unit, comp_leadingTerm]
    exact (A.filtration a b).leadingTerm_congr (add_zero _) (A.underlying.id_comp x) _ _

lemma unit_comp (a b : A.Obj) (x : gradedHom A a b) :
    (comp A a b b).e (unit A b) x = x := by
  induction x using (A.filtration a b).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | lc n x hx =>
    rewrite [unit, comp_leadingTerm]
    exact (A.filtration a b).leadingTerm_congr (zero_add _) (A.underlying.comp_id x) _ _

abbrev underlying : DG.DGCat where
  Obj := A.Obj
  homComplex := gradedHom A
  comp := comp A
  assoc' := assoc A
  units := {
    u := unit A
    deg := fun _ => (unit_cycle ..).1
    d := fun _ => (unit_cycle ..).2
    before := comp_unit A
    after := unit_comp A }

lemma weightOperator_comp (u : Weight) {a b d : A.Obj}
    (x : gradedHom A b d) (y : gradedHom A a b) :
    (A.filtration a d).gradedOperator u ((comp A a b d).e x y) =
      (comp A a b d).e ((A.filtration b d).gradedOperator u x)
        ((A.filtration a b).gradedOperator u y) := by
  induction x using (A.filtration b d).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | lc m x hx =>
    induction y using (A.filtration a b).gr_induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | lc n y hy =>
      rewrite [comp_leadingTerm, WeightFiltration.gradedOperator_leadingTerm, WeightFiltration.gradedOperator_leadingTerm, WeightFiltration.gradedOperator_leadingTerm,
        map_smul (comp A a b d).e, LinearMap.smul_apply, map_smul, comp_leadingTerm,
        smul_smul, add_smul, eigenvalue_add]
      exact congrArg (fun z => _ • z)
        ((A.filtration a d).leadingTerm_congr rfl (A.weightOperator_comp x y) _ _)

lemma weightOperator_unit (u : Weight) (a : A.Obj) :
    (A.filtration a a).gradedOperator u (unit A a) = unit A a := by
  rewrite [unit, WeightFiltration.gradedOperator_leadingTerm, zero_smul, eigenvalue_zero, one_smul]
  exact (A.filtration a a).leadingTerm_congr rfl (A.weightOperator_unit a) _ _

variable {A} {B C : FilteredCat c}

lemma map_comp_mul (f : A ⟶ B) {a b d : A.Obj} (x : gradedHom A b d) (y : gradedHom A a b) :
    (f.filteredMap a d).gr ((comp A a b d).e x y) =
      (comp B _ _ _).e ((f.filteredMap b d).gr x) ((f.filteredMap a b).gr y) := by
  induction x using (A.filtration b d).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | lc m x hx =>
    induction y using (A.filtration a b).gr_induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | lc n y hy =>
      rewrite [comp_leadingTerm, PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm, comp_leadingTerm]
      exact (B.filtration _ _).leadingTerm_congr rfl (f.underlying.map_comp x y) _ _

lemma map_unit (f : A ⟶ B) (a : A.Obj) :
    (f.filteredMap a a).gr (unit A a) = unit B (f.underlying.obj a) := by
  rewrite [unit, PreservesFiltration.gr_leadingTerm]
  exact (B.filtration _ _).leadingTerm_congr rfl (f.underlying.map_unit a) _ _

abbrev map (f : A ⟶ B) : underlying A ⟶ underlying B where
  obj := f.underlying.obj
  map a b := (f.filteredMap a b).gr
  map_comp := map_comp_mul f
  map_unit := map_unit f

lemma map_id : map (𝟙 A) = 𝟙 (underlying A) := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => DFunLike.ext _ _ fun x => ?_
  change ((𝟙 A : A ⟶ A).filteredMap a b).gr x = x
  induction x using (A.filtration a b).gr_induction with
  | zero => simp
  | add _ _ h k =>
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) h k)
  | lc n x hx => exact PreservesFiltration.gr_leadingTerm ..

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    map (f ≫ g) = map f ≫ map g := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => DFunLike.ext _ _ fun x => ?_
  change ((f ≫ g).filteredMap a b).gr x = (g.filteredMap _ _).gr ((f.filteredMap a b).gr x)
  induction x using (A.filtration a b).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | lc n x hx =>
    rewrite [PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm]
    rfl

end Grade

abbrev grTotal (c : GradingBounds) : FilteredCat c ⥤ DG.DGCat where
  obj := Grade.underlying
  map := Grade.map
  map_id _ := Grade.map_id
  map_comp := Grade.map_comp

def ShiftAllowed (c d : GradingBounds) (u : Weight) : Prop :=
  ∀ w ∈ c.weights, ∀ n : ℕ, w + n • u ∈ d.weights

abbrev grading (c d : GradingBounds) (u : Weight) (mask : ShiftAllowed c d u) :
    FilteredCat c ⥤ FilteredCat d where
  obj A := {
    underlying := Grade.underlying A
    filtration := fun a b => (A.filtration a b).grading u
    weightOperator_comp := fun {_ _ _} => Grade.weightOperator_comp A u
    weightOperator_unit := Grade.weightOperator_unit A u
    comp_mem := by intros; trivial
    unit_mem := by intros; trivial
    fits := fun a b => (A.filtration a b).grading_fits u (A.fits a b) mask }
  map f := ⟨Grade.map f, fun a b => (f.filteredMap a b).grading u⟩
  map_id _ := hom_ext Grade.map_id
  map_comp _ _ := hom_ext (Grade.map_comp ..)

abbrev firstGr : FilteredCat GradingBounds.filtered ⥤ FilteredCat GradingBounds.graded :=
  grading _ _ (1, 0) (by
    intro w hw n
    change w = 0 at hw
    subst w
    change ((0 : Weight) + n • (1, 0)).2 = 0
    simp)

abbrev secondGr : FilteredCat GradingBounds.gradedFiltered ⥤ FilteredCat GradingBounds.bigraded :=
  grading _ _ (0, 1) (fun _ _ _ => Set.mem_univ _)

abbrev secondGrTrunc :
    FilteredCat GradingBounds.gradedFiltered.truncateFirst ⥤ FilteredCat
      GradingBounds.bigraded.truncateFirst :=
  grading _ _ (0, 1) (by
    intro w hw n
    refine ⟨Set.mem_univ _, ?_⟩
    simpa using hw.2)

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
