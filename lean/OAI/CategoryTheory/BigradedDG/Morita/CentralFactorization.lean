import OAI.CategoryTheory.BigradedDG.Morita.EndomorphismClasses
import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction

/-!
Degree-zero maps factoring through a fixed object span an ideal. A biproduct
criterion detects endomorphisms that are scalar modulo this ideal.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CategoryTheory.BigradedDG.Morita
open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor
  Bimodule.comp

namespace BundledCategory

inductive FactorsInSpan (S : BundledCategory) (e : S) {x y : S} : S.cohomology x y → Prop
| zero : S.FactorsInSpan e 0
| add {a b} : S.FactorsInSpan e a → S.FactorsInSpan e b → S.FactorsInSpan e (a+b)
| fact {i : S.cohomology x e} {p : S.cohomology e y} : Homogeneous 0 i → Homogeneous 0 p → S.FactorsInSpan e (p ⋄ i)

variable {S T : BundledCategory} {e e' x y z : S} {a : S.cohomology x y}

lemma FactorsInSpan.pre (h : S.FactorsInSpan e a) {v : S.cohomology z x} (g : Homogeneous 0 v) :
    S.FactorsInSpan e (a ⋄ v) := by
  induction h with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact .zero
  | add _ _ u w => rw [map_add,LinearMap.add_apply]; exact .add u w
  | fact gi gp =>
    rw [cohomComp_assoc]
    exact .fact (by simpa using gi.mul g) gp

lemma FactorsInSpan.post (h : S.FactorsInSpan e a) {v : S.cohomology y z} (g : Homogeneous 0 v) :
    S.FactorsInSpan e (v ⋄ a) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ u w => rw [map_add]; exact .add u w
  | fact gi gp =>
    rw [← cohomComp_assoc]
    exact .fact gi (by simpa using g.mul gp)

lemma FactorsInSpan.map (h : S.FactorsInSpan e a) (F : S ⥤ₕ T) :
    T.FactorsInSpan (F.obj e) (F.mapCohomology a) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ u w => rw [map_add]; exact .add u w
  | fact gi gp =>
    rw [F.underlying.mapCohomology_mul]
    exact .fact (F.mapCohomology.map_degree gi) (F.mapCohomology.map_degree gp)

lemma FactorsInSpan.neg (h : S.FactorsInSpan e a) : S.FactorsInSpan e (-a) := by
  simpa using h.pre ((S.underlying.one_degree x).smul (-1 : ℂ))

lemma factorsInSpan_iff : S.FactorsInSpan e (S.one x) ↔ S.RetractOfCopies x e 0 := by
  constructor
  · intro h
    change S.gradedHomCategory.GeneratedBy x (fun z d => z = e ∧ d = 0)
    apply Graded.ScalarExtension.GradedCategory.GeneratedByList.map_generation
      (S := S.gradedHomCategory)
    change S.gradedHomCategory.GeneratedByList (fun z d => z = e ∧ d = 0) (S.one x)
    generalize S.one x = c at *
    induction h with
    | zero => exact .zero
    | add _ _ u v => exact .add u v
    | fact gi gp => exact .factor ⟨rfl,rfl⟩ (by rwa [neg_zero]) gp
  intro h
  refine h.retractOfShifts.test (S.FactorsInSpan e) .zero (fun _ _ => FactorsInSpan.add) ?_
  rintro _ _ i p ⟨rfl, rfl⟩ gi gp
  exact .fact (by simpa using gi) gp

lemma FactorsInSpan.trans (h : S.FactorsInSpan e a) (k : S.RetractOfCopies e e' 0) :
    S.FactorsInSpan e' a := by
  induction h with
  | zero => exact .zero
  | add _ _ u v => exact .add u v
  | fact gi gp =>
    have h := ((factorsInSpan_iff.mpr k).pre gi).post gp
    rwa [id_cohomComp] at h

def InFactorIdeal (S : BundledCategory) (e : S) {x : S} (u : DegreeZeroEnd S.underlying x) : Prop :=
  S.FactorsInSpan e u.cls

def ScalarModuloIdeal (S : BundledCategory) (e : S) {x : S} (u : DegreeZeroEnd S.underlying x) :
    Prop :=
  ∃ c : ℂ, S.InFactorIdeal e (u - c • 1)

variable {u v : DegreeZeroEnd S.underlying x} {w : DegreeZeroEnd S.underlying y}

lemma InFactorIdeal.left (h : S.InFactorIdeal e v) (u : DegreeZeroEnd S.underlying x) :
    S.InFactorIdeal e (u*v) :=
  FactorsInSpan.post h u.gr

lemma InFactorIdeal.right (h : S.InFactorIdeal e u) (v : DegreeZeroEnd S.underlying x) :
    S.InFactorIdeal e (u*v) :=
  FactorsInSpan.pre h v.gr

lemma InFactorIdeal.map (h : S.InFactorIdeal e u) (F : S ⥤ₕ T) :
    T.InFactorIdeal (F.obj e) (F.mapEnd x u) :=
  FactorsInSpan.map h F

lemma InFactorIdeal.trans (h : S.InFactorIdeal e u) (k : S.RetractOfCopies e e' 0) :
    S.InFactorIdeal e' u :=
  FactorsInSpan.trans h k

lemma InFactorIdeal.classOf (h : S.InFactorIdeal e u) (n : S.classOf u = S.classOf w) :
    S.InFactorIdeal e w := by
  obtain ⟨i, hi⟩ := classOf_eq_iff.mp n
  have p := (FactorsInSpan.post h i.degree).pre i.inv_degree
  rwa [hi, cohomComp_assoc, i.inverse_laws.1, cohomComp_id] at p

lemma InFactorIdeal.retractOfCopies (h : S.InFactorIdeal e u) (b : IsUnit u) :
    S.RetractOfCopies x e 0 := by
  obtain ⟨v, k, -⟩ := isUnit_iff_exists.mp b
  exact factorsInSpan_iff.mp (show S.InFactorIdeal e (1 : DegreeZeroEnd S.underlying x) from k ▸
      h.right v)

lemma InFactorIdeal.sub (h : S.InFactorIdeal e u) (g : S.InFactorIdeal e v) :
    S.InFactorIdeal e (u-v) := by
  rw [sub_eq_add_neg]
  exact FactorsInSpan.add h (FactorsInSpan.neg g)

lemma ScalarModuloIdeal.comm (h : S.ScalarModuloIdeal e v) (u : DegreeZeroEnd S.underlying x) :
    S.InFactorIdeal e (u*v-v*u) := by
  obtain ⟨c, h⟩ := h
  rw [show u*v-v*u = u*(v-c • 1)-(v-c • 1)*u by
    rw [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel]
  exact (h.left u).sub (h.right u)

lemma ScalarModuloIdeal.trans (h : S.ScalarModuloIdeal e u) (k : S.RetractOfCopies e e' 0) :
    S.ScalarModuloIdeal e' u :=
  h.imp fun _ d => d.trans k

lemma ScalarModuloIdeal.map (h : S.ScalarModuloIdeal e u) (F : S ⥤ₕ T) :
    T.ScalarModuloIdeal (F.obj e) (F.mapEnd x u) :=
  h.imp fun _ d => by simpa only [map_sub,map_smul,map_one] using d.map F

lemma ScalarModuloIdeal.classOf (h : S.ScalarModuloIdeal e u) (n : S.classOf u = S.classOf w) :
    S.ScalarModuloIdeal e w := by
  obtain ⟨i, hi⟩ := classOf_eq_iff.mp n
  have k : i.conjugateEnd u = w :=
    DegreeZeroEnd.unique ((i.conjugateEnd_square u).unique hi)
  refine h.imp fun c d => d.classOf ?_
  simpa only [map_sub, map_smul, map_one, k] using classOf_circuit i (u - c • 1)

end BundledCategory
end CategoryTheory.BigradedDG.Morita

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace CategoryTheory.BigradedDG.Morita.BundledCategory

variable {S : BundledCategory} {x y z e : S}

def ScalarEnd (S : BundledCategory) (x : S) : Prop :=
  ∀ a : S.cohomology x x, Homogeneous 0 a → ∃ c : ℂ, a = c • S.one _

lemma ScalarEnd.scalar (w : S.ScalarEnd x) (u : DegreeZeroEnd S.underlying x) :
    ∃ c : ℂ, u = algebraMap ℂ _ c := by
  obtain ⟨c, h⟩ := w u.cls u.gr
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact DegreeZeroEnd.unique h

lemma ScalarEnd.of_isomorphic (w : S.ScalarEnd x) {d} (v : S.ShiftedIso x y d) : S.ScalarEnd y := by
  intro a g
  obtain ⟨c, h⟩ := w (v.inv ⋄ a ⋄ v.val) (by simpa using v.grInv.mul (g.mul v.gr))
  have s := congrArg (fun t => v.val ⋄ t ⋄ v.inv) h
  refine ⟨c, ?_⟩
  rwa [cohomComp_assoc, cohomComp_assoc, v.cancel.1, cohomComp_id, ← cohomComp_assoc, v.cancel.1,
      id_cohomComp,
    map_smul, LinearMap.smul_apply, map_smul, id_cohomComp, v.cancel.1] at s

lemma ScalarEnd.isomorphic (w : S.ScalarEnd x) (v : S.Isomorphic x y) : S.ScalarEnd y :=
  w.of_isomorphic v.some.change

variable {ι : Type} [Fintype ι] {w : ι → S}

lemma FactorsInSpan.sum {κ : Type*} (s : Finset κ) {a : κ → S.cohomology x y}
    (h : ∀ i ∈ s, S.FactorsInSpan e (a i)) : S.FactorsInSpan e (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert _ _ n ih =>
    rw [Finset.sum_insert n]
    exact .add (h _ (by simp)) (ih fun i m => h i (by simp [m]))

lemma FactorsInSpan.of_domain {a : S.cohomology x y} (g : Homogeneous 0 a)
    (p : S.RetractOfCopies x e 0) :
    S.FactorsInSpan e a := by
  rw [← cohomComp_id a]
  exact (factorsInSpan_iff.mpr p).post g

lemma FactorsInSpan.of_range {a : S.cohomology x y} (g : Homogeneous 0 a)
    (p : S.RetractOfCopies y e 0) :
    S.FactorsInSpan e a := by
  rw [← id_cohomComp a]
  exact (factorsInSpan_iff.mpr p).pre g

lemma FactorsInSpan.biproduct (b : S.Biproduct w x) {a : S.cohomology x x}
    (h : ∀ i j, S.FactorsInSpan e ((b.pieces i).out ⋄ a ⋄ (b.pieces j).inl)) :
    S.FactorsInSpan e a := by
  suffices S.FactorsInSpan e (S.one x ⋄ a ⋄ S.one x) by
    rwa [cohomComp_id, id_cohomComp] at this
  rw [← b.total, map_sum S.underlying.mul, LinearMap.sum_apply]
  refine FactorsInSpan.sum _ (fun i _ => ?_)
  rw [show a ⋄ (∑ j, (b.pieces j).inl ⋄ (b.pieces j).out) =
    ∑ j, a ⋄ (b.pieces j).inl ⋄ (b.pieces j).out from map_sum _ _ _, map_sum]
  refine FactorsInSpan.sum _ (fun j _ => ?_)
  simpa only [cohomComp_assoc] using
    ((h i j).post (b.pieces i).deg_inl).pre (b.pieces j).deg_out

lemma ScalarModuloIdeal.biproduct (b : S.Biproduct w x) {t} (p : S.ScalarEnd (w t))
    (h : ∀ i, i ≠ t → S.RetractOfCopies (w i) e 0)
    (u : DegreeZeroEnd S.underlying x) : S.ScalarModuloIdeal e u := by
  have g (v : DegreeZeroEnd S.underlying x) (i j) :
      Homogeneous 0 ((b.pieces i).out ⋄ v.cls ⋄ (b.pieces j).inl) := by
    simpa using (b.pieces i).deg_out.mul (v.gr.mul (b.pieces j).deg_inl)
  obtain ⟨c, k⟩ := p _ (g u t t)
  refine ⟨c, FactorsInSpan.biproduct b (fun i j => ?_)⟩
  by_cases hi : i ≠ t
  · exact .of_range (g _ i j) (h _ hi)
  by_cases hj : j ≠ t
  · exact .of_domain (g _ i j) (h _ hj)
  rw [not_not.mp hi, not_not.mp hj]
  change S.FactorsInSpan e ((b.pieces t).out ⋄ (u.cls - c • S.one x) ⋄ (b.pieces t).inl)
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sub, k, map_smul,
    id_cohomComp, (b.pieces t).id, sub_self]
  exact .zero

end CategoryTheory.BigradedDG.Morita.BundledCategory

end

end OAI
