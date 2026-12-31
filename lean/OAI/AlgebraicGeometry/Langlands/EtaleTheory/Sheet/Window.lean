module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Localized sheets and overlaps -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

open CategoryTheory NumberTheory.Langlands.AG Space

variable {U : Spc}

def Window {s t : Sheet U} (l : Link s t) (x : s.A) : Prop :=
  letI := l.hom.toAlgebra
  IsLocalization.Away x t.A

lemma exists_window (s : Sheet U) (x : s.A) :
    ∃ t, ∃ l : Link s t, Window l x := by
  obtain ⟨A,a,o,h⟩ :
      ∃ (A : CommAlgCat ℤ) (a : aff s.A ⟶ A),
        OpenImm (Spec.map a) ∧
          (letI := a.hom.toRingHom.toAlgebra; IsLocalization.Away x A) := by
    refine ⟨_, toAway x, openImm_toAway _, ?_⟩
    have e : (toAway (A := aff s.A) x).hom.toRingHom.toAlgebra =
        (inferInstance : Algebra (aff s.A) (AwayAlg (A := aff s.A) x)) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [e]
    infer_instance
  cases A using affCases with
  | ofAff A =>
    let t : Sheet U := { A := A, u := Spec.map a ≫ s.u, op := o.comp s.op }
    exact ⟨t,⟨_,rfl⟩,h⟩

variable {s t w : Sheet U} {l : Link s t} {x : s.A}

lemma Window.unit (h : Window l x) : IsUnit (l.hom x) := by
  let := l.hom.toAlgebra
  have : IsLocalization.Away x t.A := h
  exact IsLocalization.Away.algebraMap_isUnit (S := t.A) x

lemma Window.basic (h : Window l x) : Basic s t x := by
  intro K _ a
  constructor
  · rintro ⟨b,e⟩
    rw [← unique ((l.field b).trans e)]
    exact (h.unit.map b).ne_zero
  · intro m
    let := l.hom.toAlgebra
    have : IsLocalization.Away x t.A := h
    let b : t.A →+* K := IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr m)
    have : b.comp l.hom = a :=
      RingHom.ext (IsLocalization.Away.lift_eq (S := t.A) x (isUnit_iff_ne_zero.mpr m))
    exact ⟨b,by rw [← l.field b,this]⟩

lemma Basic.denom (h : Basic s t x) (l : Link s t) (z : t.A) :
    ∃ (n : ℕ) (a : s.A), z * l.hom x ^ n = l.hom a := by
  obtain ⟨w,r,g⟩ := exists_window s x
  obtain ⟨i⟩ := h.link g.basic r
  obtain ⟨j⟩ := Basic.link g.basic h l
  let := r.hom.toAlgebra
  have : IsLocalization.Away x w.A := g
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj x (i.hom z)
  refine ⟨n,a,?_⟩
  have : Function.LeftInverse j.hom i.hom := i.inv j
  apply this.injective
  rw [map_mul,map_pow,← RingHom.comp_apply,← RingHom.comp_apply,l.comp i r]
  exact e

structure Overlap (i : Link s w) (j : Link t w) : Prop where
  both {K : Type} [Field K] {p : spec K ⟶ U} :
    s.Through p → t.Through p → w.Through p

lemma Basic.overlap (h : Basic s t x) :
    ∃ w, ∃ i : Link s w, ∃ j : Link t w, Overlap i j := by
  obtain ⟨w,i,g⟩ := exists_window s x
  obtain ⟨j⟩ := h.link g.basic i
  exact ⟨w,i,j,⟨fun a => (h.through_iff g.basic a).mp⟩⟩

namespace Overlap

variable {i : Link s w} {j : Link t w} (h : Overlap i j)
include h

lemma swap : Overlap j i := ⟨fun a b => h.both b a⟩

lemma basic (g : Basic s t x) : Basic s w x := by
  intro _ _ a
  rw [← g a]
  exact ⟨j.through, h.both ⟨_,rfl⟩⟩

lemma points {z : U.Pt} (a : z ∈ Set.range (ptMap s.u)) (b : z ∈ Set.range (ptMap t.u)) :
    z ∈ Set.range (ptMap w.u) := by
  obtain ⟨_,_,p,y,rfl⟩ := Sheet.repr z
  rw [← through_iff] at *
  exact h.both a b

lemma square : IsPullback (sp i.hom) (sp j.hom) s.u t.u := by
  have := i.openImm.mono
  refine .mk' (i.eqn.trans j.eqn.symm) (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
  intro V a b e
  obtain ⟨l,hl⟩ := w.op.exists_lift (a ≫ s.u) (by
    rintro _ ⟨z,rfl⟩
    apply h.points
    · rw [ptMap_comp];exact ⟨_,rfl⟩
    · rw [e,ptMap_comp];exact ⟨_,rfl⟩)
  refine ⟨l,(cancel_mono s.u).mp ?_, (cancel_mono t.u).mp ?_⟩
  · rw [Category.assoc,i.eqn,hl]
  · rw [Category.assoc,j.eqn,hl,e]

end Overlap

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
