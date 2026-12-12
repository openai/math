import Mathlib.Tactic.Abel
import OAI.CategoryTheory.Bigraded.TriangleCategory

/-!
A telescope on countably many copies of an object splits any degree-zero idempotent on that object.
-/

namespace OAI.CategoryTheory.Bigraded.TriangleCategory

open Function
noncomputable section

namespace Telescope
variable (A : TriangleCategory.{0}) (X Y : A.Obj)

structure CountableCopower where
 obj : A.Obj
 incl (i : ℕ) : A.hom X obj
 incl_degree_zero (i : ℕ) : (A.hom X obj).HasDegree 0 (incl i)
 desc {W} (f : ℕ→ A.hom X W) (h : ∀ i, (A.hom X W).HasDegree 0 (f i)) : A.hom obj W
 desc_degree_zero {W} (f : ℕ→ A.hom X W) (h : ∀ i, (A.hom X W).HasDegree 0 (f i)) : (A.hom obj W).HasDegree 0 (desc f h)
 desc_incl {W} (f : ℕ→ A.hom X W) (h : ∀ i, (A.hom X W).HasDegree 0 (f i)) i : A.comp (desc f h) (incl i) = f i
 hom_ext {W} {f g : A.hom obj W} (df : (A.hom obj W).HasDegree 0 f) (dg : (A.hom obj W).HasDegree 0 g) (e : ∀ i, A.comp f (incl i) = A.comp g (incl i)) : f = g

structure IdempotentSplitting (x z : A.Obj) (e : A.hom x x) where
  proj : A.hom x z
  incl : A.hom z x
  proj_degree_zero : (A.hom x z).HasDegree 0 proj
  incl_degree_zero : (A.hom z x).HasDegree 0 incl
  incl_proj : A.comp incl proj = e
  proj_incl : A.comp proj incl = A.ident z

namespace CountableCopower
variable {A X} (S : CountableCopower A X) {e : A.hom X X} (eh : (A.hom X X).HasDegree 0 e)
  (h : A.comp e e = e)

private def shiftMap : A.hom S.obj S.obj :=
 S.desc (fun n => A.comp (S.incl (n+1)) e) fun _n => A.hasDegree_zero_comp (S.incl_degree_zero _) eh

private def difference := A.ident S.obj - S.shiftMap eh

@[simp] lemma shiftMap_incl (n : ℕ) : A.comp (S.shiftMap eh) (S.incl n) = A.comp (S.incl (n+1)) e :=
  S.desc_incl ..

@[simp] lemma difference_incl (n : ℕ) :
    A.comp (S.difference eh) (S.incl n) = S.incl n - A.comp (S.incl (n+1)) e := by
  rw [difference, A.sub_comp, S.shiftMap_incl eh, A.ident_comp]

private def retractionComponent (i : ℕ) : A.hom X S.obj :=
  S.incl i - A.comp (S.incl i) e - ∑ j ∈ Finset.range i, A.comp (S.incl j) e

include h in
private lemma retractionComponent_comp (i : ℕ) :
    A.comp (S.retractionComponent (e := e) i) e = -(∑ j ∈ Finset.range i, A.comp (S.incl j) e) := by
 rw [retractionComponent, A.sub_comp, A.sub_comp, (A.comp_graded X X S.obj).toIsBilinear.sum₁,
     A.comp_assoc, h, sub_self, zero_sub]
 simp [A.comp_assoc, h]

include h in
private lemma retractionComponent_diff (i) :
    S.retractionComponent (e := e) i - A.comp (S.retractionComponent (e := e) (i+1)) e =
      S.incl i := by
 rw [retractionComponent_comp _ h]; simp only [retractionComponent, Finset.sum_range_succ]; abel

include eh in
private lemma retractionComponent_degree_zero (i) :
    (A.hom X S.obj).HasDegree 0 (S.retractionComponent (e := e) i) :=
 let μ j := A.hasDegree_zero_comp (S.incl_degree_zero j) eh
 ((S.incl_degree_zero i).sub (μ i)).sub ((GradedSpace.hasDegree_sum fun j _ => μ j))

private def retraction :=
  S.desc (S.retractionComponent (e := e)) (S.retractionComponent_degree_zero eh)

include h in
private lemma retraction_difference :
    A.comp (S.retraction eh) (S.difference eh) = A.ident S.obj := by
 apply S.hom_ext
 · exact A.hasDegree_zero_comp (S.desc_degree_zero ..) ((A.hasDegree_ident _).sub
       (S.desc_degree_zero ..))
 · exact A.hasDegree_ident ..
 intro i; rw [A.comp_assoc, S.difference_incl, A.comp_sub, ← A.comp_assoc _, retraction, S.desc_incl, S.desc_incl, S.retractionComponent_diff h, A.ident_comp]

private def foldMap : A.hom S.obj X := S.desc (fun _ => e) (fun _ => eh)

include h in
private lemma foldMap_difference : A.comp (S.foldMap eh) (S.difference eh) = 0 := by
 apply S.hom_ext
 · exact A.hasDegree_zero_comp (S.desc_degree_zero ..) ((A.hasDegree_ident _).sub
       (S.desc_degree_zero ..))
 · exact GradedSpace.hasDegree_zero ..
 intro i; rw [A.comp_assoc, S.difference_incl, A.comp_sub, ← A.comp_assoc _, foldMap, S.desc_incl, S.desc_incl, h, sub_self, A.zero_comp]

variable {P : A.Obj} {f : A.hom S.obj P}
-- Compatibility with Δ forces all columns equal and killed complement e.
private lemma comp_incl_succ (v : A.comp f (S.difference eh) = 0) (i : ℕ) :
    A.comp f (S.incl i) = A.comp (A.comp f (S.incl (i+1))) e := by
  have h := congrArg (fun g => A.comp g (S.incl i)) v
  rw [A.comp_assoc, S.difference_incl, A.comp_sub, ← A.comp_assoc f _ _, A.zero_comp] at h
  exact sub_eq_zero.mp h

include h in
private lemma comp_incl_idempotent (v : A.comp f (S.difference eh) = 0) (i : ℕ) :
    A.comp (A.comp f (S.incl i)) e = A.comp f (S.incl i) := by
 rw [S.comp_incl_succ eh v i, A.comp_assoc, h]

include h in
private lemma comp_incl_const (v : A.comp f (S.difference eh) = 0) (i : ℕ) :
    A.comp f (S.incl i) = A.comp f (S.incl 0) := by
 induction i with
 | zero => rfl
 | succ i ih => rw [← ih,S.comp_incl_succ eh v i,S.comp_incl_idempotent eh h v]

include S eh h
theorem exists_idempotentSplitting : ∃ z, Nonempty (IdempotentSplitting A X z e) := by

 have hd : (A.hom S.obj S.obj).HasDegree 0 (S.difference eh) :=
   (A.hasDegree_ident _).sub (S.desc_degree_zero ..)
 obtain ⟨z, g, k, d⟩ :=
   A.exists_triangle (a := 0) (b := 0) (c := cohomologicalShift) (by simp) (S.difference eh) hd
 -- fΔ mono via left inverse, triangle k=0.
 have hf := A.triangle_comp_eq_zero (A.rotate (A.rotate d))
 have knil : k = 0 := by
   calc k = A.comp (A.ident _) k := (A.ident_comp k).symm
        _ = _ := by rw [← S.retraction_difference eh h,A.comp_assoc,hf,A.comp_zero]
  -- Choose right section of g using `factors_through_first`.
 have splitg : ∃ s : A.hom z S.obj, A.comp g s = A.ident z :=
   A.factors_through_first (A.rotate d) (by rw [knil, A.zero_comp])
 obtain ⟨s, hs⟩ := splitg
 obtain ⟨α, iα, eα⟩ : ∃ α, (A.hom z X).HasDegree 0 α ∧ A.comp α g = S.foldMap eh := by
   apply GradedSpace.IsHomogeneous.exists_homogeneous_preimage (T := A.precomp X g)
     (A.isHomogeneous_precomp _ (A.hasDegree_second d)) ?_ (A.factors_through_second d
       (S.foldMap_difference eh h))

   simpa [foldMap] using (S.desc_degree_zero (fun _ => e) (fun _ => eh))
 refine ⟨z, ⟨{ proj := A.comp g (S.incl 0), incl := α, proj_degree_zero := A.hasDegree_zero_comp (A.hasDegree_second d) (S.incl_degree_zero 0),
               incl_degree_zero := iα, incl_proj := ?_, proj_incl := ?_ }⟩⟩
 · rw [← A.comp_assoc, eα]; exact S.desc_incl ..
 suffices v : A.comp (A.comp (A.comp g (S.incl 0)) α) g = g by
   calc _ = A.comp (A.comp (A.comp (A.comp g (S.incl 0)) α) g) s := Eq.symm (by rw [A.comp_assoc,hs,A.comp_ident])
        _ = _ := by rw [v,hs]

 apply S.hom_ext
 · exact A.hasDegree_zero_comp (A.hasDegree_zero_comp (A.hasDegree_zero_comp (A.hasDegree_second d)
         (S.incl_degree_zero 0)) iα) (A.hasDegree_second d)
 · exact A.hasDegree_second d
 intro i
 rw [A.comp_assoc _ α, eα, A.comp_assoc _ (S.foldMap eh), foldMap, S.desc_incl,
     S.comp_incl_idempotent eh h (A.triangle_comp_eq_zero d) 0,
     ← S.comp_incl_const eh h (A.triangle_comp_eq_zero d) i]
end CountableCopower

end Telescope

end

end OAI.CategoryTheory.Bigraded.TriangleCategory
