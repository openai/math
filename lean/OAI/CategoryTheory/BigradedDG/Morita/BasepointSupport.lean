import OAI.CategoryTheory.BigradedDG.Morita.Birepresentability
import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction

/-!
Bounds on the degree support of pointed kernels under adjunction and tensor product.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : PointedCategory} {c : KernelClass X Y} {d : KernelClass Y Z}

namespace KernelClass

def PreservesEvaluation (c : KernelClass X Y) := c ≫ᶜ Y.basepointEvaluation = X.basepointEvaluation

lemma PreservesEvaluation.corep {P : PointedBimodule X.A Y.A X.basepoint Y.basepoint}
    (h : P.kernelClass.PreservesEvaluation) :
    Bimodule.RepresentsColumn P.point := by
  let q : PointedLeftModule X.A X.basepoint :=
    ⟨P.bimodule.resR (Y.A.scalar Y.basepoint), P.point, P.point_degree⟩
  have hp : q.kernelClass = X.basepointEvaluation :=
    (PointedFunctor.rightAdjoint_restrict (Y.A.scalar Y.basepoint) () P).symm.trans h
  exact ⟨P.point_degree, (PointedCategory.corep_of_basepointRow hp).bij⟩

lemma PreservesEvaluation.compose (hc : c.PreservesEvaluation) (hd : d.PreservesEvaluation) :
    (c ≫ᶜ d).PreservesEvaluation :=
  (assoc ..).trans ((congrArg _ hd).trans hc)

lemma PreservesEvaluation.rightAdjoint (v : PointedFunctor X Y) :
    v.rightAdjoint.PreservesEvaluation :=
  v.rightAdjoint_basepointEvaluation

lemma PreservesEvaluation.kernel {v : PointedFunctor X Y} (h : v.FullyFaithful) :
    v.kernel.PreservesEvaluation := by
  rw [PreservesEvaluation, ← v.rightAdjoint_basepointEvaluation, ← assoc, h.kernel_rightAdjoint,
      unit_compose]

def BoundedByBasepoint (c : KernelClass X Y) (y : Y) :=
  ∀ n : KernelClass atObjectUnit X,
    (n ≫ᶜ c).spectrum () y ⊆ n.spectrum () X.basepoint

lemma BoundedByBasepoint.at_grade {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i j}
    {P : PointedBimodule A B i j} {y} (h : P.kernelClass.BoundedByBasepoint y)
    (N : Morita.RightModule A) (g : Degree) (d : ∀ z : N.cohomology () i, Homogeneous g z → z = 0)
    (x : (N ⊚ P.bimodule).cohomology () y) (gx : Homogeneous g x) : x = 0 := by
  let p : PointedBimodule scalarAlgebra A () i := ⟨N, 0, zero_mem _⟩
  specialize h p.kernelClass
  rw [← comp_eq, spectrum_pt, spectrum_pt] at h
  by_contra ne
  obtain ⟨_, gr, n⟩ := h (show g ∈ _ from ⟨x, gx, ne⟩)
  exact n (d _ gr)

lemma BoundedByBasepoint.basepoint (h : c.PreservesEvaluation) :
    c.BoundedByBasepoint Y.basepoint := by
  intro n
  rw [← spectrum_compose_rightAdjoint Y.basepointFunctor.represents_basepoint, assoc,
      ← PointedCategory.basepointEvaluation, h]
  rw [PointedCategory.basepointEvaluation, spectrum_compose_rightAdjoint
      X.basepointFunctor.represents_basepoint]

lemma boundedByBasepoint_rightAdjoint {v : PointedFunctor Z Y} {z y} (h : v.Represents z y) :
    (c ≫ᶜ v.rightAdjoint).BoundedByBasepoint z ↔ c.BoundedByBasepoint y := by
  simp only [BoundedByBasepoint, ← assoc, spectrum_compose_rightAdjoint h]

lemma boundedByBasepoint_kernel {v : PointedFunctor Y Z} {y z} (h : v.FullyFaithful)
    (k : v.Represents y z) :
    (c ≫ᶜ v.kernel).BoundedByBasepoint z ↔ c.BoundedByBasepoint y := by
  rw [← boundedByBasepoint_rightAdjoint k, assoc, h.kernel_rightAdjoint, compose_unit]

lemma BoundedByBasepoint.of_by {y} {p : Y → Degree → Prop} (s : Y.category.RetractOfShifts y p)
    (h : ∀ z d, p z d → c.BoundedByBasepoint z ∧ d = 0)
    : c.BoundedByBasepoint y := by
  rintro n g ⟨x, gx, nx⟩
  change (n ≫ᶜ c).rep.bimodule.cohomology () y at x
  by_contra ne
  apply nx
  rw [← rightAction_one x]
  refine s.test (fun f => x ◁ f = 0) (map_zero _) ?_ ?_
  · intro a b ea eb
    rw [map_add, ea, eb, add_zero]
  · intro z d i j hz _ gj
    obtain ⟨k, rfl⟩ := h z d hz
    have eq : x ◁ j = 0 := by
      by_contra q
      exact ne (k n ⟨_, (add_zero g) ▸ gx.rightAction gj, q⟩)
    rw [← rightAction_assoc, eq]
    simp

private lemma basepointInclusion_spectrum_empty (Y : PointedCategory) {y : Y}
    (q : Subsingleton (Y.A.cohomHom y Y.basepoint))
    (p : KernelClass atObjectUnit (alg Y.basepointEnd)) :
    (p ≫ᶜ Y.basepointInclusion.kernel).spectrum () y = ∅ := by
  induction p using ind with | pt P =>
  let f := Y.A.inclusion (fun _ : Unit => Y.basepoint)
  change (P.kernelClass ≫ᶜ (f.pointedAt ()).kernelClass).spectrum () y = ∅
  rw [← comp_eq, spectrum_pt, Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨x, _, n⟩
  exact n ((Bimodule.comp_zero_col P.bimodule f.bimodule () y (fun _ => q)).allEq x _)

lemma BoundedByBasepoint.of_subsingleton_homToBasepoint (c : KernelClass X (alg Y.basepointEnd)) {y}
    (q : Subsingleton (Y.A.cohomHom y Y.basepoint)) :
    (c ≫ᶜ Y.basepointInclusion.kernel).BoundedByBasepoint y := by
  intro n
  rw [← assoc, basepointInclusion_spectrum_empty Y q]
  exact Set.empty_subset _

end KernelClass

namespace PointedCategory

def GeneratedByBasepointAndOrthogonal (X : PointedCategory) (x : X) :=
  X.category.RetractOfShifts x (fun z d => (z = X.basepoint ∨ Subsingleton
        (X.A.cohomHom z X.basepoint)) ∧ d = 0)

lemma GeneratedByBasepointAndOrthogonal.boundedByBasepoint {y}
    (h : Y.GeneratedByBasepointAndOrthogonal y) {c : KernelClass X (alg Y.basepointEnd)}
    (pure : c.PreservesEvaluation) :
    (c ≫ᶜ Y.basepointInclusion.kernel).BoundedByBasepoint y := by
  apply KernelClass.BoundedByBasepoint.of_by h
  rintro z d ⟨(rfl|q),e⟩
  · exact ⟨.basepoint (pure.compose (.kernel Y.fullyFaithful_basepointInclusion)), e⟩
  · exact ⟨.of_subsingleton_homToBasepoint c q, e⟩

private theorem tensor_acyclic {X Y : Cochain}
    (h : Subsingleton (Cohomology X) ∨ Subsingleton (Cohomology Y)) :
    Subsingleton (Cohomology (BigradedDG.tensor X Y)) := by

  suffices e :
      ∀ z : Cohomology (BigradedDG.tensor X Y), z = 0 from ⟨fun a b => (e a).trans (e b).symm⟩
  intro z
  induction z using Kunneth.induction with
  | zero => rfl
  | add _ _ ex ey => rw [ex,ey,zero_add]
  | outer x y =>
    rcases h with h|h
    · rw [h.allEq x 0, map_zero, LinearMap.zero_apply]
    · rw [h.allEq y 0, map_zero]

lemma GeneratedByBasepointAndOrthogonal.tensor {x y} (hx : X.GeneratedByBasepointAndOrthogonal x)
    (hy : Y.GeneratedByBasepointAndOrthogonal y) :
    (X.tensor Y).GeneratedByBasepointAndOrthogonal (x, y) := by
  let f : X.category ⥤ₕ (X.tensor Y).category := ⟨_, toQuasiFunctor (X.A.leftFactor Y.A y)⟩
  refine (BundledCategory.RetractOfShifts.map hx f).trans ?_
  rintro _ _ ⟨a, ⟨ha, rfl⟩, rfl⟩
  let g : Y.category ⥤ₕ (X.tensor Y).category := ⟨_, toQuasiFunctor (X.A.rightFactor Y.A a)⟩
  refine BundledCategory.RetractOfShifts.map_to hy g ?_
  rintro b _ ⟨hb, rfl⟩
  refine ⟨?_, add_zero _⟩
  rcases ha with rfl|h
  · rcases hb with rfl|h
    · exact .inl rfl
    · exact .inr (tensor_acyclic (.inr h))
  · exact .inr (tensor_acyclic (.inl h))

end PointedCategory

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
