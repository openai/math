import OAI.Algebra.ArcAlgebra.MatchingBasis
import OAI.Algebra.Graded.KoszulDuality.HochschildComparison
import OAI.Geometry.ExoticSphere.Annulus.CoreHomSupport

/-!
A nonzero endomorphism of a single annular core in bidegree $(h,q)$ satisfies $q \ge -2h$.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Annulus.ParallelCores
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds AnnularWords
  Skein.EnhancedSewing OAI.Algebra.Graded.KoszulDuality OAI.Algebra.ArcAlgebra
open scoped OAI.Algebra.Graded.KoszulDuality.Path

private lemma single_core_bound {I : Type} [Subsingleton I] (C : PositiveCategory I)
    (k : ∀ i (a : C.A i i), 0 < C.q a → 2 ≤ C.q a)
    {d} {u : C.hochschildComplex.H} (hu : Morita.Homogeneous d u) (ne : u ≠ 0) :
    -(2*d.1) ≤ d.2 := by
  have slope {i j} (p : Path C i j) (h : p.Positive) : 2*(p.len : ℤ) ≤ p.intDegree := by
    induction p with
    | nil => simp
    | @cons i j _ a p ih =>
      obtain rfl : j = i := Subsingleton.elim ..
      rw [Path.intDegree, Path.len]
      have := ih h.2
      have := k _ a h.1
      omega
  obtain ⟨z, _, hz, p, rfl⟩ := Hochschild.positive_rep hu
  obtain ⟨w, hw⟩ : ∃ w, z w ≠ 0 := by
    by_contra! h
    obtain rfl : z = 0 := Finsupp.ext h
    exact ne BasedComplex.cls_zero'
  rw [← show Hochschild.degree w = d from hz w hw]
  cases w with
  | w a f =>
    have := slope f (p _ hw)
    have := C.nonneg a
    simp [Hochschild.degree, Path.degree]
    omega

lemma CoreHomSupport.singleStrandBound {R : PhasedCategories} {b : CylinderOps}
    {D : AnnularModel R b}
    {S : Skein.SignedDisk.Sectors} (w : CoreHomSupport S D) (x : AnnularWords.Word .bare)
      (l : x.n = 1)
    (d) (u : (SurfaceCategory R .bare D.models.annulus).cohomology ((D.model .bare).words.obj x)
        ((D.model .bare).words.obj x))
    (hu : Morita.Homogeneous d u) (nu : u ≠ 0) : -(2*d.1) ≤ d.2 := by
  let := hasMultiplicativeFiltration S.formal
  let r := (w.hasHomSupport .bare x x).read 1 rfl (show x.n + x.n = _ by omega)
  let f := MatchingBoundary.strip 1
  obtain ⟨v, hv, nv⟩ :=
    (HomologyIso.trans ⟨r.cohomologyMap, r.bij⟩ ((f.onMatches S).hochschild_homologyIso
          r.model)).pull hu nu
  let := uniqueOne
  let := f.equiv.symm.injective.subsingleton
  refine single_core_bound f.matchingCategory ?_ hv nv
  intro i a h
  obtain ⟨y, cost, sp⟩ := exists_degree_two_end (f.equiv.symm i)
  rcases sp a with e|e
  · exact ((not_lt_of_ge (show f.matchingCategory.q a = 0 by rw [e]; exact f.matchingCategory.qone i).le) h).elim
  · rw [e]
    exact cost.ge

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
