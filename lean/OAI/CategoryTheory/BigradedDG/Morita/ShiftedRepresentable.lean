import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.DerivedEvaluation
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.CategoryTheory.BigradedDG.Morita.GradedLines

/-!
A homogeneous class defines a map out of the shifted representable taking the generator to that
class. Positive generators give a lower bound for the normalized bar product.
-/

/-! A single shifted representable cell. Covers any one homogeneous class of the corresponding
degree. Paired with a kernel it computes the corresponding column shifted. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

lemma LeftModule.rscalar {I : Type} {A : IndexedCategory I} {i : I}
    (P : Morita.LeftModule A) (x : P.c i ()) (a : scalarAlgebra.homComplex () ()) :
    (P.pairRight ..).e x a = toScalar a • x := by
  have e : toScalar a • scalarAlgebra.id () = a := mul_one (toScalar a)
  exact (congrArg ((P.pairRight ..).e x) e.symm).trans (by
    rw [map_smul]
    exact congrArg ((toScalar a) • ·) (P.unital.a ..))

def BimoduleMap.ofScalarMap {P Q : Morita.LeftModule scalarAlgebra}
    (f : Hom (P.c () ()) (Q.c () ())) :
    BimoduleMap P Q :=
  .ofRight {
    hom _ := f
    naturality _ _ x b := by
      change f ((P.pairRight ..).e x b) = (Q.pairRight ..).e (f x) b
      erw [P.rscalar, Q.rscalar]
      exact f.map_smul _ _
  }

namespace ShiftedRepresentable

def ofClass {P : Morita.LeftModule scalarAlgebra} {d x} (hx : Homogeneous d (X := P.c () ()) x) :
    BimoduleMap (line d) P :=
  .ofScalarMap {
    map := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight hx.representative.val
    preservesDegree := by
      intro i a ha
      by_cases h : i = d
      · subst i
        change ℂ at a
        exact Submodule.smul_mem _ a hx.representative.degree
      · have : a = 0 := eq_zero_of_ne (d := d-0) (by simpa only [sub_zero] using h) ha
        erw [this, map_zero]
        exact Submodule.zero_mem _
    comm := by
      intro a
      change ℂ at a
      change (0 : ℂ) • hx.representative.val = (P.c ..).d ((a : ℂ) • hx.representative.val)
      rw [map_smul, hx.representative.closed, smul_zero, zero_smul]
  }

lemma ofClass_generator {P : Morita.LeftModule scalarAlgebra} {d x}
    (hx : Homogeneous d (X := P.c () ()) x) :
    (ofClass hx).mapCohomology (lineGenerator d) = x :=
  ((P.c ..).cl_congr (one_smul ℂ hx.representative.val)).trans hx.representative.class_eq

open Function
variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

abbrev representable (A : IndexedCategory I) (i : I) (d : Degree) := line d ⊚ (A.unit i).bimodule

def generator (A : IndexedCategory I) (i : I) (d : Degree) :
    (representable A i d).cohomology () i :=
  lineGenerator d ⋈ (A.unit i).mark ()

lemma homogeneous_generator (A : IndexedCategory I) (i : I) (d : Degree) :
    Homogeneous d (generator A i d) :=
  by simpa only [add_zero, generator] using (homogeneous_lineGenerator d).barPairing ((A.unit i).degree_mark ())

variable {i : I} {M : Morita.RightModule A} {d : Degree}

lemma exists_map_generator {x : M.cohomology () i} (hx : Homogeneous d x) :
    ∃ f : BimoduleMap (representable A i d) M, f.mapCohomology (generator A i d) = x := by
  let u := ofClass (P := M.resR (A.scalar i)) hx
  refine ⟨(M.returnMap (A.scalar i)).comp (u.barMap (.id _)), ?_⟩
  have a :=
    u.barMap_barPairing (BimoduleMap.id (A.unit i).bimodule) (lineGenerator d) ((A.unit i).mark ())
  rw [BimoduleMap.id_h] at a
  have b := congrArg ((M.returnMap (A.scalar i)).mapCohomology (i := ()) (j := i)) a
  refine (BimoduleMap.comp_h (M.returnMap (A.scalar i)) (u.barMap (.id (A.unit i).bimodule))
      _).trans (b.trans ?_)
  exact (M.returnMap_barPairing (A.scalar i) _).trans (ofClass_generator
      (P := M.resR (A.scalar i)) hx)

lemma bijective_insert_generator (M : Morita.Bimodule A B) (i : I) (d : Degree) (j) :
    Bijective (fun y : M.cohomology i j => generator A i d ⋈ y) := by
  simp only [generator, ← barAssociator_pair]
  exact ((barAssociator ..).bijective () j).comp ((bijective_insert_lineGenerator d _ _).comp
      ((A.unit i).barPairing_bij ..))

lemma shift_lower {n m : ℤ} (h : M.VanishesBelow n) (b : m ≤ totalDegree d + n) :
    (line d ⊚ M).VanishesBelow m := by
  rintro ⟨⟩ j g l y hy
  obtain ⟨x, hx, rfl⟩ := exists_homogeneous_preimage d hy
  have : totalDegree (g-d) < n := by
    change g.1 - d.1 + (g.2 - d.2) < n
    unfold totalDegree at l b
    omega
  rw [h () j this hx, map_zero]

lemma representable_lower {n m : ℤ} {P : Morita.Bimodule A B} (h : P.VanishesBelow n)
    (b : m ≤ totalDegree d + n) :
    (representable A i d ⊚ P).VanishesBelow m := by
  refine Bimodule.VanishesBelow.equiv ?_ (barAssociator (line d) (A.unit i).bimodule P)
  refine shift_lower ?_ b
  rintro ⟨⟩ j
  exact (ConeBound.of_bij ((A.unit i).pull_bij P () j)).vanishesBelow (h i j)

end ShiftedRepresentable

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Normalized bar estimate. -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace Morita.BundledCategory.PositiveGenerators

open ShiftedRepresentable
variable {I J : Type} {S : BundledCategory} {s : I → S} (h : S.PositiveGenerators s)
  {B : IndexedCategory J}
local notation "A" => S.underlying.restrict s
variable {i : I} {d : Degree} {n : ℤ} {M : Morita.RightModule (S.underlying.restrict s)}
include h

theorem residual (m : M.VanishesBelow n) (f : BimoduleMap (representable A i d) M)
    (p : f.mapCohomology (ShiftedRepresentable.generator A i d) ≠ 0) : f.cone.VanishesBelow n := by
  have bound : n ≤ totalDegree d :=
    le_of_not_gt fun l => p (m () i l (f.mapCohomology.map_degree (homogeneous_generator ..)))
  refine f.depth_cone ?_
  rintro ⟨⟩ j
  constructor
  · intro g l x hx z
    obtain ⟨u, gu, rfl⟩ := ShiftedRepresentable.exists_homogeneous_preimage d hx
    by_cases hu : u = 0
    · rw [hu, map_zero]
    rcases (h.diagonal j i (g-d) u gu hu).2 with hd | ⟨e,eq⟩
    · rw [delta_sub] at hd; omega
    subst i
    rw [e] at gu
    obtain ⟨a, ea⟩ := h.scalar j u gu
    change u = a • ((S.underlying.restrict s).unit j).mark () at ea
    rw [ea, map_smul] at z ⊢
    rw [map_smul] at z
    have : a = 0 := (smul_eq_zero.mp z).resolve_right p
    rw [this, zero_smul]
  · intro g l y hy
    rw [m () j l hy]
    exact ⟨0, Homogeneous.zero, map_zero _⟩

theorem rel {P : Morita.Bimodule A B} (p : P.VanishesBelow 0) : P.ShiftsBound 0 := by
  rintro T r t ⟨⟩ j g l x gx
  by_contra hx
  rw [add_zero] at l
  refine bar_vanishes_of_finite_annihilation (fun Q y => Q.VanishesBelow r ∧ Homogeneous g y ∧ y ≠
      0) (by simp) ?_ x ⟨t, gx, hx⟩
  rintro Q y ⟨q, gy, hy⟩ a ha
  have bound : r ≤ totalDegree a.degree := le_of_not_gt fun l => ha (q () a.column l a.homogeneous)
  obtain ⟨f, ef⟩ := exists_map_generator a.homogeneous
  refine ⟨f.cone, f.coneInclusion, ?_, h.residual q f (by rwa [ef]),
      (f.coneInclusion.append P).mapCohomology.map_degree gy, ?_⟩
  · rw [← ef, BimoduleMap.coneInclusion_zero]
  · intro z
    exact hy (f.append_inj P (representable_lower p (by simpa only [add_zero] using bound)) l gy z)

theorem par {j : J} {P : PointedBimodule A B i j} (p : P.bimodule.VanishesBelow 0)
    (t : P.point ≠ 0) :
    NonnegativeBounds P := by
  refine ⟨h.rel p, ?_⟩
  intro T r b
  rw [add_zero]
  constructor
  · intro g l x gx z
    by_contra hx
    obtain ⟨f, ef⟩ := exists_map_generator gx
    have low := (h.rel p).apply_zero (h.residual b f (by rwa [ef]))
    apply t
    apply (bijective_insert_generator P.bimodule i g j).injective
    dsimp only
    rw [map_zero]
    apply (f.append_gap P.bimodule low () j).inj l
    · simpa only [add_zero] using (homogeneous_generator (S.underlying.restrict s) i g).barPairing
        P.point_degree
    · rw [BimoduleMap.append_barPairing, ef]
      exact z
  · intro g l y gy
    rw [(h.rel p).apply_zero b () j l gy]
    exact ⟨0, Homogeneous.zero, map_zero _⟩

end Morita.BundledCategory.PositiveGenerators

theorem normalized_bar_bound : Morita.BarBoundOverLines :=
  fun _ h => h.par

end

end OAI.CategoryTheory.BigradedDG
