import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.CategoryTheory.BigradedDG.Morita.GradedLines
import OAI.CategoryTheory.DG.Height

/-!
Products of shifts test uniform upper bounds on kernel degrees, and the bar filtration propagates
local nilpotence.
-/

namespace OAI.CategoryTheory.BigradedDG.UpperBounds

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! Take one homogeneous kernel vector in arbitrarily high degree. -/
open Morita.ShiftedRepresentable Filter

variable {I : Type} {A : Morita.IndexedCategory I} {i : I}

lemma high_kernel (M : Morita.RightModule A) {v : A.cohomHom i i} {d} (g : Morita.Homogeneous d v)
    (pos : 0 ≤ d.1)
    (nil : Morita.LocallyNilpotent (M.rightEndAction () v)) (bad : ¬ Morita.BoundedAbove
        (Morita.cohomSupport (M.c () i))) (k : ℤ) :
    ∃ e : Degree, ∃ x : M.cohomology () i, k < e.1 ∧ Morita.Homogeneous e x ∧ x ≠ 0 ∧ x ◁ v =
      0 := by
  have h : ¬ Morita.HasUpperBound (Morita.cohomSupport (M.c () i)) k := fun h => bad ⟨k, h⟩
  unfold Morita.HasUpperBound at h
  push Not at h
  obtain ⟨e, ⟨x, gx, nx⟩, l⟩ := h
  obtain ⟨n, h⟩ := nil x
  induction n generalizing x e with
  | zero => exact absurd h nx
  | succ n ih =>
      by_cases z : x ◁ v = 0
      · exact ⟨e, x, l, gx, nx, z⟩
      · have lk : k < (e+d).1 := l.trans_le (le_add_of_nonneg_right pos)
        exact ih _ lk _ (gx.rightAction g) z h

lemma bounded_above_of_nilpotent (S : Set I) (i : I) (v : A.cohomHom i i) (d)
    (g : Morita.Homogeneous d v) (pos : 0 ≤ d.1)
    (forallM : ∀ Q : Morita.RightModule A, (∀ j ∈ S, Subsingleton (Q.cohomology () j)) →
      Function.Injective (Q.rightEndAction () v))
    (M : Morita.RightModule A) (tops : ∀ j ∈ S, Morita.BoundedAbove
        (Morita.cohomSupport (M.c () j)))
    (nil : Morita.LocallyNilpotent (M.rightEndAction () v)) :
    Morita.BoundedAbove (Morita.cohomSupport (M.c () i)) := by
  by_contra bad
  choose e x l gx nx ker using high_kernel M g pos nil bad
  let N := fun k => line (-e k) ⊚ M
  have van (j) (hj : j ∈ S) : Subsingleton ((Morita.Bimodule.germ N atTop).cohomology () j) := by
    obtain ⟨b, hb⟩ := tops j hj
    apply Morita.Bimodule.germ_vanish
    intro u
    refine (eventually_ge_atTop (b-u.1)).mono ?_
    intro k hk y gy
    obtain ⟨a, ga, rfl⟩ := exists_homogeneous_preimage (-e k) gy
    have : a = 0 := by
      by_contra ne
      rw [sub_neg_eq_add] at ga
      have t : u.1 + (e k).1 ≤ b := hb (u+e k) ⟨a, ga, ne⟩
      have := l k
      omega
    rw [this, map_zero]
  have gx' k : Morita.Homogeneous 0 (lineGenerator (-e k) ⋈ x k) := by
    have := (homogeneous_lineGenerator (-e k)).barPairing (gx k)
    rwa [neg_add_cancel] at this
  obtain ⟨y, gy, hy⟩ := Morita.Bimodule.pi_exists N _ gx'
  have zero : (Morita.Bimodule.toGerm N atTop).mapCohomology y = 0 := by
    apply forallM _ van
    rw [Morita.Bimodule.rightEndAction_zero]
    change (Morita.Bimodule.toGerm N atTop).mapCohomology y ◁ v = 0
    rw [← Morita.BimoduleMap.rightAction]
    apply (Morita.Bimodule.toGerm_zero N atTop (gy.rightAction g)).mpr
    exact Eventually.of_forall fun k => by
      rw [Morita.BimoduleMap.rightAction, hy, Morita.barPairing_rightAction, ker, map_zero]
  obtain ⟨k, hk⟩ := ((Morita.Bimodule.toGerm_zero N atTop gy).mp zero).exists
  rw [hy] at hk
  exact nx k ((bijective_insert_lineGenerator (-e k) M i).injective (hk.trans (map_zero _).symm))

end

end OAI.CategoryTheory.BigradedDG.UpperBounds

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace UpperBounds
open Morita.ShiftedRepresentable Filter Function

variable {A : Morita.DGAlgebra} {I : Type} {B : Morita.IndexedCategory I}

lemma depth_shift (M : Morita.RightModule B) (n : ℤ) (i : I) :
    Morita.VanishesBelow ((line (0, -n) ⊚ M).c () i) 0 ↔ Morita.VanishesBelow (M.c () i) n := by
  constructor
  · intro h g b x hx
    apply (bijective_insert_lineGenerator (0, -n) M i).injective
    exact (h (by rw [totalDegree_add]; change 0 + -n + totalDegree g < 0; omega)
      ((homogeneous_lineGenerator _).barPairing hx)).trans (map_zero _).symm
  · intro h g b y hy
    obtain ⟨x, hx, rfl⟩ := exists_homogeneous_preimage _ hy
    rw [h _ hx, map_zero]
    have s := totalDegree_add (g-(0, -n)) (0, -n)
    rw [sub_add_cancel] at s
    change totalDegree g = _ + (0 + -n) at s
    omega

def hWeight : OAI.CategoryTheory.DG.Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

abbrev truncationMap (A : Morita.DGAlgebra) := Morita.toQuasiFunctor (hWeight.incl A)

lemma fullyFaithful_truncation (low : Morita.NonpositiveCohomology A) :
    (truncationMap A).FullyFaithful := by
  apply hWeight.incl_ff
  intro i j d b x g
  by_contra n
  exact b.not_ge (low d ⟨x, g, n⟩)

variable (M : Morita.RightModule A)

lemma truncations_exhaust :
    Morita.ExhaustiveInclusions atTop (fun n => (hWeight.truncateRightModule n M).inc) where
  inj _ _ _ _ _ e := Subtype.ext e
  eventually_mem_range i j x :=
    (hWeight.eventual_cut (X := M.c i j) x).mono fun _ p => ⟨⟨x, p⟩, rfl⟩

lemma truncated_test (n : ℤ) (low : Morita.NonpositiveCohomology A) (seed : M.VanishesBelow 0) :
    let P := (hWeight.truncateRightModule n M).bimodule ⊚ (truncationMap A).bimodule
    Morita.BoundedAbove (Morita.cohomSupport (P.c () ())) ∧ P.VanishesBelow 0 := by
  let N := (hWeight.truncateRightModule n M).bimodule
  let f := ((truncationMap A).pointedAt ()).pairRight N
  have bij : Bijective f := ((fullyFaithful_truncation low).corep ()).barPairing_bij N ()
  constructor
  · refine ⟨n, ?_⟩
    rintro d ⟨x, g, nz⟩
    by_contra! b
    obtain ⟨y, rfl⟩ := bij.surjective x
    have z : y = 0 := hWeight.class_high (X := M.c () ())
      (f.reflects_degree bij.injective g) b
    exact nz (by rw [z, map_zero])
  · rintro _ _
    apply (Morita.ConeBound.of_bij bij).vanishesBelow
    exact (seed () ()).of_inj (hWeight.class_injective (X := M.c () ()) (k := n))

lemma bound_of_truncated_tests (low : Morita.NonpositiveCohomology A) (seed : M.VanishesBelow 0)
    (P : Morita.Bimodule A B) (j)
    (limited : ∀ Q : Morita.BoundedTestModule A, Morita.VanishesBelow ((Q.rightModule ⊚ P).c () j)
        0) :
    Morita.VanishesBelow ((M ⊚ P).c () j) 0 := by
  let F := hWeight.incl A
  have q : (M.returnMap F).QuasiIso := fun i j =>
    M.returnMap_quasi F (fullyFaithful_truncation low) i j
  have de := (M.returnMap F).toDerivedIso q
  apply (Morita.ConeBound.of_bij ((de.append P).bijective () j)).vanishesBelow
  intro d b x g
  obtain ⟨n, y, gy, e⟩ :=
    ((((truncations_exhaust M).append (truncationMap A).bimodule).append P).cohomology_eventually_mem_range g).exists
  have z : y = 0 :=
    limited ⟨_, (truncated_test M n low seed).1, (truncated_test M n low seed).2⟩ b gy
  rw [z, map_zero] at e
  exact e.symm

lemma bound_of_bounded_tests (low : Morita.NonpositiveCohomology A) {i}
    (P : Morita.PointedBimodule A B () i) (j)
    (limited : ∀ Q : Morita.BoundedTestModule A, Morita.VanishesBelow
        ((Q.rightModule ⊚ P.bimodule).c () j) 0) :
    P.PreservesColumnBound j := by
  intro M n seed
  apply (depth_shift _ n j).mp
  apply (Morita.ConeBound.of_bij ((Morita.barAssociator (line (0, -n)) M P.bimodule).symm.bijective
        () j)).vanishesBelow
  exact bound_of_truncated_tests _ low (fun i k => (depth_shift M n k).mpr (seed i k)) P.bimodule j
    limited

end UpperBounds

theorem upper_bound_test : Morita.BoundedTestCriterion where
  boundedAbove := UpperBounds.bounded_above_of_nilpotent
  all_modules := UpperBounds.bound_of_bounded_tests
  locallyNilpotent := by
    intro I B A i M P j v n
    exact Morita.locallyNilpotent_bar _ _ _ _ (fun _ =>
      Morita.locallyNilpotent_bar P.bimodule (Morita.pointedEndInclusion B i).bimodule _ _ (fun _ => Morita.locallyNilpotent_precomp n))

end

end OAI.CategoryTheory.BigradedDG
