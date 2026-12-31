module

public import OAI.NumberTheory.Langlands.ED.Model.Defines.DiagonalLocal
public import OAI.NumberTheory.Langlands.ED.Model.Double.DoubleCover

/-!
# Sampling closed points

The two standard charts visit all points valued in a local ring.
On each chart, evaluation at an infinite set of algebraic points is
jointly injective.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Model.Samples

open _root_.CategoryTheory Defines QuadraticAlgebra
open Polynomial hiding C

abbrev Poly := CommAlgCat.of K0 K0[X]

def cubic : Poly := X^3-X

abbrev R := Double.Quad cubic

variable {A : CommAlgCat.{0} K0}

lemma exists_chart (i : Bool) (x y : A) (h : y^2 = x^3-x) :
    ∃ p, chart i p x y := by
  cases i
  · exact exists_rep ⟨1, 0, by simp⟩ (by rw [h]; unfold branch; ring)
  exact ⟨_, rep_finite h⟩

lemma universal (i) :
    ∃ p : C R, chart i p (Double.extend cubic X) ω :=
  exists_chart _ _ _ (by rw [Double.omega_sq, ←map_pow, ←map_sub]; rfl)

def pt (i) := (universal i).choose

lemma lift (i) (p : C A) (x y) (h : chart i p x y) :
    ∃ φ : R ⟶ A, C.map φ (pt i) = p ∧
      Double.extend cubic ≫ φ = CommAlgCat.ofHom (aeval x) := by
  obtain ⟨φ, he, ho⟩ := Double.lift (a := cubic) (CommAlgCat.ofHom (aeval x)) y (by
    change _ = aeval x (X^3-X)
    rw [map_sub, map_pow, aeval_X, h.eqn])
  refine ⟨φ, (((universal i).choose_spec.map φ).eq_iff h).mpr ⟨?_, ho⟩, he⟩
  change (Double.extend cubic ≫ φ) X = _
  rw [he]
  exact aeval_X ..

lemma visit_chart [IsLocalRing A] (p : C A) : ∃ i x y, chart i p x y := by
  obtain ⟨x, t, y, h⟩ := has_rep p
  obtain ⟨a, b, e⟩ := h.coprime
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with k|k
  · obtain ⟨u, rfl⟩ := (IsUnit.mul_iff.mp k).2
    exact ⟨_, _, _, other_chart h⟩
  obtain ⟨u, rfl⟩ := (IsUnit.mul_iff.mp k).2
  exact ⟨_, _, _, finite_chart h⟩

lemma visit [IsLocalRing A] (p : C A) : ∃ (i : Bool) (φ : R ⟶ A), C.map φ (pt i) = p := by
  obtain ⟨i, x, y, h⟩ := visit_chart p
  obtain ⟨φ, hφ, _⟩ := lift i p x y h
  exact ⟨i, φ, hφ⟩

def fiber (i : Bool) (x : BaseAlg) := {p | ∃ y, chart i p x y}

lemma finite_fiber (i : Bool) (x : BaseAlg) : (fiber i x).Finite := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) zero_lt_two
  obtain ⟨p, hp⟩ := exists_chart i x y hy
  obtain ⟨q, hq⟩ := exists_chart i x (-y) ((neg_sq y).trans hy)
  apply (Set.finite_singleton q).insert p |>.subset
  rintro z ⟨w, h⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.eqn.trans hy.symm) with e|e
  · exact .inl ((h.eq_iff hp).mpr ⟨rfl, e⟩)
  exact .inr ((h.eq_iff hq).mpr ⟨rfl, e⟩)

lemma change_chart {i} {p : C BaseAlg} {x y} (h : chart i p x y) (hx : x ≠ 0) (j) :
    ∃ z w, chart j p z w := by
  cases i <;> cases j
  · exact ⟨_, _, h⟩
  · let u := Units.mk0 (-x) (neg_ne_zero.mpr hx)
    exact ⟨_, _, finite_chart (u := u) h⟩
  · exact ⟨_, _, other_chart (u := Units.mk0 x hx) h⟩
  · exact ⟨_, _, h⟩

lemma infinite_slots {S : Set (C BaseAlg)} (hS : S.Infinite) (i : Bool) :
    {x : BaseAlg | ∃ p ∈ S, p ∈ fiber i x}.Infinite := by
  intro h
  apply hS
  apply (((finite_fiber false 0).union (finite_fiber true 0)).union
    (h.biUnion (fun x _ => finite_fiber i x))).subset
  intro p hp
  obtain ⟨j, x, y, k⟩ := visit_chart p
  by_cases hx : x = 0
  · subst x; left
    cases j
    · exact .inl ⟨_, k⟩
    · exact .inr ⟨_, k⟩
  obtain ⟨z, w, g⟩ := change_chart k hx i
  exact .inr (Set.mem_biUnion (show ∃ p ∈ S, p ∈ fiber i z from ⟨p, hp, _, g⟩) ⟨_, g⟩)

lemma norm_zero_only (w : R) (h : QuadraticAlgebra.norm w = 0) : w = 0 := by
  rw [norm_def, zero_mul, zero_mul, add_zero, sub_eq_zero, mul_assoc, ←sq, ←sq] at h
  by_cases hz : w.im = 0
  · rw [hz] at h
    exact QuadraticAlgebra.ext (by simpa using h) hz
  have hc : natDegree cubic = 3 := by
    rw [cubic, natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hc' : cubic ≠ 0 := by intro he; simp [he] at hc
  have k := congrArg natDegree h
  rw [natDegree_mul hc' (pow_ne_zero _ hz), hc, natDegree_pow, natDegree_pow] at k
  omega

lemma separate {S : Set (C BaseAlg)} (hS : S.Infinite) (i : Bool) (w : R)
    (h : ∀ φ : R ⟶ BaseAlg, C.map φ (pt i) ∈ S → φ w = 0) : w = 0 := by
  apply norm_zero_only
  apply eq_zero_of_infinite_isRoot
  apply (infinite_slots hS i).mono
  rintro x ⟨p, hp, y, g⟩
  obtain ⟨φ, rfl, hφ⟩ := lift i p x y g
  have he : (Double.extend cubic ≫ φ) (QuadraticAlgebra.norm w) = 0 := by
    change φ (algebraMap Poly R _) = _
    erw [algebraMap_norm_eq_mul_star, map_mul, h φ hp, zero_mul]
  rw [hφ] at he
  exact (aeval_def _ _).symm.trans he

instance : Infinite (C BaseAlg) := by
  have h (x : BaseAlg) : ∃ (p : C BaseAlg) (y : BaseAlg), chart true p x y := by
    obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) zero_lt_two
    obtain ⟨p, k⟩ := exists_chart true x y e
    exact ⟨_, _, k⟩
  choose p y g using h
  exact Infinite.of_injective p (fun u v h => (((g u).eq_iff (g v)).mp h).1)

end OAI.NumberTheory.Langlands.ED.Model.Samples
