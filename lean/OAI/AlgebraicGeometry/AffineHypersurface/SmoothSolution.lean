module

public import OAI.AlgebraicGeometry.AffineHypersurface.Points
public import OAI.AlgebraicGeometry.AffineHypersurface.Smooth
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import OAI.RingTheory.Ideal.PrimeAvoidance
import OAI.RingTheory.LocalRing.Generators

/-!
# Sections of a hypersurface with unimodular gradient

At a point over a local ring, a single partial derivative must be a unit.
For a general ring the partial derivatives must generate the unit ideal. Finitely
many such sections are contained in a common smooth principal open. Its defining
function can be chosen to take the value one on each section.
-/

namespace OAI.AlgebraicGeometry.AffineHypersurface

@[expose] public section

open _root_.MvPolynomial OAI.Algebra.MvPolynomial

variable {ι J R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra R T]

structure IsSmoothSolution (p : MvPolynomial ι R) (x : ι → S) : Prop where
  eq_zero : aeval x p = 0
  span_partial_eq_top : Ideal.span (Set.range fun i => aeval x (pderiv i p)) = ⊤

variable {p : MvPolynomial ι R} {x : ι → S}

theorem isSmoothSolution_iff_of_isLocalRing [IsLocalRing S] :
    IsSmoothSolution p x ↔ aeval x p = 0 ∧ ∃ i, IsUnit (aeval x (pderiv i p)) := by
  rw [← RingTheory.LocalRing.span_range_eq_top_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem IsSmoothSolution.map (h : IsSmoothSolution p x) (f : S →ₐ[R] T) :
    IsSmoothSolution p (f ∘ x) where
  eq_zero := by rw [Function.comp_def, ← comp_aeval_apply, h.eq_zero, map_zero]
  span_partial_eq_top := by
    simpa only [Ideal.map_span, Ideal.map_top, ← Set.range_comp', Function.comp_def,
      comp_aeval_apply]
      using congrArg (Ideal.map f) h.span_partial_eq_top

theorem IsSmoothSolution.of_isLocalHom [IsLocalRing S] [IsLocalRing T]
    {f : S →ₐ[R] T} [IsLocalHom f] (h : IsSmoothSolution p (f ∘ x))
    (e : aeval x p = 0) : IsSmoothSolution p x := by
  rw [isSmoothSolution_iff_of_isLocalRing] at h ⊢
  obtain ⟨i, hi⟩ := h.2
  rw [Function.comp_def, ← comp_aeval_apply] at hi
  exact ⟨e, i, (isUnit_map_iff f _).mp hi⟩

theorem IsSmoothSolution.map_gradientIdeal_eq_top (h : IsSmoothSolution p x) :
    Ideal.map (aeval x) (gradientIdeal p) = ⊤ := by
  rw [map_gradientIdeal_aeval, h.span_partial_eq_top]

/-- For a homogeneous polynomial of degree at least two the unit-gradient
condition forces the homogeneous coordinates to generate the unit ideal. -/
theorem IsSmoothSolution.span_range_eq_top (h : IsSmoothSolution p x) {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : 2 ≤ d) :
    Ideal.span (Set.range x) = ⊤ := by
  have v := (gradientIdeal_le_pow_idealOfVars hp).trans (Ideal.pow_le_self (by omega))
  have u := eq_top_mono (Ideal.map_mono (f := aeval x) v) h.map_gradientIdeal_eq_top
  simpa only [idealOfVars, Ideal.map_span, ← Set.range_comp', aeval_X] using u

theorem isSmoothSolution_of_isUnit {g : MvPolynomial ι R} (hx : aeval x p = 0)
    (hg : g ∈ gradientIdeal p) (hu : IsUnit (aeval x g)) : IsSmoothSolution p x where
  eq_zero := hx
  span_partial_eq_top := by
    rw [← map_gradientIdeal_aeval]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg) hu

/-- The universal point of the basic open where a member of the gradient ideal is a unit. -/
theorem isSmoothSolution_coordinates {g : MvPolynomial ι R} (hg : g ∈ gradientIdeal p) :
    IsSmoothSolution p (coordinates p g) :=
  isSmoothSolution_of_isUnit (by rw [aeval_coordinates, restrict_self]) hg (by
    rw [aeval_coordinates]
    exact isUnit_restrict p g)

theorem IsSmoothSolution.exists_eval_eq_one {v : ι → R} (h : IsSmoothSolution p v) :
    ∃ g ∈ gradientIdeal p, MvPolynomial.eval v g = 1 := by
  have hs : Function.Surjective (MvPolynomial.eval v) := fun a => ⟨C a, eval_C ..⟩
  exact (Ideal.mem_map_iff_of_surjective _ hs).mp
    (show 1 ∈ Ideal.map (aeval v) (gradientIdeal p) by rw [h.map_gradientIdeal_eq_top]; trivial)

/-- A common basic open for finitely many sections of the smooth locus. -/
theorem exists_mem_gradientIdeal_forall_eval_eq_one [Finite J] {v : J → ι → R}
    (h : ∀ j, IsSmoothSolution p (v j)) :
    ∃ g ∈ gradientIdeal p, ∀ j, MvPolynomial.eval (v j) g = 1 :=
  RingTheory.Ideal.exists_mem_forall_eq_one (S := fun _ => R) (fun j => MvPolynomial.eval (v j))
    (fun j => (h j).exists_eval_eq_one)

theorem IsSmoothSolution.exists_eval_eq_one_pair {v w : ι → R}
    (hv : IsSmoothSolution p v) (hw : IsSmoothSolution p w) :
    ∃ g ∈ gradientIdeal p, MvPolynomial.eval v g = 1 ∧ MvPolynomial.eval w g = 1 := by
  obtain ⟨g, hg, e⟩ := exists_mem_gradientIdeal_forall_eval_eq_one
    (p := p) (v := fun b : Bool => if b then v else w)
    (by rintro (_ | _); exact hw; exact hv)
  exact ⟨g, hg, e true, e false⟩

end

end OAI.AlgebraicGeometry.AffineHypersurface
