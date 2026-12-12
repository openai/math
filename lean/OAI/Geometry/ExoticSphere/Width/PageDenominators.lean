import OAI.Geometry.ExoticSphere.Sweep.FrickeRelations
import OAI.Geometry.ExoticSphere.TraceRigidity

/-!
Write the handle-page equations in the coefficient ring and identify the degree-zero polynomials to
be inverted.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep MvPolynomial
open Incidence

private theorem inLevel_zero_rename {ι : Type*} (v : ι → CoefficientIndex)
    (hv : ∀ i, (v i).2.2 = 0) (p : MvPolynomial ι ℂ) :
    HasWeight (rename v p) 0 := by
  intro m hm
  apply Finset.sum_eq_zero
  intro g hg
  obtain ⟨i, _, rfl⟩ := mem_vars_rename v p ((mem_vars_iff_mem_support g).2 ⟨m, hm, hg⟩)
  simp [hv]

theorem denominator_tau_zero (q : MvPolynomial BoundaryLoop ℂ) (hq : rename capIndex q ≠ 0) :
    Denominator (rename (fun t => tau t 0) q) := by
  refine ⟨inLevel_zero_rename _ (fun _ => rfl) _, q, 0, hq, ?_⟩
  simp

theorem denominator_leader : Denominator leader := by
  let v : Handle × TraceVariable → CoefficientIndex := fun t => (t.1, t.2, 0)
  let p : MvPolynomial (Handle × TraceVariable) ℂ :=
    ∏ r : Handle, X (r, TraceVariable.a) * X (r, TraceVariable.b)
  have e : rename v p = leader := by simp [p, v, leader, map_prod]
  refine ⟨e ▸ inLevel_zero_rename v (fun _ => rfl) p, 1, 1, by simp, ?_⟩
  simp

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep TraceRigidity

variable {R : Type} [CommRing R]

def coefficients (x : LaurentSeries R) (i : ℤ) : R := x.coeff (-i)

theorem coefficients_injective : Function.Injective (coefficients (R := R)) := by
  intro x y h
  ext i
  simpa [coefficients] using congrFun h (-i)

def ofBound (a : ℤ → R) (N : ℤ) (h : ∀ i, N < i → a i = 0) : LaurentSeries R where
  coeff i := a (-i)
  isPWO_support' := by
    have hb : BddBelow (Function.support (fun i => a (-i))) := by
      refine ⟨-N, ?_⟩
      intro i hi
      by_contra! e
      exact hi (h (-i) (by omega))
    exact Set.IsWF.isPWO hb.wellFoundedOn_lt

theorem coefficients_add (x y : LaurentSeries R) :
    coefficients (x + y) = coefficients x + coefficients y :=
  rfl

theorem coefficients_sub (x y : LaurentSeries R) :
    coefficients (x - y) = coefficients x - coefficients y :=
  rfl

theorem coefficients_C (a : R) : coefficients (HahnSeries.C a) = mon a := by
  funext i
  simp [coefficients, HahnSeries.C, HahnSeries.coeff_single, mon]

theorem coefficients_mul (x y : LaurentSeries R) :
    coefficients (x * y) = conv (coefficients x) (coefficients y) := by
  classical
  funext i
  change (x * y).coeff (-i) = ∑ᶠ j, x.coeff (-j) * y.coeff (-(i-j))
  rw [HahnSeries.coeff_mul]
  let s := Finset.antidiagonal x.isPWO_support y.isPWO_support (-i)
  let index : ℤ × ℤ → ℤ := fun a => -a.1
  have support : Function.support (fun j => x.coeff (-j) * y.coeff (-(i-j))) ⊆
      (s.image index : Finset ℤ) := by
    intro j hj
    apply Finset.mem_image.mpr
    refine ⟨(-j, -(i-j)), Finset.mem_antidiagonal.mpr ⟨?_, ?_, by dsimp; omega⟩, neg_neg j⟩
    · exact left_ne_zero_of_mul hj
    · exact right_ne_zero_of_mul hj
  have inj : Set.InjOn index (s : Set (ℤ × ℤ)) := by
    intro a ha b hb hab
    have ea := (Finset.mem_antidiagonal.mp ha).2.2
    have eb := (Finset.mem_antidiagonal.mp hb).2.2
    have e : -a.1 = -b.1 := hab
    exact Prod.ext (by omega) (by omega)
  rw [finsum_eq_sum_of_support_subset _ support, Finset.sum_image inj]
  apply Finset.sum_congr rfl
  intro a ha
  have e := (Finset.mem_antidiagonal.mp ha).2.2
  simp only [index, neg_neg]
  rw [show -(i - -a.1) = a.2 by omega]

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep TraceRigidity
open Incidence
open scoped Polynomial

variable {S : Type*} [CommRing S]

def handlePage (t : TraceVariable → S) (pi qi : S) : TraceData S
  | .detX => t .p
  | .detXInv => pi
  | .detY => t .q
  | .detYInv => qi
  | .x => t .a
  | .xInv => pi * t .a
  | .xSq => t .a ^ 2 - 2 * t .p
  | .xInvSq => (pi * t .a) ^ 2 - 2 * pi
  | .y => t .b
  | .yInv => qi * t .b
  | .ySq => t .b ^ 2 - 2 * t .q
  | .yInvSq => (qi * t .b) ^ 2 - 2 * qi
  | .z => t .c
  | .zInv => (pi * qi) * t .c
  | .comm | .commInv => t .d

structure TraceEquations (t : TraceVariable → S) : Prop where
  a_sq : t .a ^ 2 = t .p * t (.squaredTrace .a)
  b_sq : t .b ^ 2 = t .q * t (.squaredTrace .b)
  d_sq : t .d ^ 2 = t (.squaredTrace .d)
  cubic : t .p * t .q * (2 + t .d) =
    t .q * t .a ^ 2 + t .p * t .b ^ 2 + t .c ^ 2 - t .a * t .b * t .c

theorem handlePage_law {t : TraceVariable → S} (h : TraceEquations t) {pi qi : S}
    (hp : t .p * pi = 1) (hq : t .q * qi = 1) : TraceData.TraceIdentities (handlePage t pi qi) := by
  constructor
  · exact hp
  · exact hq
  · change t .p * (pi * t .a) = t .a
    rw [← mul_assoc, hp, one_mul]
  · change t .q * (qi * t .b) = t .b
    rw [← mul_assoc, hq, one_mul]
  · change (t .p * t .q) * ((pi * qi) * t .c) = t .c
    rw [← mul_assoc, mul_mul_mul_comm, hp, hq, one_mul, one_mul]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp [handlePage]
    linear_combination h.cubic

def tieProduct (g : TraceData S) : Loop → S
  | .a => g .x * g .xInv
  | .b => g .y * g .yInv
  | .d => g .comm * g .commInv

theorem tieProduct_handlePage {t : TraceVariable → S} (h : TraceEquations t) {pi qi : S}
    (hp : t .p * pi = 1) (hq : t .q * qi = 1) (l : Loop) :
    tieProduct (handlePage t pi qi) l = t (.squaredTrace l) := by
  cases l with
  | a =>
    change t .a * (pi * t .a) = t (.squaredTrace .a)
    calc
      _ = pi * t .a ^ 2 := by ring
      _ = _ := by rw [h.a_sq, ← mul_assoc, mul_comm pi, hp, one_mul]
  | b =>
    change t .b * (qi * t .b) = t (.squaredTrace .b)
    calc
      _ = qi * t .b ^ 2 := by ring
      _ = _ := by rw [h.b_sq, ← mul_assoc, mul_comm qi, hq, one_mul]
  | d => exact (pow_two (t .d)).symm.trans h.d_sq

theorem meet_of_ties (g : Triple S) (h : ∀ s t : BoundaryLoop, capIndex s = capIndex t →
    tieProduct (g s.1) s.2 = tieProduct (g t.1) t.2) : Triple.Matched g :=
  ⟨h (0, .a) (0, .d) (by decide), h (0, .a) (2, .b) (by decide),
   h (0, .b) (1, .d) (by decide), h (1, .a) (2, .a) (by decide),
   h (1,.b) (2,.d) (by decide)⟩

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep TraceRigidity MvPolynomial
open scoped Polynomial

variable {R k : Type} [CommRing R] [_root_.Algebra ℂ R] [Field k] [_root_.Algebra ℂ k]

theorem trace_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {t : TraceVariable → A} (ht : TraceEquations t) : TraceEquations (φ ∘ t) := by
  constructor
  · simpa using congrArg φ ht.a_sq
  · simpa using congrArg φ ht.b_sq
  · simpa using congrArg φ ht.d_sq
  · simpa [map_ofNat] using congrArg φ ht.cubic

theorem series_equations {A : Type} [CommRing A] (t : TraceVariable → LaurentSeries A)
    (h : FrickeRelations (fun L => coefficients (t L))) :
    TraceEquations t ∧
    t .p * t .pinv = HahnSeries.C ((t .a).coeff 0 ^ 2) ∧
    t .q * t .qinv = HahnSeries.C ((t .b).coeff 0 ^ 2) := by
  have hc (L) : coefficients (t L) 0 = (t L).coeff 0 := by simp [coefficients]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply coefficients_injective
    simpa only [pow_two, coefficients_mul] using h.asq
  · apply coefficients_injective
    simpa only [pow_two, coefficients_mul] using h.bsq
  · apply coefficients_injective
    simpa only [pow_two, coefficients_mul] using h.dsq
  · apply coefficients_injective
    rw [show (2 : LaurentSeries A) = HahnSeries.C (2 : A) from (map_ofNat HahnSeries.C 2).symm]
    simpa only [pow_two, mul_assoc, coefficients_sub, coefficients_add, coefficients_mul,
      coefficients_C] using h.fricke
  · apply coefficients_injective
    simpa only [coefficients_mul, coefficients_C, hc] using h.punit
  · apply coefficients_injective
    simpa only [coefficients_mul, coefficients_C, hc] using h.qunit

theorem onCoeffs_C {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) : LaurentSeries.mapCoeffs φ (HahnSeries.C a) = HahnSeries.C (φ a) := by
  ext i
  by_cases hi : i = 0 <;> simp [LaurentSeries.coeff_map, HahnSeries.C, hi]

end Width.Cubic

end

end OAI.Geometry.ExoticSphere
