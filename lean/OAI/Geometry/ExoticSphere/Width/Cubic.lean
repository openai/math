import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import OAI.Geometry.ExoticSphere.Width.PageDenominators

/-!
Specialize the graded coefficient ring at a prime containing the pole terms. The cubic trace
identities and matching across the pages force all pole coefficients to vanish.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep MvPolynomial

abbrev coefficientGrade := weightedHomogeneousSubmodule ℂ (fun g : CoefficientIndex => g.2.2)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem mem_coefficientGrade (p : PolynomialRing) (n : ℤ) :
    p ∈ coefficientGrade n ↔ HasWeight p n := by
  rw [mem_weightedHomogeneousSubmodule]
  constructor
  · intro h m hm
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, nsmul_eq_mul] using h
      (mem_support_iff.mp hm)
  · intro h m hm
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, nsmul_eq_mul] using h m
      (mem_support_iff.mpr hm)

/-- The pure denominators, before adding an element of the positive-letter ideal. -/
def denominators : Submonoid PolynomialRing where
  carrier := {p | ∃ (q : MvPolynomial BoundaryLoop ℂ) (n : ℕ), rename capIndex q ≠ 0 ∧
    p = rename (fun t => tau t 0) q * leader ^ n}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨p, m, hp, rfl⟩ ⟨q, n, hq, rfl⟩
    refine ⟨p * q, m + n, by simpa using mul_ne_zero hp hq, ?_⟩
    rw [map_mul, pow_add, mul_mul_mul_comm]

theorem denominator_grade {a : PolynomialRing} (ha : a ∈ denominators) :
    a ∈ coefficientGrade 0 := by
  obtain ⟨q, n, hq, rfl⟩ := ha
  have h₁ := (mem_coefficientGrade _ 0).mpr (denominator_tau_zero q hq).1
  have h₂ := (mem_coefficientGrade _ 0).mpr denominator_leader.1
  have pow := SetLike.pow_mem_graded n h₂
  simpa only [nsmul_zero, add_zero] using SetLike.mul_mem_graded h₁ pow

theorem posIdeal_homogeneous : PositiveIdeal.IsHomogeneous coefficientGrade := by
  apply Ideal.homogeneous_span
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g.2.2, isWeightedHomogeneous_X ℂ _ g⟩

def homogeneousKernel {k : Type} [Field k] (point : PolynomialRing →+* k) : Ideal PolynomialRing :=
  ((RingHom.ker point).homogeneousCore coefficientGrade).toIdeal

theorem homogeneousKernel_prime {k : Type} [Field k] (point : PolynomialRing →+* k) :
    (homogeneousKernel point).IsPrime :=
  Ideal.IsPrime.homogeneousCore (𝒜 := coefficientGrade) (RingHom.ker_isPrime point)

theorem homogeneousKernel_le_ker {k : Type} [Field k] (point : PolynomialRing →+* k) :
    homogeneousKernel point ≤ RingHom.ker point := Ideal.toIdeal_homogeneousCore_le _ _

theorem exists_pole_prime {R k : Type} [CommRing R] [_root_.Algebra ℂ R] [Field k]
    [_root_.Algebra ℂ k]
    (f : CoefficientMap R) (χ : R →ₐ[ℂ] k) (hw : InvertsDenominators f) :
    ∃ I : Ideal PolynomialRing, I.IsPrime ∧ homogeneousKernel (χ.comp f).toRingHom ≤ I ∧
      PositiveIdeal ≤ I ∧ Disjoint (I : Set PolynomialRing) denominators := by
  let Q := homogeneousKernel (χ.comp f).toRingHom
  have hQ : Q.IsHomogeneous coefficientGrade :=
    ((RingHom.ker (χ.comp f).toRingHom).homogeneousCore _).2
  have disj :
      Disjoint ((Q ⊔ PositiveIdeal : Ideal PolynomialRing) : Set PolynomialRing) denominators := by
    apply Set.disjoint_left.mpr
    intro a ha hd
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha
    let proj := weightedHomogeneousComponent (fun g : CoefficientIndex => g.2.2) 0 (R := ℂ)
    have fixed : proj a = a := by
      simpa [proj] using (weightedHomogeneousComponent_of_mem (m := (0 : ℤ)) (denominator_grade hd))
    have e : proj u + proj v = a := by rw [← map_add, huv, fixed]
    have hu' : proj u ∈ Q := weightedHomogeneousComponent_mem_of_mem ℂ _ hQ hu 0
    have hv' : proj v ∈ PositiveIdeal :=
      weightedHomogeneousComponent_mem_of_mem ℂ _ posIdeal_homogeneous hv 0
    have sp : Denominator (proj u) := by
      obtain ⟨q, n, hq, eq⟩ := hd
      refine ⟨(mem_coefficientGrade _ _).mp (weightedHomogeneousComponent_mem _ _ _),
        q, n, hq, ?_⟩
      rw [← eq, ← e, sub_add_cancel_left]
      exact PositiveIdeal.neg_mem hv'
    have hz : χ (f (proj u)) = 0 := homogeneousKernel_le_ker _ hu'
    exact ((hw _ sp).map χ).ne_zero hz
  obtain ⟨I, hI, hle, hd⟩ := (Q ⊔ PositiveIdeal).exists_le_prime_disjoint denominators disj
  exact ⟨I, hI, le_sup_left.trans hle, le_sup_right.trans hle, hd⟩

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep MvPolynomial TraceRigidity
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def gradedSeries : Subring (LaurentSeries PolynomialRing) where
  carrier := {x | ∀ i, x.coeff i ∈ coefficientGrade (-i)}
  zero_mem' := fun i => by simp [HahnSeries.coeff_zero]
  one_mem' := by
    intro i
    by_cases e : i = 0
    · subst i
      rw [HahnSeries.coeff_one, ite_eq_left rfl, neg_zero]
      exact SetLike.GradedOne.one_mem
    · simp [HahnSeries.coeff_one, e]
  add_mem' := fun hx hy i => add_mem (hx i) (hy i)
  neg_mem' := fun hx i => neg_mem (hx i)
  mul_mem' := by
    intro x y hx hy i
    rw [HahnSeries.coeff_mul]
    apply Submodule.sum_mem
    intro j hj
    have e := (Finset.mem_antidiagonal.mp hj).2.2
    simpa only [← neg_add, e] using SetLike.mul_mem_graded (hx j.1) (hy j.2)

private theorem C_graded {a : PolynomialRing} (ha : a ∈ coefficientGrade 0) :
    HahnSeries.C a ∈ gradedSeries := by
  intro i
  by_cases hi : i = 0
  · subst i
    simpa using ha
  · simp [HahnSeries.C, hi]

private def symbol (N : ℤ) (r : Sweep.Handle) (L : TraceVariable) : gradedSeries :=
  ⟨ofBound (fun j => if j ≤ N then X (r, L, j) else 0) N (fun _ h => ite_eq_right (not_le.mpr h)),
    fun i => by
      change (if -i ≤ N then X (r, L, -i) else 0) ∈ coefficientGrade (-i)
      split
      · exact isWeightedHomogeneous_X ℂ _ _
      · exact zero_mem _⟩

private theorem transfer {A k : Type} [CommRing A] [Field k] (point : PolynomialRing →+* k)
    (β : PolynomialRing →+* A) (hβ : homogeneousKernel point ≤ RingHom.ker β)
    (x y : gradedSeries) (h : LaurentSeries.mapCoeffs point x.val =
        LaurentSeries.mapCoeffs point y.val) :
    LaurentSeries.mapCoeffs β x.val = LaurentSeries.mapCoeffs β y.val := by
  ext i
  change β (x.val.coeff i) = β (y.val.coeff i)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hβ
  apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨-i, sub_mem (x.2 i) (y.2 i)⟩
  change point (x.val.coeff i - y.val.coeff i) = 0
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun u : LaurentSeries k => u.coeff i) h

private theorem transfer_trace {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (v : A →+* B) (w : A →+* C) (h : ∀ x y, v x = v y → w x = w y)
    (t : TraceVariable → A) (hv : TraceEquations (v ∘ t)) : TraceEquations (w ∘ t) := by
  constructor
  · change w (t .a) ^ 2 = w (t .p) * w (t (.squaredTrace .a))
    rw [← map_pow, ← map_mul]
    apply h
    simpa using hv.a_sq
  · change w (t .b) ^ 2 = w (t .q) * w (t (.squaredTrace .b))
    rw [← map_pow, ← map_mul]
    apply h
    simpa using hv.b_sq
  · change w (t .d) ^ 2 = w (t (.squaredTrace .d))
    rw [← map_pow]
    apply h
    simpa using hv.d_sq
  · simp only [Function.comp_apply, ← map_ofNat w 2, ← map_pow, ← map_mul, ← map_add, ← map_sub]
    apply h
    simpa [map_ofNat] using hv.cubic

theorem lift_series {R k A : Type} [CommRing R] [_root_.Algebra ℂ R] [Field k] [_root_.Algebra ℂ k]
    [CommRing A]
    (f : CoefficientMap R) (χ : R →ₐ[ℂ] k) (hc : SatisfiesFricke f)
    (ht : ∀ s u : BoundaryLoop, capIndex s = capIndex u → ∀ i, χ (f (tauX s i)) = χ (f (tauX u i)))
    (β : PolynomialRing →+* A) (hβ : homogeneousKernel (χ.comp f).toRingHom ≤ RingHom.ker β) :
    ∃ t : Sweep.Handle → TraceVariable → LaurentSeries A,
      (∀ r L i, (t r L).coeff (-i) = β (X (r, L, i))) ∧
      (∀ r, TraceEquations (t r) ∧
        t r .p * t r .pinv = HahnSeries.C ((t r .a).coeff 0 ^ 2) ∧
        t r .q * t r .qinv = HahnSeries.C ((t r .b).coeff 0 ^ 2)) ∧
      (∀ s u : BoundaryLoop, capIndex s = capIndex u → t s.1 (.squaredTrace s.2) =
          t u.1 (.squaredTrace u.2)) := by
  choose N hN using fun r => (hc r).boundedAbove
  let U r L := symbol (N r) r L
  let raw := (LaurentSeries.mapCoeffs f.toRingHom).comp gradedSeries.subtype
  let point := (χ.comp f).toRingHom
  let v := (LaurentSeries.mapCoeffs point).comp gradedSeries.subtype
  let w := (LaurentSeries.mapCoeffs β).comp gradedSeries.subtype
  have trans (x y) : v x = v y → w x = w y := transfer point β hβ x y
  have cr (r L) : coefficients (raw (U r L)) = fun i => f (X (r, L, i)) := by
    funext i
    change f (if - -i ≤ N r then X (r, L, - -i) else 0) = _
    rw [neg_neg]
    split_ifs with hi
    · rfl
    · rw [map_zero, hN r L i (by omega)]
  have rawEq (r) :=
    series_equations (raw ∘ U r) (by simpa only [Function.comp_apply, cr] using hc r)
  let χs := LaurentSeries.mapCoeffs χ.toRingHom
  have composition (x) : χs (raw x) = v x := by ext; rfl
  have rel (r) : TraceEquations (v ∘ U r) := by
    have e : χs ∘ (raw ∘ U r) = v ∘ U r := funext fun _ => composition _
    rw [← e]
    exact trace_map χs (rawEq r).1
  have cw (r L i) : (w (U r L)).coeff (-i) = β (X (r, L, i)) := by
    change β (if - -i ≤ N r then X (r, L, - -i) else 0) = _
    rw [neg_neg]
    split_ifs with hi
    · rfl
    · rw [map_zero]
      symm
      apply hβ
      apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, isWeightedHomogeneous_X ℂ _ _⟩
      change χ (f (X (r, L, i))) = 0
      rw [hN r L i (by omega), map_zero]
  have det (r : Sweep.Handle) (D E V : TraceVariable)
      (he : raw (U r D) * raw (U r E) = HahnSeries.C ((raw (U r V)).coeff 0 ^ 2)) :
      w (U r D) * w (U r E) = HahnSeries.C ((w (U r V)).coeff 0 ^ 2) := by
    let c : gradedSeries := ⟨HahnSeries.C ((U r V).val.coeff 0 ^ 2), C_graded (by
      have h := (U r V).2 0
      simpa using SetLike.pow_mem_graded 2 h)⟩
    have image {D' : Type} [CommRing D'] (a : PolynomialRing →+* D') :
        LaurentSeries.mapCoeffs a c.val = HahnSeries.C ((LaurentSeries.mapCoeffs a (U r V).val).coeff 0 ^ 2) :=
      (onCoeffs_C a _).trans (congrArg HahnSeries.C (map_pow a _ 2))
    have hr : raw (U r D * U r E) = raw c := by rw [map_mul, he]; exact (image f.toRingHom).symm
    have hp : v (U r D * U r E) = v c :=
      (composition _).symm.trans ((congrArg χs hr).trans (composition _))
    exact ((map_mul w _ _).symm.trans (trans _ _ hp)).trans (image β)
  refine ⟨fun r => w ∘ U r, cw, fun r => ⟨transfer_trace v w trans _ (rel r),
    det r .p .pinv .a (rawEq r).2.1, det r .q .qinv .b (rawEq r).2.2⟩, ?_⟩
  intro s u eq
  apply trans
  apply coefficients_injective
  funext i
  change (v (U s.1 (.squaredTrace s.2))).coeff (-i) = (v (U u.1 (.squaredTrace u.2))).coeff (-i)
  rw [← composition, ← composition]
  change χ (coefficients (raw (U s.1 (.squaredTrace s.2))) i) =
    χ (coefficients (raw (U u.1 (.squaredTrace u.2))) i)
  rw [cr, cr]
  exact ht s u eq i

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.Cubic

open Sweep TraceRigidity IsLocalRing MvPolynomial
open Incidence

/-- Hahn series having no terms of negative exponent in the parameter `w`. -/
def poleFree (A : Type) [CommRing A] : Subring (LaurentSeries A) where
  carrier := {x | ∀ i < (0 : ℤ), x.coeff i = 0}
  zero_mem' := fun _ _ => HahnSeries.coeff_zero
  one_mem' := fun i hi => by simp [HahnSeries.coeff_one, hi.ne]
  add_mem' := fun hx hy i hi => by
    rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]
  neg_mem' := fun hx i hi => by rw [HahnSeries.coeff_neg, hx i hi, neg_zero]
  mul_mem' := by
    intro x y hx hy i hi
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have e := (Finset.mem_antidiagonal.mp hj).2.2
    rcases lt_or_ge j.1 0 with h|h
    · rw [hx _ h, zero_mul]
    · rw [hy _ (by omega), mul_zero]

private theorem C_poleFree {A : Type} [CommRing A] (a : A) : HahnSeries.C a ∈ poleFree A :=
  fun i hi => by simp [HahnSeries.C, hi.ne]

private theorem coeff_zero_mul {A : Type} [CommRing A] {x y : LaurentSeries A}
    (hx : x ∈ poleFree A) (hy : y ∈ poleFree A) : (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have e := congrFun (coefficients_mul x y) 0
  simp only [coefficients, conv, neg_zero, zero_sub, neg_neg] at e
  rw [e, finsum_eq_single _ 0]
  · simp
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · rw [hy j h, mul_zero]
  · rw [hx (-j) (by omega), zero_mul]

private theorem mapped_page_poleFree {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B)
    (t : TraceVariable → LaurentSeries A) (pi qi : LaurentSeries A)
    (hrt : ∀ L, LaurentSeries.mapCoeffs ρ (t L) ∈ poleFree B)
    (hpi : LaurentSeries.mapCoeffs ρ pi ∈ poleFree B) (hqi : LaurentSeries.mapCoeffs ρ qi ∈
        poleFree B)
    (l : Coordinate) : LaurentSeries.mapCoeffs ρ (handlePage t pi qi l) ∈ poleFree B := by
  have two : (2 : LaurentSeries B) ∈ poleFree B := by
    rw [show (2 : LaurentSeries B) = 1 + 1 by norm_num]
    exact (poleFree B).add_mem (poleFree B).one_mem (poleFree B).one_mem
  cases l <;> simp only [handlePage, pow_two, map_sub, map_mul, map_ofNat] <;>
    repeat' first | exact hrt _ | exact hpi | exact hqi | exact two |
      apply (poleFree B).sub_mem | apply (poleFree B).mul_mem

theorem local_signals_poleFree {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    (ground : ℂ →+* A) (t : Sweep.Handle → TraceVariable → LaurentSeries A)
    (h : ∀ r, TraceEquations (t r) ∧
      t r .p * t r .pinv = HahnSeries.C ((t r .a).coeff 0 ^ 2) ∧
      t r .q * t r .qinv = HahnSeries.C ((t r .b).coeff 0 ^ 2))
    (ht : ∀ u v : BoundaryLoop, capIndex u = capIndex v → t u.1 (.squaredTrace u.2) =
        t v.1 (.squaredTrace v.2))
    (ha : ∀ r, IsUnit ((t r .a).coeff 0)) (hb : ∀ r, IsUnit ((t r .b).coeff 0))
    (hr : ∀ r L, LaurentSeries.mapCoeffs (residue A) (t r L) ∈ poleFree (ResidueField A))
    (hi : ∀ P : MvPolynomial Cap ℂ, P ≠ 0 →
      eval₂Hom ((residue A).comp ground)
        (fun z => residue A ((t (representative z).1 (.squaredTrace (representative z).2)).coeff 0)) P ≠ 0)
    (r : Sweep.Handle) (L : TraceVariable) : t r L ∈ poleFree A := by
  let ρ := residue A
  have inverse (x y : LaurentSeries A) (a : A) (ha : IsUnit a) (he : x * y = HahnSeries.C (a ^ 2))
      (hy : LaurentSeries.mapCoeffs ρ y ∈ poleFree (ResidueField A)) :
      ∃ z, x * z = 1 ∧ LaurentSeries.mapCoeffs ρ z ∈ poleFree (ResidueField A) := by
    obtain ⟨b, h⟩ := isUnit_iff_exists_inv.mp (ha.pow 2)
    refine ⟨y * HahnSeries.C b, ?_, ?_⟩
    · rw [← mul_assoc, he, ← map_mul, h, map_one]
    · rw [map_mul, onCoeffs_C]
      exact (poleFree _).mul_mem hy (C_poleFree _)
  choose pi hpi rpi using fun r => inverse _ _ _ (ha r) (h r).2.1 (hr r .pinv)
  choose qi hqi rqi using fun r => inverse _ _ _ (hb r) (h r).2.2 (hr r .qinv)
  let g : Triple (LaurentSeries A) := fun r => handlePage (t r) (pi r) (qi r)
  have law (r) : TraceData.TraceIdentities (g r) := handlePage_law (h r).1 (hpi _) (hqi _)
  have prod (u : BoundaryLoop) : tieProduct (g u.1) u.2 = t u.1 (.squaredTrace u.2) :=
    tieProduct_handlePage (h _).1 (hpi _) (hqi _) _
  have meet := meet_of_ties g fun u v e => (prod u).trans ((ht u v e).trans (prod v).symm)
  have reg (r l) : LaurentSeries.mapCoeffs ρ (g r l) ∈ poleFree (ResidueField A) :=
    mapped_page_poleFree ρ _ _ _ (hr r) (rpi r) (rqi r) l
  have tip (r l m) : ρ ((g r l).coeff 0) * ρ ((g r m).coeff 0) = ρ ((g r l * g r m).coeff 0) := by
    have e := (coeff_zero_mul (reg r l) (reg r m)).symm
    rwa [← map_mul] at e
  have val (u : BoundaryLoop) :
      ρ (tieProduct (Triple.constantTerms g u.1) u.2) =
        ρ ((t u.1 (.squaredTrace u.2)).coeff 0) := by
    rw [← prod]
    rcases u with ⟨r, l⟩
    cases l <;> simp only [tieProduct, Triple.constantTerms, map_mul, tip]
  have pin : (fun z => ρ (Triple.products (Triple.constantTerms g) z)) =
      fun z => ρ ((t (representative z).1 (.squaredTrace (representative z).2)).coeff 0) := by
    funext z
    have e := val (representative z)
    fin_cases z <;> exact e
  have four : Triple.IndependentMod ground (maximalIdeal A) (Triple.constantTerms g) := by
    intro P hP hm
    have e := (residue_eq_zero_iff _).2 hm
    change ρ (eval₂Hom ground (Triple.products (Triple.constantTerms g)) P) = 0 at e
    rw [map_eval₂Hom, pin] at e
    exact hi P hP e
  have poles (r l) : g r l ∈ poleFree A :=
    Triple.polar_coeff_zero_of_prime g ground (maximalIdeal A)
    law (Triple.MatchedThroughZero.of_matched meet) four (fun r l n hn => (residue_eq_zero_iff _).1 (reg r l n hn)) r l
  have invReg (P E I : LaurentSeries A) (c : A) (hP : P * I = 1)
      (hE : P * E = HahnSeries.C c) (hI : I ∈ poleFree A) : E ∈ poleFree A := by
    have eq : E = I * HahnSeries.C c := calc
      E = (P * I) * E := by rw [hP, one_mul]
      _ = I * (P * E) := by ring
      _ = _ := by rw [hE]
    rw [eq]
    exact (poleFree A).mul_mem hI (C_poleFree c)
  cases L with
  | squaredTrace l =>
    have e := prod (r, l)
    change tieProduct (g r) l = t r (.squaredTrace l) at e
    rw [← e]
    cases l <;> exact (poleFree A).mul_mem (poles r _) (poles r _)
  | a => exact poles r .x
  | b => exact poles r .y
  | c => exact poles r .z
  | d => exact poles r .comm
  | p => exact poles r .detX
  | q => exact poles r .detY
  | pinv => exact invReg _ _ _ _ (hpi r) (h r).2.1 (poles r .detXInv)
  | qinv => exact invReg _ _ _ _ (hqi r) (h r).2.2 (poles r .detYInv)

end Width.Cubic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width

open Sweep MvPolynomial TraceRigidity IsLocalRing
open Incidence

namespace Cubic

private theorem specialize_signals {R k A : Type} [CommRing R] [_root_.Algebra ℂ R]
    [Field k] [_root_.Algebra ℂ k] [CommRing A] [IsDomain A] [IsLocalRing A]
    (f : CoefficientMap R) (χ : R →ₐ[ℂ] k) (hc : SatisfiesFricke f)
    (ht : ∀ s u : BoundaryLoop, capIndex s = capIndex u → ∀ i, χ (f (tauX s i)) = χ (f (tauX u i)))
    (I : Ideal PolynomialRing) (hpos : PositiveIdeal ≤ I) (hd : Disjoint
        (I : Set PolynomialRing) denominators)
    (β : PolynomialRing →+* A) (ker : ∀ x, β x = 0 ↔ x ∈ homogeneousKernel (χ.comp f).toRingHom)
    (special : ∀ x, residue A (β x) = 0 ↔ x ∈ I)
    (r : Sweep.Handle) (L : TraceVariable) (i : ℤ) (hi : 0 < i) : χ (f (X (r, L, i))) = 0 := by
  let ρ := residue A
  have kills : homogeneousKernel (χ.comp f).toRingHom ≤ RingHom.ker β := by
    intro x hx
    exact (ker x).2 hx
  obtain ⟨t, coeff, eqs, tied⟩ := lift_series (A := A) f χ hc ht β kills
  have c0 (r L) : (t r L).coeff 0 = β (X (r,L,(0:ℤ))) := by simpa only [neg_zero] using coeff r L 0
  have survives {x : PolynomialRing} (hx : x ∈ denominators) : ρ (β x) ≠ 0 :=
    fun hz => Set.disjoint_left.mp hd ((special x).1 hz) hx
  have leader_survives : (ρ.comp β) leader ≠ 0 := survives ⟨1, 1, by simp, by simp⟩
  simp only [leader, map_prod, map_mul, Finset.prod_ne_zero_iff, Finset.mem_univ,
      true_implies] at leader_survives
  have unit (x : A) (h : ρ x ≠ 0) : IsUnit x := by
    by_contra hn
    exact h ((residue_eq_zero_iff x).2 hn)
  have units (r) : IsUnit ((t r .a).coeff 0) ∧ IsUnit ((t r .b).coeff 0) := by
    rw [c0, c0]
    have nz := mul_ne_zero_iff.mp (leader_survives r)
    exact ⟨unit _ nz.1, unit _ nz.2⟩
  have reg (r L) : LaurentSeries.mapCoeffs ρ (t r L) ∈ poleFree (ResidueField A) := by
    intro j hj
    have hc := coeff r L (-j)
    rw [neg_neg] at hc
    change ρ ((t r L).coeff j) = 0
    rw [hc, show ρ = residue A from rfl, special]
    exact hpos (Ideal.subset_span ⟨(r, L, -j), by change 0 < -j; omega, rfl⟩)
  let ground : ℂ →+* A := β.comp C
  let lift : MvPolynomial Cap ℂ →ₐ[ℂ] PolynomialRing :=
    (rename (fun u => tau u 0)).comp (rename representative)
  have evaluate : (ρ.comp β).comp lift.toRingHom = eval₂Hom (ρ.comp ground)
      (fun z => ρ ((t (representative z).1 (.squaredTrace (representative z).2)).coeff 0)) := by
    ext z
    · simp [lift, ground]
    · simp [lift, c0, tau]
  have pin (P : MvPolynomial Cap ℂ) (hP : P ≠ 0) :
      eval₂Hom (ρ.comp ground) (fun z =>
        ρ ((t (representative z).1 (.squaredTrace (representative z).2)).coeff 0)) P ≠ 0 := by
    rw [← evaluate]
    apply survives
    refine ⟨rename representative P, 0, ?_, by simp [lift]⟩
    simpa [rename_rename, show capIndex ∘ representative =
        id from funext capIndex_representative] using hP
  have regular := local_signals_poleFree ground t eqs tied (fun r => (units r).1)
    (fun r => (units r).2) reg pin r L
  have zero : β (X (r, L, i)) = 0 := (coeff r L i).symm.trans (regular (-i) (by omega))
  exact homogeneousKernel_le_ker (χ.comp f).toRingHom ((ker _).1 zero)

theorem all_signals {R k : Type} [CommRing R] [_root_.Algebra ℂ R] [Field k] [_root_.Algebra ℂ k]
    (f : CoefficientMap R) (χ : R →ₐ[ℂ] k) (hc : SatisfiesFricke f) (hw : InvertsDenominators f)
    (ht : ∀ s u : BoundaryLoop, capIndex s = capIndex u → ∀ i, χ (f (tauX s i)) = χ (f (tauX u i)))
    (r : Sweep.Handle) (L : TraceVariable) (i : ℤ) (hi : 0 < i) : χ (f (X (r, L, i))) = 0 := by
  let point := (χ.comp f).toRingHom
  let Q := homogeneousKernel point
  let : Q.IsPrime := homogeneousKernel_prime point
  obtain ⟨I, hI, hQI, hpos, hd⟩ := exists_pole_prime f χ hw
  let : I.IsPrime := hI
  let D := PolynomialRing ⧸ Q
  let : CommRing D := Ideal.Quotient.commRing Q
  let π : PolynomialRing →+* D := Ideal.Quotient.mk Q
  let J := I.map π
  let : J.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hQI
  let A := Localization.AtPrime J
  let : CommRing A := inferInstanceAs (CommRing (Localization.AtPrime J))
  let loc : D →+* A := algebraMap D A
  let β : PolynomialRing →+* A := loc.comp π
  have ker (x : PolynomialRing) : β x = 0 ↔ x ∈ Q := by
    change loc (π x) = 0 ↔ x ∈ Q
    rw [← map_zero loc, (FaithfulSMul.algebraMap_injective D A).eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have special (x : PolynomialRing) : residue A (β x) = 0 ↔ x ∈ I := by
    rw [residue_eq_zero_iff]
    change loc (π x) ∈ maximalIdeal A ↔ x ∈ I
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A J, ← Ideal.mem_comap,
        Ideal.comap_map_mk hQI]
  exact specialize_signals (A := A) f χ hc ht I hpos hd β ker special r L i hi

end Cubic

theorem matched_cubic_pole_free : PositiveModeVanishing := by
  intro R k _ _ _ _ f χ hc hw ht s i hi
  exact Cubic.all_signals f χ hc hw ht s.1 (.squaredTrace s.2) i hi

end Width

end

end OAI.Geometry.ExoticSphere
