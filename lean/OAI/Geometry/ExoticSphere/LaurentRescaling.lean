import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic

/-!
Coefficient maps and rescaling act on Laurent series. A common rescaling makes a polar coefficient a
unit in the valuation ring.
-/

namespace OAI.Geometry.ExoticSphere

open HahnSeries Function
noncomputable section
namespace TraceRigidity

abbrev LaurentSeries (R : Type*) [Zero R] := HahnSeries ℤ R

namespace LaurentSeries
variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def mapCoeffs (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_zero' := HahnSeries.map_zero { toFun := f, map_zero' := f.map_zero }
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp] lemma coeff_map (f : R →+* S) (x : LaurentSeries R) (i : ℤ) :
    (mapCoeffs f x).coeff i = f (x.coeff i) := rfl

lemma injective_mapCoeffs (f : R →+* S) (hf : Injective f) : Injective (mapCoeffs f) := by
  intro x y e; ext i; apply hf; exact congrArg (fun x : LaurentSeries S => x.coeff i) e

private def scaled (a : K) (x : LaurentSeries K) : LaurentSeries K := {
  coeff := fun i => a^i * x.coeff i
  isPWO_support' := x.isPWO_support.mono (fun i hi => by simpa [HahnSeries.support] using (right_ne_zero_of_mul hi : x.coeff i ≠ 0)) }

private lemma scaled_support (a : K) (ha : a ≠ 0) (x : LaurentSeries K) :
    (scaled a x).support = x.support := by
  ext n; simp [scaled, HahnSeries.mem_support, zpow_ne_zero _ ha]

def scale (a : K) (ha : a ≠ 0) : LaurentSeries K →+* LaurentSeries K where
  toFun := scaled a
  map_zero' := by ext n; change a^n*(0:LaurentSeries K).coeff n=_; simp
  map_one' := by
    classical
    ext n; change a^n*(1 : LaurentSeries K).coeff n = _
    rcases eq_or_ne n 0 with rfl|e <;> simp_all
  map_add' u v := by ext n; simp [scaled,HahnSeries.coeff_add',mul_add]
  map_mul' u v := by
    classical
    ext n; change a^n*(u*v).coeff n = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr
    · ext j
      simp only [Finset.mem_antidiagonal, scaled_support a ha]
    intro b hb; rw [Finset.mem_antidiagonal] at hb
    change _ = a^b.1*u.coeff b.1*(a^b.2*v.coeff b.2)
    rw [← hb.2.2, zpow_add₀ ha]; ring

@[simp] lemma scale_coeff (x : LaurentSeries K) (a : K) (e : a ≠ 0) (i : ℤ) :
    (scale a e x).coeff i = a^i*x.coeff i := rfl

/-- View residual series as polynomials in w⁻¹. -/
def invert : Polynomial R →+* LaurentSeries R := Polynomial.eval₂RingHom C (single (-1) 1)

lemma invert_monomial (n : ℕ) (x : R) : invert (Polynomial.monomial n x) = single (-(n : ℤ)) x := by
  rw [invert, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, single_pow]
  simp [HahnSeries.C, HahnSeries.single_mul_single]

@[simp] lemma invert_coeff (p : Polynomial R) (n : ℕ) :
    (invert p).coeff (-(n : ℤ)) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add u v hu hv => rw [map_add,HahnSeries.coeff_add',Pi.add_apply,hu,hv,Polynomial.coeff_add]
  | monomial m x =>
    rw [invert_monomial, coeff_single, Polynomial.coeff_monomial]; split <;> split <;> try rfl
    all_goals omega

@[simp] lemma coeff_invert_of_pos (p : Polynomial R) {i : ℤ} (hi : 0 < i) :
    (invert p).coeff i = 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add u v hu hv => simp [HahnSeries.coeff_add',hu,hv]
  | monomial m x => rw [invert_monomial,coeff_single, ite_eq_right (by omega)]

lemma invert_inj : Injective (invert (R := R)) := by
  intro x y e; ext n; rw [←invert_coeff, ←invert_coeff, e]

lemma exists_inverse_polynomial (x : LaurentSeries R) (e : ∀ i > 0, x.coeff i = 0) :
    ∃ p, x = invert p := by
  classical
  let p : Polynomial R :=
    ∑ i ∈ Finset.range ((-x.order).toNat+1), Polynomial.monomial i (x.coeff (-(i : ℤ)))
  refine ⟨p, ?_⟩; ext i
  rcases lt_or_ge 0 i with h|h
  · rw [coeff_invert_of_pos _ h, e _ h]
  let n := (-i).toNat
  have hi : i=-(n:ℤ) := by omega
  rw [hi, invert_coeff]; dsimp only [p]; rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < (-x.order).toNat+1
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · simp
    intro b hb e; rw [Polynomial.coeff_monomial, ite_eq_right e]
  rw [coeff_eq_zero_of_lt_order (by omega), Finset.sum_eq_zero]
  intro b hb; rw [Polynomial.coeff_monomial, ite_eq_right (by have := Finset.mem_range.mp hb; omega)]

def restrictCoeffs (A : Subring K) (x : LaurentSeries K) (e : ∀ j, x.coeff j ∈ A) :
    LaurentSeries A where
  coeff i := ⟨x.coeff i, e i⟩
  isPWO_support' := x.isPWO_support.mono (fun i h => show x.coeff i ≠ 0 from fun hh => h (Subtype.ext hh))

lemma map_restrictCoeffs (A : Subring K) (x : LaurentSeries K) (e : ∀ j, x.coeff j ∈ A) :
    mapCoeffs A.subtype (restrictCoeffs A x e) = x := by
  ext; rfl

end LaurentSeries
end TraceRigidity

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function HahnSeries IsLocalRing
namespace TraceRigidity
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

def HasPolarTerm (t : ι→LaurentSeries K) (i : ι) (n : ℤ) := n < 0 ∧ (t i).coeff n ≠ 0

open Classical in
private def polarIndices (t : ι → LaurentSeries K) := (Finset.univ : Finset ι).biUnion fun i =>
  {(i : ι)} ×ˢ (Finset.Ico (t i).order (0 : ℤ))

variable [IsAlgClosed K]

theorem exists_rescaling_with_unit_pole (A : ValuationSubring K) (t : ι → LaurentSeries K)
    (h : ∀ i j, (t i).coeff j ∈ A)
    (p : ∀ i j, j < 0 → (⟨(t i).coeff j, h i j⟩ : A) ∈ maximalIdeal A)
    (w : ∃ i n, HasPolarTerm t i n) :
    ∃ a : K, ∃ ha : a ≠ 0, A.valuation a < 1 ∧
      (∀ i n, (LaurentSeries.scale a ha (t i)).coeff n ∈ A) ∧
      (∃ i n, n < 0 ∧ (LaurentSeries.scale a ha (t i)).coeff n = 1) := by
  classical
  choose r hr using fun (i : ι) (n : ℕ) => IsAlgClosed.exists_pow_nat_eq ((t i).coeff (-((n+1 : ℕ) : ℤ))) (n := n+1) (by omega)
  let s (x : ι × ℤ) : K := r x.1 ((-x.2).toNat-1)
  have hs (i : ι) (j : ℤ) (e : j < 0) : (s (i, j)) ^ ((-j).toNat) = (t i).coeff j := by
    have hv := hr i ((-j).toNat-1)
    rw [Nat.sub_add_cancel (by omega), show -(((-j).toNat : ℕ) : ℤ) = j by omega] at hv
    exact hv
  let C : Finset (ι × ℤ) := (polarIndices t).filter (fun x => HasPolarTerm t x.1 x.2)
  have eC (i : ι) (j : ℤ) : (i, j) ∈ C ↔ HasPolarTerm t i j := by
    refine ⟨fun e => (Finset.mem_filter.mp e).2, fun t' => Finset.mem_filter.mpr ⟨?_, t'⟩⟩
    unfold polarIndices
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
          Finset.mem_Ico.mpr ⟨order_le_of_coeff_ne_zero t'.2, t'.1⟩⟩⟩
  obtain ⟨u, n, hz⟩ := w
  obtain ⟨⟨v, d⟩, hmax, eq⟩ :=
    Finset.exists_max_image C (fun z => A.valuation (s z)) ⟨(u, n), (eC u n).mpr hz⟩
  let a := s (v, d)
  obtain ⟨b, c⟩ := (eC v d).mp hmax
  have hh := hs v d b
  change a ^ _ = _ at hh
  have hn : (-d).toNat ≠ 0 := by omega
  have ne : a ≠ 0 := by rintro ha; rw [ha,zero_pow hn] at hh; exact c hh.symm
  have hin : A.valuation a < 1 := by
    apply lt_of_pow_lt_pow_left₀ ((-d).toNat) (by simp)
    rw [← map_pow, hh, one_pow]
    exact (A.valuation_lt_one_iff _).mp (p v d b)
  refine ⟨a, ne, hin, ?_, v, d, b, ?_⟩
  · intro i j; rw [LaurentSeries.scale_coeff]
    rcases lt_or_ge j 0 with hneg | hpos
    · let m := (-j).toNat
      let l := s (i, j)
      have ev := hs i j hneg
      by_cases hj : (t i).coeff j = 0
      · rw [hj, mul_zero]; exact A.zero_mem
      apply (A.valuation_le_one_iff _).mp
      have e : A.valuation l ≤ A.valuation a := eq _ ((eC i j).mpr ⟨hneg, hj⟩)
      have eu : 0 < A.valuation a := by
        exact zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr ne)
      have bv : A.valuation (a⁻¹*l) ≤ 1 := by
        rw [map_mul, map_inv₀]
        grw [e]; rw [inv_mul_cancel₀ eu.ne']
      rw [← ev, show a^j =
          (a⁻¹)^m by rw [show j=-((m : ℕ) : ℤ) from (by omega), zpow_neg, zpow_natCast, inv_pow]]
      change A.valuation (a⁻¹^m*l^m) ≤ 1; rw [←mul_pow, map_pow]
      exact pow_le_one₀ (by simp) bv
    · rw [show j = ((j.toNat : ℕ) : ℤ) by omega, zpow_natCast]
      exact A.mul_mem _ _ (A.pow_mem ((A.valuation_le_one_iff _).mp hin.le) _) (h _ _)
  rw [LaurentSeries.scale_coeff, ← hh, show d=-(((-d).toNat : ℕ) : ℤ) from (by omega), zpow_neg,
      zpow_natCast]

  rw [show (- (- (↑(-d).toNat : ℤ))).toNat = (-d).toNat from (by omega)]; exact inv_mul_cancel₀ (pow_ne_zero _ ne)

end
end TraceRigidity

end OAI.Geometry.ExoticSphere
