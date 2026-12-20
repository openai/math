module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.RingTheory.AdditivePolynomial
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Coefficientwise reduction of polynomials

For a polynomial with integral coefficients, reduction commutes with evaluation
at integral points and with composition of integral polynomials. It preserves
the degree when the leading coefficient is a unit. Every polynomial over the
residue ring lifts to an integral polynomial with exactly the same support.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.Reduction

open OAI.RingTheory Polynomial
open BoundedSeries (ofPolynomial reduceCoeff)

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- Reduction of polynomials, using `residue` coefficientwise. -/
def residuePolynomial (f : Polynomial R) : Polynomial (ResidueRing R) :=
  f.sum fun n a => monomial n (residue a)

@[simp] theorem coeff_residuePolynomial (f : Polynomial R) (n) :
    (residuePolynomial f).coeff n = residue (f.coeff n) := by
  rw [residuePolynomial, coeff_sum]
  simp only [coeff_monomial, Polynomial.sum_def, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [mem_support_iff] at h
    rw [not_ne_iff.mp h, residue_zero]

theorem support_residuePolynomial_subset (f : Polynomial R) : (residuePolynomial f).support ⊆ f.support := by
  intro i hi
  rw [mem_support_iff, coeff_residuePolynomial] at hi
  exact mem_support_iff.mpr fun h => hi (by rw [h, residue_zero])

theorem isAdditivePolynomial_residuePolynomial {p : ℕ} {f : Polynomial R}
    (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (residuePolynomial f) :=
  fun i hi => hf i (mem_support_iff.mp (support_residuePolynomial_subset f (mem_support_iff.mpr hi)))

theorem natDegree_residuePolynomial_le (f : Polynomial R) :
    (residuePolynomial f).natDegree ≤ f.natDegree :=
  natDegree_le_natDegree (degree_mono (support_residuePolynomial_subset f))

variable {f g : Polynomial R}

theorem natDegree_residuePolynomial (hf : ‖f.leadingCoeff‖ = 1) :
    (residuePolynomial f).natDegree = f.natDegree :=
  le_antisymm (natDegree_residuePolynomial_le f)
    (le_natDegree_of_ne_zero (by rw [coeff_residuePolynomial]; exact residue_ne_zero.mpr hf))

theorem reduceCoeff_ofPolynomial (hf : ‖ofPolynomial f‖ ≤ 1) :
    reduceCoeff (ofPolynomial f) = residuePolynomial f := by
  ext
  rw [BoundedSeries.coeff_reduceCoeff hf, BoundedSeries.coeff_ofPolynomial, coeff_coe, coeff_residuePolynomial]

@[simp] theorem residuePolynomial_X : residuePolynomial (X : Polynomial R) = X := by
  ext
  rw [coeff_residuePolynomial, coeff_X, coeff_X]
  split <;> simp

omit [NormOneLeOne R] in
theorem norm_ofPolynomial_le_iff (c : ℝ) :
    ‖ofPolynomial f‖ ≤ c ↔ ∀ i, ‖f.coeff i‖ ≤ c := by
  simp only [BoundedSeries.norm_le_iff, BoundedSeries.coeff_ofPolynomial]

theorem residuePolynomial_map (φ : R →+*₁ S) (hf : ‖ofPolynomial f‖ ≤ 1) :
    residuePolynomial (f.map φ.toRingHom) = (residuePolynomial f).map (ResidueRing.map φ) := by
  ext i
  rw [coeff_residuePolynomial, coeff_map, coeff_map, coeff_residuePolynomial]
  exact residue_map φ ((norm_ofPolynomial_le_iff _).mp hf i)

theorem ofPolynomial_ball_iff :
    ‖ofPolynomial f‖ ≤ 1 ↔ ∃ f' : Polynomial (UnitBall R), f'.map UnitBall.coe = f := by
  rw [norm_ofPolynomial_le_iff]
  refine ⟨fun h => ?_, ?_⟩
  · exact (mem_map_range UnitBall.coe).mpr (fun n => ⟨⟨_,h n⟩,rfl⟩)
  · rintro ⟨f',rfl⟩ i
    rw [coeff_map]
    exact UnitBall.norm_le _

theorem residuePolynomial_ball (f : Polynomial (UnitBall R)) :
    residuePolynomial (f.map UnitBall.coe) = f.map ResidueRing.mk := by
  ext
  rw [coeff_residuePolynomial, coeff_map, coeff_map]
  exact residue_coe _

theorem residue_eval (hf : ‖ofPolynomial f‖ ≤ 1) {x : R} (hx : ‖x‖ ≤ 1) :
    residue (f.eval x) = (residuePolynomial f).eval (residue x) := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  have xb : ∃ a : UnitBall R, UnitBall.coe a = x := ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨a,rfl⟩ := xb
  rw [eval_map_apply, residuePolynomial_ball, UnitBall.coe_apply, UnitBall.coe_apply, residue_coe, residue_coe,
      eval_map_apply]

theorem norm_eval_le_one (hf : ‖ofPolynomial f‖ ≤ 1) {x : R} (hx : ‖x‖ ≤ 1) :
    ‖f.eval x‖ ≤ 1 := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  change ‖(f.map UnitBall.coe).eval (UnitBall.coe ⟨x,hx⟩)‖ ≤ 1
  rw [eval_map_apply]
  exact UnitBall.norm_le _

theorem residue_eval₂ (φ : R →+*₁ S) (hf : ‖ofPolynomial f‖ ≤ 1) {x : S} (hx : ‖x‖ ≤ 1) :
    residue (f.eval₂ φ.toRingHom x) = (residuePolynomial f).eval₂ (ResidueRing.map φ) (residue x) := by
  have hm : ‖ofPolynomial (f.map φ.toRingHom)‖ ≤ 1 := by
    rw [← BoundedSeries.map_ofPolynomial]
    exact ((BoundedSeries.map φ).norm_le _).trans hf
  rw [← eval_map, residue_eval hm hx, residuePolynomial_map φ hf, eval_map]

theorem norm_ofPolynomial_comp_le_one (hf : ‖ofPolynomial f‖ ≤ 1) (hg : ‖ofPolynomial g‖ ≤ 1) :
    ‖ofPolynomial (f.comp g)‖ ≤ 1 := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  obtain ⟨g,rfl⟩ := ofPolynomial_ball_iff.mp hg
  exact ofPolynomial_ball_iff.mpr ⟨_, Polynomial.map_comp ..⟩

theorem residuePolynomial_comp (hf : ‖ofPolynomial f‖ ≤ 1) (hg : ‖ofPolynomial g‖ ≤ 1) :
    residuePolynomial (f.comp g) = (residuePolynomial f).comp (residuePolynomial g) := by
  obtain ⟨f,rfl⟩ := ofPolynomial_ball_iff.mp hf
  obtain ⟨g,rfl⟩ := ofPolynomial_ball_iff.mp hg
  rw [← Polynomial.map_comp, residuePolynomial_ball, residuePolynomial_ball, residuePolynomial_ball, Polynomial.map_comp]

/-- Lift a residue polynomial to an integral polynomial with the same support. -/
theorem exists_residuePolynomial (g : Polynomial (ResidueRing R)) :
    ∃ f, ‖ofPolynomial f‖ ≤ 1 ∧ residuePolynomial f = g ∧ f.support = g.support := by
  obtain ⟨f,hf,he,hs⟩ := BoundedSeries.exists_reduceCoeff_support (g : PowerSeries (ResidueRing R))
  have hp : BoundedSeries.IsPolynomial f :=
    BoundedSeries.isPolynomial_iff_coeff.mpr ⟨g.natDegree+1, fun i hi => hs i (by
      rw [coeff_coe]; exact coeff_eq_zero_of_natDegree_lt hi)⟩
  obtain ⟨f,rfl⟩ := hp
  rw [reduceCoeff_ofPolynomial hf] at he
  have h := Polynomial.coe_injective _ he
  subst g
  refine ⟨f,hf,rfl,Finset.Subset.antisymm ?_ (support_residuePolynomial_subset f)⟩
  intro i hi
  simp only [coeff_coe, BoundedSeries.coeff_ofPolynomial] at hs
  exact mem_support_iff.mpr (mt (hs i) (mem_support_iff.mp hi))

end OAI.Analysis.Nonarchimedean.Reduction
