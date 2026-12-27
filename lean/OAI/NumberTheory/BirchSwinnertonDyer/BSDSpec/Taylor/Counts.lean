module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Records
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticCounts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Node

/-!
# Comparison with counts on a Weierstrass equation
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

set_option maxHeartbeats 35000
open Polynomial Elliptic BSD.Common Cubic BSD.Comparator.Elliptic
open WeierstrassCurve

private theorem degree (A : EC ℚ) (p : Nat.Primes) :
    (inflate p (A.euler (BSD.ratPlace p))).natDegree = A.degree p := by
  rw [inflate,← A.map_eulerPoly, natDegree_map_eq_of_injective]
  · rcases h : A.degree p with _|_|n
    · simp [EC.eulerPoly, EC.detCoeff,h,A.ap_of_zero h]
    · apply natDegree_eq_of_le_of_coeff_ne_zero
      · simp [EC.eulerPoly,EC.detCoeff,h]
        compute_degree!
      · rcases A.ap_of_one h with e|e <;> simp [EC.eulerPoly,EC.detCoeff,h,e,coeff_one]
    · have : n = 0 := by have := A.degree_le p; omega
      subst n
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · unfold EC.eulerPoly
        compute_degree!
      · simp only [EC.eulerPoly, coeff_add,coeff_sub,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
        simp [EC.detCoeff,h,p.prop.ne_zero]
  · exact FaithfulSMul.algebraMap_injective _ _

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
variable (m : Minimal E) (W : WeierstrassCurve ℤ) (w : W.baseChange ℚ = E)
include m w

theorem degree_pointPolynomial (p : Nat.Primes) :
    (pointPolynomial W p).natDegree = (ec E).degree p := by
  rw [point_inflate E (ec E).toAV (.refl _) p W w m]
  exact degree (ec E) p

theorem trace_poly :
    (fun p => (ec E).page.traceFromCount p (Page.count W p)) = (ec E).ap := by
  funext p
  have e := point_inflate E (ec E).toAV (.refl _) p W w m
  rw [inflate, ← (ec E).map_eulerPoly] at e
  have c1 := congrArg (·.coeff 1) e
  have c2 := congrArg (·.coeff 2) e
  simp only [pointPolynomial] at c1 c2
  rw [Page.traceFromCount,Page.count,EC.page_N]
  split_ifs at c1 c2 ⊢ with hd _ _ <;>
    simp only [EC.eulerPoly, coeff_map,coeff_add,coeff_sub,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow] at c1 c2 <;>
    simp [EC.detCoeff_eq,hd,p.prop.ne_zero,eq_comm (a := (0:ℂ))] at c1 c2
  all_goals
    apply_fun (fun x : ℤ => (x : ℂ))
    · push_cast
      linear_combination -c1
    · exact Int.cast_injective

omit m w
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private theorem trivial_factor {R K : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve K)
    (h : A.HasAdditiveReduction R) : FromReduction R A 1 := by
  let V := A.integralModel R
  have v : V.baseChange K = A := A.baseChange_integralModel_eq R
  refine ⟨V,1,by rw [one_smul,v],by rw [v]; infer_instance,?_⟩
  have z (x : R) (hx : valuation K (maximalIdeal R) (algebraMap R K x) < 1) :
      IsLocalRing.residue R x = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((valuation_lt_one_iff_mem _ _).mp hx)
  let U := V.map (IsLocalRing.residue R)
  have d : U.Δ = 0 := by
    rw [map_Δ]
    apply z
    rw [integralModel_Δ_eq]
    exact h.badReduction
  have c : U.c₄ = 0 := by
    rw [map_c₄]
    apply z
    rw [integralModel_c₄_eq]
    exact h.additiveReduction
  obtain ⟨x,y,n⟩ := Singular.exists_of_bad d
  have e := n.card_points
  rw [n.card_additive c] at e
  change 1 = count U
  simp [count,d,Nat.add_right_cancel e]

theorem additive (p : Nat.Primes)
    (h : (E.baseChange ℚ_[p]).HasAdditiveReduction ℤ_[p]) :
    p.val ^ 2 ∣ (ec E).conductor := by
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  have hz : (ec E).degree p = 0 := by
    rw [← degree,← count_inflate E (ec E).toAV (.refl _) p (trivial_factor _ h)]
    simp
  apply (p.prop.pow_dvd_iff_le_factorization (ec E).conductor_pos.ne').mpr
  rw [← Nat.cast_le (α := ℝ),EC.factorization_conductor,EC.conductorExp_eq,hz]
  push_cast
  linarith [(ec E).swan_nonneg p]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
