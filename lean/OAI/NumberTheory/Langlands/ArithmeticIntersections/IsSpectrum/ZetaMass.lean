module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Meromorphic.Order
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ModeEuler
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.ExplicitResidue
import OAI.NumberTheory.Langlands.Dirichlet.Dirichlet
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-! Scalar atomic identification, including multiplicities (`eq:packet-F9-scalar`).
By explicit recurrence and meromorphic residue readout,
rather than direct contour shift. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Complex Filter
open scoped Real Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G]

public theorem IsSpectrum.zeta_mass {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
    (hs : IsSpectrum S h) (t : ℝ) :
    ∃ n : ℕ, meromorphicOrderAt riemannZeta (1/2 + I*t) = (n : ℤ) ∧
      modeMeasure S h 1 {t} = ENNReal.ofReal (2 * π) * n := by
  have := Explicit.uniqueness
  have := EulerData.residueTheory
  let χ : DirichletCharacter ℂ 1 := 1
  have hp : χ.IsPrimitive := DirichletCharacter.conductor_one
  let c := (Dirichlet.data χ).completed
  let s := 1/2 + I*t
  obtain ⟨_,_,he⟩ := Dirichlet.fe hp
  have e : (c.ord s : ℝ) = (modeZ S h 1).real {t} := by
    have hc := Dirichlet.continuation hp
    refine hs.mode_mass_order hc he (hs.mode_euler hc he (Dirichlet.tempered χ)
      (T := ∅) (hasSum_fintype _).summable ?_) t
    refine .of_forall fun p _ _ ↦ ?_
    have := hs.prob p
    have ov (u : FinPlace ℚ) (n) : primeBelow (u,n) = (u.p,n) :=
      Prod.ext rfl (Subtype.ext (by simp [primeBelow]; rfl))
    have h : powersOver ℚ (p,1) = {(FinPlace.ratEquiv.symm p,1)} := by
      ext ⟨_,_⟩
      simp [ov, Equiv.eq_symm_apply]
    simp [EulerData.explicit, rationalCoeffs,h,EulerData.coeff, Dirichlet.data,
      show (p.val : ZMod 1) = 1 from Subsingleton.elim ..]
  have hc : 0 ≤ c.ord s := by
    exact_mod_cast show 0 ≤ (c.ord s : ℝ) by rw [e]; exact measureReal_nonneg
  refine ⟨(c.ord s).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hc, ← MerUnits.meromorphicOrderAt_eq]
    have a : s ≠ 0 := by simp [s]; intro h; have := congrArg re h; norm_num at this
    have b : s ≠ 1 := by simp [s]; intro h; have := congrArg re h; norm_num at this
    have cg : riemannZeta =ᶠ[𝓝[≠] s] (fun z => c z * (Gammaℝ z)⁻¹) := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [eventually_ne_nhds a, eventually_ne_nhds b] with z h k
      rw [riemannZeta_def_of_ne_zero h, Dirichlet.completed hp h k,
        DirichletCharacter.completedLFunction_modOne_eq]
      simp [div_eq_mul_inv]
    have g := differentiable_Gammaℝ_inv.analyticAt s
    refine (meromorphicOrderAt_congr cg).trans
      ((meromorphicOrderAt_mul (c.meromorphic s) g.meromorphicAt).trans ?_)
    rw [g.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr, add_zero]
    exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num [s]))
  · have := (hs.modeZ_bound 1).growth.isLocallyFiniteMeasure
    have m : modeZ S h 1 {t} = ((c.ord s).toNat : ENNReal) := by
      refine (ENNReal.toReal_eq_toReal_iff' measure_singleton_lt_top.ne (by simp)).mp ?_
      simp [← measureReal_def,e.symm]
      exact_mod_cast (Int.toNat_of_nonneg hc).symm
    rw [← m, modeZ, Measure.smul_apply]
    rw [UDual.dim_one, Nat.cast_one, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * π),
      one_div, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
