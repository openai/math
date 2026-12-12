module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import all OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
public import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import all OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreMarkings

/-!
# The Legendre differential equation, determinant and period column
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter _root_.Topology OAI.NumberTheory.Transcendence.IteratedPeriods Legendre
open scoped Matrix.Norms.Operator ComplexConjugate

lemma der_branch (sol : LocalSolutions) (p : ComparisonMatrices) (B : ComparisonBranch) (z) (hz : z ∈ B.dom) :
    HasDerivAt (fun t => (B.comparisonMatrix t)⁻¹) ((B.comparisonMatrix z)⁻¹ * connectionAt z) z := by
  have hor : HorizontalAt B.comparisonMatrix z := by
    obtain ⟨B', hz', h⟩ := exists_horizontalBranch sol p (B.good hz)
    obtain ⟨_, e⟩ := Legendre.eventually_comparison_eq_mul p B' B hz' hz
    exact horizontalAt_of_eventually_eq_mul h e
  have d : HasDerivAt B.comparisonMatrix (-connectionAt z * B.comparisonMatrix z) z := by
    rw [neg_mul, deriv_iff]
    exact hor
  simpa only [mul_neg, neg_neg] using
    deriv_inv (isUnit_iff_ne_zero.mpr (B.comparison z hz).det) d

lemma ode_eq (t : ℂ) (n : t ≠ 0) (m : t^2 ≠ 1) :
    ode t = (2*t) • connectionAt (t^2) := by
  have := sub_ne_zero.mpr m
  rw [connectionAt_eq, ode, num]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable {X : Panel 2 (line E).H Ix}

lemma BettiBranches.der (sol : LocalSolutions) (p : ComparisonMatrices) (h : BettiBranches X)
    {a : ℂ → (line E).H.Mark} {z v : ℂ} (c : ContinuousAt a z)
    (d : HasDerivAt (coord ∘ a) v z) :
    HasDerivAt (fun w => (X.P (a w)).val)
      ((X.P (a z)).val * (v • ode (coord (a z)))) z := by
  obtain ⟨B,b,h⟩ := h (a z)
  have e : ∀ᶠ w in 𝓝 z, (X.P (a w)).val = (B.comparisonMatrix (coord (a w) ^ 2))⁻¹ := by
    filter_upwards [c.eventually h] with w hw
    rw [← hw, ← Matrix.coe_units_inv, inv_inv]
  have f : HasDerivAt (fun w => coord (a w) ^ 2) (v * (2 * coord (a z))) z := by
    rw [mul_comm]
    simpa using d.fun_pow 2
  rw [ode_eq _ (good _).1 (good _).2, e.self_of_nhds, smul_smul, Matrix.mul_smul]
  have u := (der_branch sol p B _ b).scomp_of_eq z f rfl
  exact u.congr_of_eventuallyEq e

lemma BettiBranches.comp (h : BettiBranches X) (s) : IsComparisonMatrix (coord s ^ 2) (((X.P s)⁻¹).val) := by
  obtain ⟨B,b,h⟩ := h s
  rw [h.self_of_nhds]
  exact B.comparison _ b

lemma table_test {z T} (h : IsPeriodTable z T) : test Tᵀ ≠ 0 := by
  obtain ⟨L,η,-,-,-,rfl⟩ := h
  change (conj L.ω₁ * L.ω₂).im ≠ 0
  have : Complex.basisOneI.det L.basis = (conj L.ω₁ * L.ω₂).im := by
    simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]
    ring
  rw [← this]
  exact (Complex.basisOneI.isUnit_det L.basis).ne_zero

lemma turn_test (m : Legendre.RationalMarkingChange) (P : Sq) :
    test (markingChangeMatrix m * P) = m.val.det * test P := by
  simp [test, markingChangeMatrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma orient (sol : LocalSolutions) (p : ComparisonMatrices) {z : ℂ} {P : GL Ix ℂ}
    (h : IsComparisonMatrix z (P⁻¹).val) : test P.val ≠ 0 := by
  obtain ⟨T,ht⟩ := sol z h.choose
  have t := ht.self_of_nhds.1
  have tc := p.table h.choose t
  obtain ⟨m,e⟩ := p.transitive tc h
  rw [transpose_nonsing_inv] at e tc
  have u : IsUnit ((T z)ᵀ).det := by
    simpa [det_nonsing_inv, isUnit_iff_ne_zero] using tc.det
  have : (T z)ᵀ = markingChangeMatrix m * P.val := by
    calc
      _ = (T z)ᵀ * ((P⁻¹).val * P.val) := by rw [Units.inv_mul, mul_one]
      _ = _ := by rw [e, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ u, one_mul]
  exact fun n => table_test t (by rw [this, turn_test, n, mul_zero])

lemma BettiBranches.det (infra : PeriodRecovery) (h : BettiBranches X) (hs : X.Sound) (s t) :
    (X.P s).val.det = (X.P t).val.det := by
  let d s := ((X.P s)⁻¹).val.det
  have c : Continuous d := (Units.continuous_val.comp hs.cont.inv).matrix_det
  have sub : Set.range d ⊆ Set.range (fun q : ℚ => q * tatePeriod⁻¹) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨q,hq⟩ := infra.det (h.comp s)
    exact ⟨q,hq.symm⟩
  have ss := (Set.countable_range _).isTotallyDisconnected _ sub (isPreconnected_range c)
  have eq := ss (Set.mem_range_self s) (Set.mem_range_self t)
  simpa [d, Matrix.coe_units_inv, det_nonsing_inv] using eq

open GeometricFamilies Cell in
public theorem exists_legendreSystem
    [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation] [Frames.PeriodBC] [HBFinite]
    (cal : Geometry.CalibrationDictionary) (infra : PeriodRecovery) (sol : LocalSolutions)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ X : Panel 2 (line E).H Ix, IsLegendre X := by
  have p := cal.markings.pointwise
  obtain ⟨X,s,i,b,h⟩ := has_panel cal E
  exact ⟨X,s,i,b,h.det infra s,fun t => orient sol p (h.comp t), h.der sol p⟩

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
