module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Package
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Gauges
import OAI.NumberTheory.Langlands.PlacePt.ContactMeasurable
import OAI.NumberTheory.Langlands.CylExtend

/-!
# Clarifications to the Results statements

Generic lemmas on integral interpretations and homogeneity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
open _root_.MeasureTheory TimeGroup CompactlySupported Schatten FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped NNReal ENNReal

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
theorem cycle_homog {D A : Type}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
    {H : Harmonic K} {n : ℕ}
    (d : D →ₗ[ℂ] ℂ) {c : A →ₗ[ℂ] (H.R 2)}
    (hc : ∀ b, (H.R 2).gr.Homog 2 (c b)) (f : Profiles D A n) :
    (H.R n).gr.Homog 2 (cycle d c f) := by
  rw [← Profiles.decomp f, map_add, map_sum, map_sum]
  simp_rw [cycle_vertex, cycle_edge]
  apply CGrade.Homog.add
  · rw [← CGrade.mem_piece]
    exact Submodule.sum_mem _ (fun i _ => (H.homog_e i).smul _)
  · rw [← CGrade.mem_piece]
    exact Submodule.sum_mem _ (fun _ _ => (H.pullR _).homog (hc _))

open Nuc

theorem measurable_energy_inner {F : TimeGroup K → ℝ≥0∞} (h : Measurable F) :
    Measurable (fun x : PlacePt K => ∫⁻ z in Energy.near K, F z ∂x.symContact) := by
  have hn : MeasurableSet (Energy.near K) := by
    unfold Energy.near Energy.x; measurability
  have m : Measurable (fun z : TimeGroup K => ENNReal.ofReal (Real.exp (-z.1.toAdd / 2))) := by fun_prop
  simp_rw [← lintegral_indicator hn, PlacePt.symContact, unlambda,
    lintegral_withDensity_eq_lintegral_mul _ m (h.indicator hn)]
  exact PlacePt.measurable_lintegral_contact ((m.mul (h.indicator hn)).comp measurable_snd)

theorem weight_integrand (ρ : UDual K) (t : ℝ) :
    (∀ z, 0 ≤ 1 - (char ρ t z).re) ∧
    Measurable (fun z => 1 - (char ρ t z).re) ∧
    Measurable (fun x : PlacePt K =>
      ∫⁻ z in Energy.near K, ENNReal.ofReal (1 - (char ρ t z).re) ∂x.symContact) := by
  have C : Continuous (char ρ t) := by
    simp_rw [show char ρ t = _ from funext (char_eq ρ t)]
    unfold Energy.cis Energy.x
    have hc : Continuous ρ.char := ρ.urep.continuous_char
    fun_prop
  exact ⟨fun z => sub_nonneg.mpr ((Complex.re_le_norm _).trans (char_norm_le ..)),
    by fun_prop, measurable_energy_inner (by fun_prop)⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem transform_integrand (b : C_c(TimeGroup K, ℂ)) (ρ : UDual K) :
    (∀ t, Integrable (fun z => b z • xi ρ t z⁻¹) (kappa K)) ∧
    Measurable (fun t => eTraceNorm (transform b ρ t)) :=
  ⟨(transform_view ρ).int (test_cc b), measurable_fee (test_cc b) _⟩

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
theorem exists_smooth_value (c : ℂ) :
    ∃ b : C_c(TimeGroup K, ℂ), CylTest b ∧ b 1 = c := by
  obtain ⟨f,hf,_,_,he⟩ := exists_cylTest_bump (S := {(1:TimeGroup K)})
    isCompact_singleton Filter.univ_mem
  have hv : f 1 = 1 := by
    rw [nhdsSet_singleton] at he
    exact he.self_of_nhds
  have h := (hf.clm Complex.ofRealCLM).const_smul c
  refine ⟨⟨⟨_,h.continuous⟩,h.hasCompactSupport⟩,h,?_⟩
  change c * ↑(f 1) = c
  simp [hv]

/-- The log derivative in the infinite cutoff uses ordinary derivative
and nonsingular denominator (at the argument in question). -/
theorem gamma_regular :
    DifferentiableAt ℂ Complex.Gammaℝ 1 ∧ Complex.Gammaℝ 1 ≠ 0 := by
  have h : Complex.Gammaℝ 1 ≠ 0 := ne_zero_of_eq_one Complex.Gammaℝ_one
  have := (Complex.differentiable_Gammaℝ_inv (1:ℂ)).inv (inv_ne_zero h)
  change DifferentiableAt ℂ Complex.Gammaℝ⁻¹⁻¹ 1 at this
  exact ⟨by simpa using this, h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {C : Chart U V W}

theorem Compatible.perfect_cle (h : C.Compatible) (d : Fin 3) :
    ∃ e : C.s.gr d.rev ≃L[ℂ] StrongDual ℂ (C.r.gr d),
      ∀ y x, e y x = C.pair (C.r.i d x) (C.s.i d.rev y) := by
  have b := h.perfect d
  exact ⟨.ofBijective (C.pairing d)
    (LinearMap.ker_eq_bot_of_injective b.1)
    (LinearMap.range_eq_top.mpr b.2), fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart

namespace OAI.NumberTheory.Langlands.Harmonic
open PTensor HeckeLFunctions.Kernel

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

theorem diag_scalar_cross (y x) :
    H.scalarChart.diag (H.scalarChart.cross y x) = H.q.top (y*x) :=
  congrArg H.q.top (H.dd_box y x)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem diag_cross (n) (y x) :
    H.diagE E n (H.crossE E y x) =
      H.topScalar n (H.prodRE 1 (evaluate E).flip y x) := by
  induction y using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul l y =>
    induction x using PTensor.leftInduction with
    | add _ _ h k => simp [h,k]
    | tmul a x =>
      rw [crossE_tmul, diagE_tmul, tr_outer]
      have h : H.pullR dd (H.scalarChart.cross y x) = y * x := H.dd_box y x
      rw [h, prodRE, Arena.prodTwist_tmul, topScalar_tmul]
      rfl

end OAI.NumberTheory.Langlands.Harmonic

namespace OAI.NumberTheory.Langlands.Harmonic
open Arena FundamentalCurve.Context HeckeLFunctions.Kernel

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

theorem leg_box (x y z : H.unary) :
    H.pullR (pr (0:Fin 3)) x * (H.pullR (pr (1:Fin 3)) y * H.pullR (pr (2:Fin 3)) z) =
      (box x (box y z) : H.R 3) := by
  have e (i : Fin 3) : pr (Z := TimeGroup K) i = (coord _ i).toOne := rfl
  simp_rw [e, pullR_coord]
  rw [← left_right, ← left_right, map_mul]
  rfl

end OAI.NumberTheory.Langlands.Harmonic
