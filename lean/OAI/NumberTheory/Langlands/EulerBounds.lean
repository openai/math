module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.EulerBasic
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.UpperRam.RamLie
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.TimeMultLemmas

/-!
# Individual and uniform conductor bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [FullLocal K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace HeckeLFunctions

variable [ParamFamily.EulerTheory]

theorem euler_tempered (E : URep.Class (ZF K ι)) : E.euler.Tempered :=
  ParamFamily.eulerLaws.tempered E.toParam.fullFamily_compatibleDim
    E.unitary_toParam.fullFamily

theorem shifts_card (E : URep.Class (ZF K ι)) :
    E.euler.shifts.card = Module.finrank ℚ F * E.dim := by
  rw [← E.dim_toParam]
  exact ParamFamily.eulerLaws.card_shifts E.toParam.fullFamily_compatibleDim

variable (K) in
theorem eulerBounds : EulerBounds K where
  tempered E := euler_tempered E
  shifts_card E := shifts_card E
  countParams {F} _ _ {_} E :=
    { conductor_ge_one := ParamFamily.eulerLaws.one_le_conductor E.toParam.fullFamily
      shifts_nonneg := (euler_tempered E).shifts_nonneg
      pole_le := fun s => by
        rw [shifts_card]
        exact (E.sum_timeMult_le s).trans
          (Nat.le_mul_of_pos_left _ Module.finrank_pos) }

end HeckeLFunctions

namespace Param

open UpperRam _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsLie G]

/-- Stable Level: conductor exponent over a presentation is bounded linearly in
dimension, uniformly on a Lie quotient of the target. -/
theorem artin_level {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
    (π : W × SU2 →ₜ* G) :
    ∃ C : ℝ, ∀ E : Param G, (E.comp π).artin ≤ C * E.dim := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_lie (π.comp (.inl ..)))
  let R := max b 0
  have h0 : 0 ≤ R := le_max_right ..
  refine ⟨1 + R, fun E => ?_⟩
  let P := (E.comp π).weilPart
  have ht (r : ℝ) (hr : R < r) : P.TrivialOn (ram r) := by
    rw [trivialOn_iff_char]
    intro w hw
    have hk : π (w,1) = 1 := hb r ((le_max_left ..).trans hr.le) w hw
    dsimp only [P]
    rw [char_weilPart_on_inertia _ (ram_le W r hw), char_comp, hk,
      char_one_group, dim_weilPart, dim_comp]
  have hs : P.swan ≤ R * E.dim := calc
    _ ≤ R * P.rep.ramCodim 0 := FRep.swan_le_of_bound ht h0
    _ ≤ R * P.rep.dim := mul_le_mul_of_nonneg_left (FRep.ramCodim_le ..) h0
    _ = R * E.dim := by rw [dim_rep]; simp [P]
  rw [artin, dim_comp, add_mul, one_mul]
  exact add_le_add (sub_le_self _ (Nat.cast_nonneg _)) hs

variable (π : ZF K ι →ₜ* G) [FullLocalBasic K] [PrimeDistribution K]

theorem conductor_level :
    ∃ C : ℝ, ∀ E : Param G, Real.log (E.comp π).fullEuler.conductor ≤ C * E.dim := by
  classical
  let a (v : FinPlace F) (E : Param G) :=
    ((E.comp π).comp (Prolong.std K ι v).locFin).artin
  have ha : ∀ᶠ v in cofinite, ∀ E, a v E = 0 := by
    filter_upwards [eventually_goodAt_ZF π] with v hv E
    apply Unramified.artin
    rw [unramified_locFin]
    exact hv.mono fun k hk => E.trivialOn_comp_ker π hk
  obtain ⟨s,hs⟩ : ∃ s : Finset (FinPlace F), ∀ v, v ∉ s → ∀ E, a v E = 0 :=
    ⟨ha.toFinset, fun v hv => not_not.mp (ha.mem_toFinset.not.mp hv)⟩
  choose C hC using fun v : FinPlace F => artin_level (π.comp (Prolong.std K ι v).locFin)
  refine ⟨Real.log |(discr F : ℝ)| + ∑ v ∈ s, C v * v.logNorm, fun E => ?_⟩
  rw [fullEuler_log_conductor, dim_comp, add_mul, mul_comm _ (Real.log _)]
  apply add_le_add_right
  change (∑ᶠ v, a v E * v.logNorm) ≤ _
  rw [Finset.sum_mul, finsum_eq_sum_of_support_subset _ (s := s)]
  · refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [a]
    rw [comp_comp, mul_right_comm (C v)]
    exact mul_le_mul_of_nonneg_right (hC v E) v.logNorm_pos.le
  · intro v hv
    by_contra h
    exact hv (by simp [hs v h])

theorem unitary_conductor_level :
    ∃ C : ℝ, ∀ E : URep.Class G, Real.log (E.comp π).euler.conductor ≤ C * E.dim := by
  obtain ⟨C,hC⟩ := conductor_level π
  refine ⟨C, fun E => ?_⟩
  rw [URep.Class.euler, E.toParam_comp, ← E.dim_toParam]
  exact hC _

end Param

end OAI.NumberTheory.Langlands
