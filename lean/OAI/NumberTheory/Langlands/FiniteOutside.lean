module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
public import OAI.NumberTheory.Langlands.LocalRam
import OAI.NumberTheory.Langlands.LocalArc.FiniteExtension
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalArcExists

/-!
# Finite outside formula
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

open scoped ENNReal

private lemma absDiffExp_zero (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (h : absDegree K = 1) :
    absDiffExp K = 0 := by
  let p := (resChar K).val
  let := resAlgebra K
  rw [absDiffExp_eq K p]
  rw [absDegree_eq_padic_finrank p K] at h
  have he := ramIndex_mul_resDegree ℚ_[p] K
  have he1 := Nat.eq_one_of_mul_eq_one_right (he.trans h)
  have ht := traceLoss_le_finrank ℚ_[p] K
  rw [h, Nat.cast_one, ordInt_one] at ht
  have := diffExp_add_one ℚ_[p] K
  omega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [FullLocal K] [FullLocalLaws K] [FullFiniteContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}
  {ι₀ : ClosureHom ℚ ℚ} {p : FinPlace ℚ} {P₀ : Prolong K ι₀ p}
  (b : LocalArc P₀ P)

include b in
theorem LocalArc.outside_abs :
    (absDegree v.Comp : ℝ≥0∞) * P.pt.contact {z | z.1 = 1 ∧ z.2 ∉ KF K ι} =
      absDiffExp v.Comp * ENNReal.ofReal v.logNorm := by
  let := normedAlgebraOfIsometry b.g.base (b.g.base.isometry_of_continuous_local b.continuous)
  have hp : absDegree p.Comp = 1 := by
    apply absDegree_eq_one_of_dense
    rw [show (Rat.cast : ℚ → p.Comp) = algebraMap ℚ p.Comp by ext; simp]
    exact p.toPlace.denseRange
  rw [absDiffExp_tower p.Comp, absDiffExp_zero _ hp, mul_zero, add_zero]
  exact b.finite_outside_rat b.extension_mapW b.absDegree_eq

variable (K) in
theorem FundamentalCurve.finiteOutside : FiniteOutside K := by
  constructor
  intro F _ _ ι v P
  obtain ⟨b,_⟩ := LocalArc.exists_mapBar (Prolong.std K (.id ℚ) (v.restrict ι.base)) P ι.base rfl
  exact b.outside_abs
