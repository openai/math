module

public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import OAI.NumberTheory.Langlands.Schatten.Basic
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.SchattenReal

/-! # Quantitative Bessel estimate on a representation -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory Schatten
open scoped ENNReal

attribute [local instance] InnerProductSpace.complexToReal

-- As in HilbRep.Precompact (Bessel.isCompactOperator),
-- but retaining the quantitative estimate.
private theorem hs_estimate
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {V : HilbRep (TimeGroup G)} {f : Profile G} {c : ℝ}
    (h : V.Bessel f c) :
    IsHS ((f.mean V).restrictScalars ℝ) ∧
      hsNorm ((f.mean V).restrictScalars ℝ) ^ 2 / 4 ≤ c := by
  let b := basis ℝ V
  let T := (f.mean V).restrictScalars ℝ
  have bound (s) : ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ 4 * c := by
    rw [← Finset.sum_attach]
    exact h (b.orthonormal.comp (Subtype.val : s → _) Subtype.val_injective)
  have hs : IsHS T :=
    (isHS_iff b).mpr (summable_of_sum_le (fun _ => sq_nonneg _) bound)
  have k : hsNorm T ^ 2 ≤ 4 * c :=
    le_of_tendsto' (hs.hasSum b) bound
  exact ⟨hs, (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (k.trans_eq (mul_comm _ _))⟩

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable (l : t.Label G)

/-- The Bessel inequality for a regular profile.
The coefficient is 1/4 for the **real** Hilbert–Schmidt norm.
The last equality holds for every width above the mass:
kernel height minus (width−mass)·moment equals energy.
-/
structure BesselReport (V : HilbRep (TimeGroup G)) (f : Profile G) : Prop where
  integrable (x : V) :
    Integrable (fun z => f.signal z • V.ρ z⁻¹ x) (TimeGroup.kappa G)
  average (x : V) :
    f.mean V x =
      ∫ z, f.signal z • V.ρ z⁻¹ x ∂TimeGroup.kappa G
  isHS : IsHS (f.mean V)
  real_isHS : IsHS ((f.mean V).restrictScalars ℝ)
  real_norm :
    hsNorm ((f.mean V).restrictScalars ℝ) ^ 2 =
      2 * hsNorm (f.mean V) ^ 2
  finite : l.energy f.signal ≠ ∞
  bound : hsNorm ((f.mean V).restrictScalars ℝ) ^ 2 / 4 ≤
    (l.energy f.signal).toReal
  kernel_height {w} (hw : f.mass < w) :
    -(t.T w).d (l.kernel w f) =
      (((l.energy f.signal).toReal + (w - f.mass) * f.moment : ℝ) : EReal)

variable {l} {m : PrimeMotion P G}

theorem besselReport {V : HilbRep (TimeGroup G)} {f : Profile G}
    (p : l.Prices m) (hf : l.RegularLSC f)
    (h : V.Bessel f (l.slotCost f)) :
    BesselReport l V f := by
  have cost := p.cost hf.eligible
  obtain ⟨isHS,bound⟩ := hs_estimate h
  exact {
    integrable := f.mean_integrable _
    average := f.mean_apply _
    isHS := (isHS_restrictScalars _).mp isHS
    real_isHS := isHS
    real_norm := by
      rw [hsNorm_restrictScalars, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    finite := (p.energy_ne_top _).mpr hf.1
    bound := bound.trans_eq cost
    kernel_height := fun hw => by rw [p.kernel hf.eligible hw, cost]
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
