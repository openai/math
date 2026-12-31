module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Book

/-!
# A common pressure variation
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω]

/-- Centered variable; use `t < f` as shared events. -/
structure Tilt (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  integrable : Integrable f ν
  mean : ∫ ω, f ω ∂ν = 0

/-- Approximability of this variable by offers (with waste). -/
def Bids (A : Set (Ω → ℝ)) (ν : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ p ∈ A, ∫ ω, max (f ω - p ω) 0 ∂ν ≤ ε

variable {A B : Set (Ω → ℝ)} {m : Measure Ω}

private lemma approach {f} (hf : f ∈ bookCone A m)
    (x : H m) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ waste A m, ⟪x, |f - z|⟫ < ε := by
  have den : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨z, hz, l⟩ := Metric.mem_closure_iff.mp hf _ (div_pos hε den)
  refine ⟨z, hz, (real_inner_le_norm ..).trans_lt ?_⟩
  rw [norm_abs_eq_norm]
  rw [dist_eq_norm] at l
  have k := (lt_div_iff₀' den).mp l
  linarith [norm_nonneg (f - z)]

namespace Book
variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
variable (a : Book A)
include a

lemma bids {x : H m} {ν : Measure Ω} {r} (k : Meter x ν r)
    {f} (hf : f ∈ bookCone A m) : Bids A ν f := by
  have := k.prob
  intro ε hε
  obtain ⟨z, ⟨p, hp, hzp⟩, h⟩ := approach hf x (div_pos hε k.pos)
  refine ⟨p, hp, le_trans ?_ ((lt_div_iff₀' k.pos).mp h).le⟩
  rw [← k.reads]
  refine integral_mono_ae (((k.int f).sub ((a.l2 hp).integrable (by norm_num))).sup
    (integrable_const 0)) (k.int _) (k.ac.ae_le ?_)
  filter_upwards [hzp, Lp.coeFn_sub f z, Lp.coeFn_abs (f - z)] with ω h' e i
  simp only [i, e, Pi.sub_apply]
  exact max_le ((sub_le_sub_left h' _).trans (le_abs_self _)) (abs_nonneg _)

variable [IsProbabilityMeasure m] {σ : Measure Ω} [IsFiniteMeasure σ]

lemma revenue_le (fair : Fair A m) (le : m ≤ σ)
    {f} (hf : f ∈ bookCone A σ) : ∫ ω, f ω ∂m ≤ 0 := by
  by_contra! pos
  obtain ⟨z, ⟨p, hp, hzp⟩, h⟩ := approach hf (ones σ) pos
  rw [inner_ones] at h
  have j := int |f - z|
  have k := integral_mono_measure le ((Lp.coeFn_nonneg _).mpr (abs_nonneg _)) j
  have i := (a.l2 (m := m) hp).integrable (by norm_num)
  have u := integral_mono_ae ((int f).mono_measure le) (i.add (j.mono_measure le))
    (Measure.absolutelyContinuous_of_le le |>.ae_le <| by
      filter_upwards [hzp, Lp.coeFn_sub f z, Lp.coeFn_abs (f - z)] with ω hz e v
      simp only [Pi.add_apply, v, e, Pi.sub_apply]
      linarith [le_abs_self (f ω - z ω)])
  rw [integral_add' i (j.mono_measure le)] at u
  linarith [fair p hp]

theorem vary (b : Book B)
    (coincide : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], Fair B ν → Fair A ν)
    (fair : Fair A m) (le : m ≤ σ) :
    ∃ f : H σ, ∃ ν r, (∫ ω, f ω ∂m) ≤ 0 ∧
      Meter (ones σ - f) ν r ∧ Fair A ν ∧ Tilt ν f ∧ Bids A ν f ∧ Bids B ν f := by
  obtain ⟨f, hf, P, e⟩ := a.project (ones σ)
  have l := a.revenue_le fair le hf
  have nz : ones σ ≠ f := by
    rintro rfl
    have eq : _ =ᵐ[m] _ := (Measure.absolutelyContinuous_of_le le).ae_le ones_val
    rw [integral_congr_ae eq, integral_const, probReal_univ, one_smul] at l
    exact not_le.mpr zero_lt_one l
  obtain ⟨ν, r, k⟩ := meter (a.nn P) (sub_ne_zero.mpr nz)
  refine ⟨f, ν, r, l, k, (a.fair_iff k).mpr P, ?_,
    a.bids k hf, b.bids k (a.subset b coincide hf)⟩
  exact ⟨(Lp.stronglyMeasurable f).measurable, k.int f, by rw [k.reads, e, mul_zero]⟩

end Book
end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
