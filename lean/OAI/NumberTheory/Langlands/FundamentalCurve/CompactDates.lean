module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.ProfileFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FiberBand
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric

/-! Dates in compact windows from profiles. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory

namespace Arc.Ready

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
  {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {j : Arc S T Ω} {w : NNReal} {a b : Ω → ℝ}

theorem kernel_congr_ae (ha : j.Ready μ w a) (hb : j.Ready μ w b) (h : a =ᵐ[μ] b) :
    j.kernel w a = j.kernel w b := by
  apply dist_le_zero.mp
  refine (ha.dist_kernel_le hb).trans ?_
  have e : (fun z => |a z - b z|) =ᵐ[μ] 0 := h.mono fun z hz => by simp [hz]
  rw [integral_congr_ae e]
  simp

theorem kernel_le_ae (hb : j.Ready μ w b) (ha : j.Ready μ w a) (h : a ≤ᵐ[μ] b) :
    j.kernel w b ≤ j.kernel w a := by
  have hm : Earlier (a ⊓ b) b :=
    ⟨le_inf ha.nonneg hb.nonneg, ha.measurable.min hb.measurable, inf_le_right⟩
  have e : a ⊓ b =ᵐ[μ] a := h.mono fun _ hz => min_eq_left hz
  exact (hb.kernel_le hm).trans_eq ((hb.earlier hm).kernel_congr_ae ha e)

end Arc.Ready

namespace Tower.Level.CompactPt

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [L.CompactLaws] [SecondCountableTopology L.K] (x : L.CompactPt)
  {f : Profile L.K} {w : NNReal}

theorem integrable_fiber (f : Profile L.K) :
    Integrable (f.fiber x) (L.compactLaw x.label) := by
  obtain ⟨c, hc⟩ := f.fiber_bdd x
  exact (integrable_const c).mono' (f.fiber_measurable x).aestronglyMeasurable (.of_forall hc)

theorem endDate (hf : f.mass ≤ w) :
    Arc.EndDate (L.compactLaw x.label) w (f.fiber x) where
  nonneg := f.fiber_nonneg x
  measurable := f.fiber_measurable x
  integrable := x.integrable_fiber f
  fits := (x.integral_fiber f).le.trans hf

theorem exists_fiber {d} (hd : Arc.EndDate (L.compactLaw x.label) w d)
    {b} (hb : ∀ y, d y ≤ b) :
    ∃ f : Profile L.K, f.mass ≤ w ∧ f.fiber x =ᵐ[L.compactLaw x.label] d := by
  obtain ⟨f, hf⟩ := Profile.exists_fiber x.hasPeriod_stab hd.measurable hd.nonneg hb
  have e : f.fiber x =ᵐ[L.compactLaw x.label] d := by
    rw [hf]
    exact x.ae_compactLaw_orbit.mono fun _ hy => Set.indicator_of_mem hy d
  refine ⟨f, ?_, e⟩
  rw [← x.integral_fiber, integral_congr_ae e]
  exact hd.fits

end Tower.Level.CompactPt

end OAI.NumberTheory.Langlands.FundamentalCurve
