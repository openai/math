module
public import OAI.NumberTheory.BSD.C11.G.SurfaceMoment
public import OAI.NumberTheory.BSD.C11.G.Cross.API
public import OAI.NumberTheory.BSD.C11.C.Lift.Matched
public import OAI.NumberTheory.BSD.C11.F.Spec
public import OAI.NumberTheory.BSD.C11.G.FrameEnergy
import OAI.NumberTheory.BSD.C11.C.Lift.TagPassage
import OAI.NumberTheory.BSD.C11.G.Bridge.Energy
import OAI.NumberTheory.BSD.C11.F.Resolve.Basic

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.G

open ShaFiniteness Stage RawW BSD.C11.G.Bridge MeasureTheory

private lemma integ_lm {α V : Type} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure α} {g : α → V} (hg : Integrable g μ) (f : V →ₗ[ℝ] ℝ) :
    Integrable (fun a => f (g a)) μ :=
  f.toContinuousLinearMap.integrable_comp hg

variable [_root_.OAI.NumberTheory.BSD.C11.G.Cross.API]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI] [_root_.OAI.NumberTheory.BSD.C11.G.MomentStep]
  [_root_.OAI.NumberTheory.BSD.C11.RawW.Print.MatchedLift]
  [_root_.OAI.NumberTheory.BSD.C11.SlopeLaw] [_root_.OAI.NumberTheory.BSD.C11.G.FrameEnergy]
attribute [local instance] tapeMeasurable

public theorem surfaceMoment : SurfaceMoment where
  moment {C₀} _ _ _ _ {C} _ _ _ _ {tr} _ _ {hu k₀ k R p garden a β J} _ _ _ {G A x}
      hp hg hi hf hv hs ht := by
    have hl := hp.isTag
    -- Inputs to the surface bridge, on the given tape.
    let shape : Word p.Y (Fin 2) := .of _ _ J
    let init n := (R.P n).initial.col (.of _ _ J)
    let tag := p.tagWord J
    let q : Plate (p.raw.col shape) init (p.grLimWord J) tag R.TZ := {
      D := p.ctr.col shape
      gauge := G
      A := A
      gauge₀ := garden.word J
      y := x
      k := k.toScalars
      k₀ n := (k₀ n).toScalars
      u := wFilter
      word := by
        have h : (fun l => tag.proj (layer R.TZ l)) = tensorProj J p.color :=
          funext (hl.color_proj_word J)
        rw [h]
        exact hi
      track := ⟨hf, hp.uncenters J, hs.homRank, hs.act, measurable_snd, ht⟩
      highZero w hw := by
        filter_upwards [Print.MatchedLift.highZero hp hg hi hf w (fun i => .inl (hw i))]
          with d hd
        intro hpos t H hH S hS z hz
        have e := hd hpos t H hH S hS z hz
        rw [← WithBot.coe_eq_coe, ← Degree.extd_eq _ (by rw [← Degree.extd_ne_bot, e]; simp)]
        exact e
      badge := hg.word_badge J
      zero n := (hp.good.stage n).initial_zero _ _
      integrable ε := by
        let f : Score J →ₗ[ℝ] ℝ := Score.eval 1 (fun i => ε i)
        exact integ_lm hs.integrable f
      nonneg ε := hs.score_ae.mono fun _ h => h.nonneg _ _
      surface ε V Q h z := by
        rw [broadcast_colProbe, Herm.quad_eq, star_trivial]
        exact (SlopeLaw.surface hv hs ε V _ h z 1).congr
          (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    }
    -- Apply the bridge.
    have := hl.prob_word J
    refine ⟨q.tagLaw (hl.tagLaw_sum J), q.moment (hl.tagLaw_sum J) ?_⟩
    intro b r flip seed s z g hm hscore hsz
    exact FrameEnergy.balanced hp hl seed s hm hscore hsz

end OAI.NumberTheory.BSD.C11.G
