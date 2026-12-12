module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CoordinateDerivatives
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# PlotHolomorphic

Plot-tested holomorphic functions on markings and
recovery of derivatives on plots from those along axes.

Uses/adapts OpenAI periods release (MarkedSystems.Glass tangent calculations;
hol and cont adapted from `PeriodBounds.MarkedSystems.ComparisonDerivative` Fits).
-/
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open _root_.Topology Filter KaehlerDifferential

variable {H : Hall} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X]

def PlotHolomorphic (f : H.Mark → X) : Prop :=
  ∀ g : Plot H, AnalyticAt ℂ (f ∘ g.pt) 0

namespace PlotHolomorphic
variable {f : H.Mark → X}

lemma hol {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (h : PlotHolomorphic f) {g : Y → H.Mark} {y} (a : Glass g y) :
    AnalyticAt ℂ (f ∘ g) y :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs.analytic
    (a.eventually.mono fun _ hy v => (h (hy.slice v)).differentiableAt)

lemma cont (h : PlotHolomorphic f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨_, t, _, c, e⟩ := exists_portal s
  have ec := c.target
  rw [e] at ec
  exact ((h.hol c.glass).continuousAt.comp
    (continuous_view t).continuousAt).congr (ec.mono fun _ e => congrArg f e)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
    (P : Plain E ι)

lemma split {f : P.H.Mark → X} (h : PlotHolomorphic f) (g : Plot P.H)
    (v : ι → ℂ) (n : ∀ i, v i ≠ 0) :
    ∃ d : ι → X,
      HasDerivAt (f ∘ g.pt) (∑ i, (g.hit (D ℚ _ (P.X i)) / v i) • d i) 0 ∧
      ∀ i, ∃ y, CoordinateMotion P y 0 i (v i) ∧ y 0 = g.pt 0 ∧ HasDerivAt (f ∘ y) (d i) 0 := by
  classical
  let s := g.pt 0
  have e : Etched (H := P.H) P.X := ⟨P.dx,P.dx_apply⟩
  obtain ⟨q,a,b⟩ := e.exists_portal s
  let L := fderiv ℂ (f ∘ q) (view P.X s)
  have k := (h.hol a.glass).differentiableAt
  let w (i : ι) : ι → ℂ := Pi.single i (v i)
  refine ⟨L ∘ w, ?_, fun i => ?_⟩
  · have eq : dview P.X s g.hit = ∑ i, (g.hit (D ℚ _ (P.X i)) / v i) • w i := by
      ext i; simp [w,Finset.sum_apply,Pi.single_apply,dview_apply,n]
    simp_rw [Function.comp_apply, ← map_smul, ← map_sum, ← eq]
    have gt := g.cont.tendsto
    change Tendsto _ _ (𝓝 s) at gt
    rw [← b] at gt
    have vd : HasDerivAt (view P.X ∘ g.pt) (dview P.X s g.hit) 0 :=
      g.view_deriv _ g.hit (fun _ => rfl)
    have ad : HasFDerivAt (f ∘ q) L ((view P.X ∘ g.pt) 0) := k.hasFDerivAt
    have sd := ad.comp_hasDerivAt 0 vd
    exact sd.congr_of_eventuallyEq
      ((gt.eventually a.target).mono fun _ eq => congrArg f eq.symm)
  · let p := a.glass.slice (w i)
    have d := p.view_deriv P.X (a.glass.tangentAt b (w i))
      (fun _ => (a.glass.tangentAt_apply ..).symm)
    rw [a.dview_tangentAt] at d
    refine ⟨p.pt, ⟨p.glass, ?_, fun j u => ?_⟩,
      (a.glass.slice_zero _).trans b, a.glass.slice_deriv _ k⟩
    · exact (hasDerivAt_pi.mp d i).congr_deriv (Pi.single_eq_same ..)
    · exact (hasDerivAt_pi.mp d j).congr_deriv (Pi.single_eq_of_ne (Ne.symm u) _)
