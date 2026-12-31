module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuBasic
import OAI.NumberTheory.Langlands.UnlambdaLemmas

/-!
# Evaluation of intrinsic average over Haar conjugations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve

open MeasureTheory.Langlands
open TimeGroup _root_.NumberField _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

theorem nu_apply {v : Place F} (x : PlacePt K) (hx : x.place ι = v)
    {s : Set (ZF K ι)} (hs : MeasurableSet s) :
    let f := fun k => unlambda (x.fieldContact ι) ((fun z => (1,k)*z*(1,k)⁻¹) ⁻¹' s)
    Measurable f ∧ nu K ι v s = ∫⁻ k, f k ∂haarProb (KF K ι) := by
  have := (x.good_fieldContact ι).finite.unlambda.sigmaFinite
  constructor
  · exact measurable_measure_prodMk_left
      (hs.preimage (show Measurable (fun a : KF K ι × ZF K ι => (1,a.1)*a.2*(1,a.1)⁻¹) from by fun_prop))
  · rw [← hx, nu_eq x, conjAvg_apply _ hs]
