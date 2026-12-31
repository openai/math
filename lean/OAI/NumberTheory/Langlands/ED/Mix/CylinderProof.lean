module

public import OAI.NumberTheory.Langlands.ED.Mix.FieldSlot
public import OAI.NumberTheory.Langlands.ED.Mix.SceneAPI
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ED.Mix.RealField.FieldForecast
import OAI.NumberTheory.Langlands.ED.Mix.TwistBudget

/-! # Cylinder estimates from the edge model estimates -/

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith

variable [Resolutions] [BasedTestAPI] [BasedUniqueAPI] [BasedLifts]

private theorem point
    {G : Type} [Group G]
    {R : Arith} [R.NeutralTensor]
    {D : R.wires.SubRightAct (TimeGroup G)} (hs : D.ScalesDegree)
    {c} (hf : c = true → R.FormComplete) :
    PointLaw D c :=
  let v := D.sub.horiz_valid c hf
  ⟨v,hs.translate v⟩

variable [OptimizationAPI] [SlotMoverAPI]

section

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

  [T2Space G] [SecondCountableTopology G]

private theorem fields (h : SlotSetup l s)
    {c c' : Bool} (hc : c = true → R.FormComplete) (hle : c ≤ c')
    {T : HStage R} (ht : T.Valid c')
    (ok : T.SlotOK l 0 g) :
    RealField l s c (slotMover s.D c T l s w g) w g :=
  let opt := h.good.optimizerLaws
  realField h hc hle ht (point opt.D_scales hc) opt.toAction w ok

end

public theorem ofScene [Jet.SetupAPI] [SetupPricesAPI] [SceneAPI] : CylinderAPI where
  usc hc hs _ hf X := (point hs hf).usc hc X
  full h _ hd _ _ hf hle _ ht X w _ hg _ cont _ hu rate r := by
    subst hd
    exact (fields h hf hle ht hg).exact_forecast X
      (SceneAPI.exact_bound h w hg.toSlotOK) hu cont rate r
  cost := by
    intro G _ _ _ _ _ L R _ P t m l _ h close hc v w g hg
    obtain ⟨C,e⟩ := SceneAPI.cost_bound h w hg
    have a := h.toPhase.slotSetup h.full
    let S := m.D.sub.stage close
    have hs : S.Valid close := (a.slots.horiz close hc).toValid
    have ok : S.SlotOK l 0 g := (a.slots.all close hc).ok hg
    refine ⟨C, fun X c f cont n u hn hu rate => ?_⟩
    have fc : Forecast.Cost g _ _ _ _ _ _ := (fields a hc le_rfl hs ok).cost_forecast X (e c n hn)
    rw [h.mult, (SetupPricesAPI.under h).deg (hg.all_width (w+c)),
      show (w+c - g.mass) * g.moment = (w - g.mass)*g.moment + c*g.moment by ring,
      ← add_assoc] at fc
    exact twisted_price X v c g fc hu cont rate

end OAI.NumberTheory.Langlands.ED.Mix
