module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Bank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Scrip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Bidding

/-!
# Conclusion on the economics of a junction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false

public section
section

open ZoomCalc Det Soft Pod

attribute [local instance] office

theorem mint
    [Request] [Design] [Forecast] [Temper] [Stencil] [Chime]
    [PlaneTheory] [GenericTheory] [IntegrationTheory] [RoundKit] [Fourier]
    [BookTheory] [TableTheory] [ModeTheory] [Test] [WF.HardTheory]
    [ColdTheory] [PrimTheory] [CoreTheory] [BondTheory] [TemperLaw] [Recognizer] :
    @MintTheory _ _ _ _ office where
  benefit ok hs hg :=
    let a := Counter.make ok hs hg
    let h := a.bank
    { toPriceList := h.priceList
      valid := h.scene
      noSlow := h.noSlow
      booth_valid := h.booth
      renders := h.renders
      lifts_reaction _ := h.lifts_reaction
      bond_reaction := h.bond_reaction
      conj_reaction _ i hv rv := h.conj_reaction hv rv i
      conj_response _ i hv rv := h.conj_response hv rv i
      price_reaction _ hv tv := h.price_reaction hv (TemperLaw.size hs hg hv tv)
      price_response _ hv tv := h.price_response (TemperLaw.size hs hg hv tv)
      adjust t _ _ hw le above := (a.till t).choose_spec.adjust ⟨_,hw,le,above⟩
      fees := a.fees
      lifts_signal t _ chair net := fun hv => (a.shop t chair net).choose_spec.lifts_signal hv
      decode t _ chair net := (a.shop t chair net).choose_spec.decode }
  panel_price hs hg hi hy fy hp _ := Prize.panel_price hs hg hi hy fy hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Office.mint

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
