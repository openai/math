module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Express
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Dispatch.ExpressProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseClap
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CouloirClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.MallClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FordingClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HutchClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.LatchClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingClose

/-! # Polar express wiring -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications

attribute [local instance]
  Price.InitialAPI.proved
  Lab.BookLaw.proved
  Emission.bareDepotLaw
  Emission.clapLaw
  sealLaw
  haveCanvasLaw
  haveCastLaw
  Alps.corniceKit
  Alps.cairnKit
  Alps.mallKit
  Alps.chorusKit
  Alps.hutchKit
  Alps.latchKit
  Alps.closingSummons

open Alps

set_option backward.isDefEq.lazyProjDelta false

theorem expressKit : ExpressKit := by
  constructor
  intro _ _ _ _ _ _ F _ _ S B _ g p l y m t s Flt _ μ c _ f σ sep ferry wind ox
  refine Dispatch.valid (μ := μ) ⟨ox,σ,sep,ferry,wind,
    CorniceKit.cornice σ sep,CairnKit.cairn σ sep,
    ChorusKit.canticle σ sep,HutchKit.hearth sep σ, ?_⟩
  intro I U x d r h α
  have bare := ClosingSummons.bare (H := x.W₀) sep σ h (fun _ => le_rfl) (.thin h)
  exact ⟨_,(bare.polished α).toProduction⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
