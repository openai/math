module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.BlochKato.UpperRat.UpperClosure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.PromisingClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Funds.FundsClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Born.RealizeProof
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RCClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.Period.MonodromyClosure
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
Arithmetic lower bound by packet comparison.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Period.Canonical LocalWD.Canonical

open TP
open scoped ED.Standard

public theorem LowerRat.proved : LowerRat := by
  let := Epoch.standard
  have := bearingTheory
  have := AnalyticOrders.proved
  obtain ⟨_, _, B, _, T, _, _, prom⟩ := pad
  intro p _ V ι hg
  refine Mission.lowerRat ?_ T.unitary_heightRep T.tp_active BKF.source.{0} Funds.dyadic
    Funds.ocean Funds.fleet UpperRat.proved.ratWith hg
  classical
  intro p _ D I d _ _ _ _ _ _ _ c legal breeze born
  exact Crown.coronation T.rates c legal breeze
    (prom c.χ (born.realized T.heightSpectrum c.q legal.lesser) legal.chime legal.spare)

end OAI.NumberTheory.Langlands.BlochKato
