module
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.RankCircuits
open scoped Classical

/-- Chebotarev input: Frobenius placement for embeddings, in log windows.
A Prop interface to avoid the analytic imports downstream. -/
class LogChebot : Prop where
  density {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) :
    LogDensity (fun p ↦ ∑ v : FinEmb K p, if frobeniusAt v = g then pWeight p else 0) 1

end OAI.NumberTheory.BSD.RADCOM
