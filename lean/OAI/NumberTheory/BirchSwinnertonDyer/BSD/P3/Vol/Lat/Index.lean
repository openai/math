module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index

/-! Index of scaling a lattice. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

theorem Lat.index {P : Probe.{u}} [P.Saturated] (X : Lat P) (n : ℕ) (hn : 0 < n) :
    h X.L (X.L.image (n • 𝟙 _)) = ENNReal.ofReal (X.dim * Real.log n) := by
  exact X.isLatticeMap.index_image_nat n hn

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
