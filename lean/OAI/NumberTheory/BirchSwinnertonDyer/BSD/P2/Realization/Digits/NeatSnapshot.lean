module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Snapshot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Neat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Bridge

/-!
# Snapshot API for digit recovery
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric

theorem size_snap {R : Realization} (m : ℕ) [NeZero m] (f : Word R) :
    esize (snap m f) = weight m := by
  exact size_snap_impl m f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
