module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Canonical palettes of a regular arithmetic base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem _root_.OAI.NumberTheory.Langlands.Base.palGood (B : Base) [B.Regular] [HaveCanSpec]
    [GroupingSpec B.R] [IsDense B.R] [Complete B.R] :
    Palettes.Good B.pal Set.univ where
  bot := trivial
  good := fun _ => Base.Regular.pal_good B _ HaveCanSpec.good
  groups := fun {_ _} _ _ h v => (B.groups_fin h v).canSpec
  prime := fun {F} _ p => (B.groups_prime F p).canSpec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
