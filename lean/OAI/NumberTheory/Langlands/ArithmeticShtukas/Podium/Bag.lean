module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Lane.Lanes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack

/-!
# Standard workspace schedule

Years of the two-slot obstruction. The kit layouts give *literally* the
regions used in bare slot frames; hence raw hulls etc do not depend on
proofs about the layout rearrangement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

open Mountain

abbrev mainKit : Kit :=
  ⟨Layout.R, Layout.R₀, .mk Lane.seed, .mk Lane.test⟩

abbrev cacheKit : Kit :=
  ⟨Layout.R, Layout.R₀, .mk Lane.cacheSeed, .mk Lane.cacheTest⟩

abbrev bag : Knapsack :=
  ⟨cacheKit, mainKit, .mk Lane.gap, .mk Lane.gapX⟩

lemma main_fits : mainKit.Fits :=
  ⟨Layout.frequent, Layout.frequent₀, Layout.disjoint, Layout.frequent_room,
   Lane.seed_infinite, Lane.test_infinite, Lane.disjoint, Lane.room_infinite.nonempty⟩

lemma cache_fits : cacheKit.Fits :=
  ⟨Layout.frequent, Layout.frequent₀, Layout.disjoint, Layout.frequent_room,
    Lane.cacheSeed_infinite, Lane.cacheTest_infinite, Lane.cache_disjoint,
    (Lane.within_room (Lane.cacheSeed_hold.trans Lane.hold_seed)
      (Lane.cacheTest_hold.trans Lane.hold_seed)).nonempty⟩

lemma bag_fits : bag.Fits :=
  ⟨cache_fits, main_fits, Lane.gap_infinite, Lane.gapX_infinite,
    Lane.cacheSeed_hold.trans Lane.hold_seed, Lane.cacheTest_hold.trans Lane.hold_seed,
    Lane.gap_seed, Lane.gapX_seed, Lane.hold_gap.mono_left Lane.cacheSeed_hold,
    Lane.hold_gap.mono_left Lane.cacheTest_hold, Lane.hold_gapX.mono_left Lane.cacheSeed_hold,
    Lane.hold_gapX.mono_left Lane.cacheTest_hold, Lane.gap_gapX⟩

lemma bag_sound : bag.Sound := by
  refine ⟨bag_fits, ?_, ?_⟩
  · simpa only [bag, cacheKit, mainKit, Set.union_self] using Layout.disjoint
  · simpa only [bag, cacheKit, mainKit, Set.union_self] using Layout.frequent_room

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
