module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Evaluated ramp from sector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace LayerRamp.Good
open Arith

variable {R : Arith} [Full R] [HaveCanSpec] [HaveSys] [EvalRank]
  [R.GroupingKit] [SystemGrouping R]
  {X : R.Bundle} {u : LayerRamp X} {v w : R.Place}
  (hu : u.Good) (hs : w.SectorOf v)

include hu hs in
theorem stamp {t} (ht : 0 ≤ t) {e : v.Eval} (he : e.Picks w) (hx : 0 < X.rank)
    {x : v.Lat X} (h : v.resLat w x = u.lat w t) :
    e.pt (A := X.row hx) x = u.pt e hx t := by
  obtain ⟨d,rfl⟩ : ∃ d : w.Eval, d.expand v = e := ⟨_,hs.part_expand he⟩
  obtain ⟨f,hf,_⟩ := hs.system.eval
  have r : f d ((d.expand v).pt (A := X.row hx) x) = u.pt d hx t := by
    rw [hf, h]
    rfl
  have strip a U : f d ((d.expand v).pt (A := X.row hx) (v.canSpec.strip 0 a X U)) =
      d.pt (w.canSpec.strip 0 a X U) := by
    rw [hf]
    unfold Specialization.strip
    erw [hs.system.resLat_grow _ _ X, hs.canSpec 0 a X U]
  apply le_antisymm
  · rw [← (f d).map_le_map, r, hu.pt_le_iff _ _ ht]
    intro s h
    rw [← strip, (f d).map_le_map]
    exact (hu.pt_le_iff _ _ ht).mp le_rfl s h
  · rw [hu.pt_le_iff _ _ ht]
    intro s h
    rw [← (f d).map_le_map, r, strip]
    exact (hu.pt_le_iff _ _ ht).mp le_rfl s h

end LayerRamp.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
