module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Aviary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MosaicChart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Saturate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Recut
open Tiling Shelf

public theorem Engine.raw [PlaceBridgeAPI] : Engine where
  scale r c := r.acrossScale c
  beacon l s := by
    obtain ⟨b⟩ := Radix.star l.pass s
    refine ⟨⟨b.s.enter,b.line.via (b.s.exitLine 1).symm,?_,?_⟩⟩
    · erw [← l.pass.unit.via_refl, Bridge.via_mor,b.a,← b.s.exit_a zero_le_one]
      simp
    · erw [← l.pass.unit.via_refl, Bridge.via_mor,b.b,← b.s.exit_b zero_le_one]
      simp
  rotate {I U} _ {S} _ _ {R L} _ _ {m} l {n} hn v h := by
    let D : Drum U (fun i => (S i).N) := ⟨v,_,hn,h⟩
    exact ⟨D.spin,(fun i j => jog_next j.castSucc j.succ rfl),
      (D.tiles₂_spin (soft l.pass)).map _⟩
