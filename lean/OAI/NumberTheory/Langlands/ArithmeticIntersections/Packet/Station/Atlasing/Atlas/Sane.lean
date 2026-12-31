module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Atlas.Site
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm.Echo

/-!
# Book sanity: both indiscernible station and integer-epoch elementary inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Atlas

open Imprint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (B : Book G)

theorem mirrors (κ : Type) :
    Realm.Mirrors (κ := κ) (site B) (value B.carrier B.slot) := by
  intro n g f
  refine ⟨.map ((realm B).loader (stationWord n)).hom
    (.var (.slot (g • packet n) f)), fun e => ?_⟩
  rw [view_slot]
  exact ((B.carrier.rename g).app_map _ _).trans
    (congrArg _ (B.slot_smul g _ _).symm)

theorem indisc (T : (realm B).kit.Stabilization) : (site B).Indisc T := by
  intro κ _ _ e e' he he' _ t
  exact Realm.echo _ T _ (mirrors B κ) (B.indisc he he') t

theorem nice : Nice (site B) where
  complete _ := (realm B).complete _ _
  semicontinuous j _ := (realm B).lsc (B.gauge j) _ _

/-- Same word kit gives elementary inputs over ℤ. -/
def entry : Elementary.Input G ℤ (realm B).kit :=
  restrictInput (mds B) (nice B) (OrderEmbedding.ofStrictMono Int.cast Int.cast_strictMono)

/-- On the supported-word system of any Book, both templates apply. -/
theorem sane :
    (site B).MDS ∧ (∀ T, (site B).Indisc T) ∧
    Nonempty (Elementary.Input G ℤ (realm B).kit) :=
  ⟨mds B, indisc B, ⟨entry B⟩⟩

end Atlas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
