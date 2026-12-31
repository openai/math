module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Press
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Delivery

/-!
# Binding the comparison prefix

At a proposed offering, a mount extending the single-color anchor.
Compare to the anchor via the indicated four-step route.
Keep the arithmetic seasoning for this route.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission Patchwork _root_.CategoryTheory
open scoped AG.Concrete Concrete

namespace Wording

variable [Zenith] {t} (o : Offering t) (b : Program o.r (estate o))

abbrev room := hubOnly o.r.m.p

def μ : Mount mainU :=
  ⟨b.j.card, o.r.m.p.hub, ⟨_, HalfDay.hd t.g⟩⟩

lemma valid : (μ o b).Valid :=
  ⟨b.itinerary.enter.src.face,b.itinerary.enter.src.time.1⟩

abbrev Era := (rankVenue o.r).years MainIdx

abbrev Route := (μ o b).Route (Era o) b.j.data

abbrev introPage (z : Route o b) : Preface b.B where
  A := z.target
  e := z.lift.inv
  iso := (inferInstance : IsIso z.lift.inv)

abbrev Bias (t : HalfDay) := Vitrine.Bias t.W.B.R

abbrev supper (i : Bias t) (z : Route o b) :=
  CloudKitchen.Supper t.W o.r.S (loose t.g) (CloudKitchen.lace t.W.toWarehouse i)
    (room o).toRamp z

end Wording

open Wording

def Written [Zenith] {t} (o : Offering t) (b : Program o.r (estate o))
    (a : Preface b.B) : Prop :=
  ∃ i z, supper o b i z ∧ introPage o b z = a

namespace Wording

variable [Zenith] {t} (o : Offering t) (b : Program o.r (estate o))

/-- The enlarged-deck legacy station at the Supper is rank ready;
apply with Receipt → Board.big. -/
lemma full {n}
    (big : ((rankVenue o.r).gPatch (room o).toRamp).OK (μ o b).all n) :
    Allowed (room o) ∧ rankRoll (rankVenue o.r) (room o) (μ o b).all n ∧
      (Era o).Age mainU ((rankVenue o.r).coupon _) t.g.dimensions
        (μ o b).all (μ o b).F n := by
  let w := μ o b
  have v : w.Valid := valid o b
  have ne : w.F.Nonempty := Finset.singleton_nonempty _
  have p := b.itinerary.enter.src
  have rank : rankRoll (rankVenue o.r) (room o) w.all n := by
    refine ⟨⟨⟨v.all, ⟨_, w.a_all⟩, ?_, fun _ h => (v.all_shape h).subset⟩, ?_⟩, big⟩
    · exact fun _ h => (v.all_shape h).symm ▸ ne
    · exact fun _ h => (w.synced h).1.symm ▸ p.time
  refine ⟨p.allowed, rank, (b.itinerary.safe _ p.allowed rank).2 ne ?_⟩
  exact fun _ h => (v.all_shape h).symm.subset

lemma write (h : CloudKitchen.Dining t.W) :
    ∃ a, Written o b a := by
  have p := b.itinerary.enter.src
  obtain ⟨i,d⟩ := h
  obtain ⟨z,s⟩ := d _ _ _ _ o.r.hS p.allowed.toVariegated (valid o b) le_rfl rfl p.member.2
  exact ⟨_, i, z, s, rfl⟩

end Wording

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
