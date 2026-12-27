module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Venue.VenueStable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Relay

/-!
# Detection for venues

A venue passes the one-band top cohomology detection test on large
insertions. This is `Venue.Rich.detect`, here applied to the composite venue.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Venue

open SharedCat

variable {C : Context} {cat : Type*} [Category* cat]
variable [Abelian cat] {p : Site} {Y : Primary}
variable {D E : Backdrop C} {A : Set ℝ}
variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)

private def onward {t : Type*} [Category* t] [Abelian t]
    (F : cat ⥤ t) [F.Additive] :
    Venue D E A y (X.post F) :=
  { g with
    F := g.F ⋙ F
    additive := inferInstance
    tag := fun hi => ⟨(g.tag hi).over,F.mapIso (g.tag hi).chart⟩
    move := fun e hi hj => ⟨(g.move e hi hj).over,by
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp,← F.map_comp,(g.move e hi hj).comm]⟩
    outside := fun i hi => F.map_isZero (g.outside i hi) }

public theorem rescue : Rescue g.stable.toStrong A := by
  intro v q _ h J e he c a ha
  let w : Rich p A q J := ⟨e, he, h⟩
  obtain ⟨l,m⟩ := w.detect (g.onward IP.const) v ha
  exact ⟨l,m J.card le_rfl⟩

end BSD.P4.Rect.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
