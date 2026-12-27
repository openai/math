module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Puffs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Signal

/-!
# Division supplies Good on the Shore
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth OpenPort

variable {R : Realization}

lemma Breezy.good {X : Shore R} (b : Breezy X) : Good X := by
  obtain ⟨c,d⟩ := b.full
  have i (q : ℝ) (hq : 0 ≤ q) v : IsIso (riseL X v hq) := by
    rw [riseL,X.litStep]
    exact d.step_iso X.play hq v
  refine ⟨?_,i,?_⟩
  · intro q hq s hs a
    rw [riseY,X.litSlot]
    exact d.quotient_iso X.play hs (X.clean _ s a hs) (X.clean _ s a hs) hq
  · intro q hq v hv
    have := i q hq v
    obtain ⟨g,fg,drop⟩ := d.outBack X.play hq hv
    have eq : riseL X v hq ≫ g = 𝟙 _ := by rw [riseL,X.litStep]; exact fg
    rw [IsIso.inv_eq_of_hom_inv_id eq]
    intro y x e
    simpa using! drop e


lemma Breeze.runs {I : Type} {u b q r : I → ℝ} {X : I → Shore R}
    {v : I → Place ℚ}
    (h : Breeze u X) (mb : Poly u b) (mq : Lin b q) (mr : Lin b r)
    (mv : Moderate u fun i => Place.sizeR (v i)) (e : q ≤ r)
    (g : ∀ i, litL ((X i).sea (r i)) (v i) ⟶ litL ((X i).sea (q i)) (v i))
    (fg : ∀ i, riseL (X i) (v i) (e i) ≫ g i = 𝟙 _) :
    Runs u b 0 0 fun i => (g i).mat := by
  obtain ⟨c,d⟩ := h.divisible
  refine ⟨fun i => XTide.label c (r i), ⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · exact (ExpLin.const _ 1).max ((ExpLin.const _ c).mul mr.exp)
  · exact d.price h.tame.play (mb.trans mq.poly) (mb.trans mr.poly) e mv g fun i => by
      have := fg i
      rw [riseL, litStep] at this
      exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
