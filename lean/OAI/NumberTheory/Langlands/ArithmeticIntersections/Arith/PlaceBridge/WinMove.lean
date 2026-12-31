module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Through passage: comparison and slide arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


namespace PlaceBridge

variable {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  (q : Bridge p A B)

theorem mor_windowSlide (m : GoodModel p) (a b c d : ℝ) :
    (br.windowFrame m a b).mor (br.windowFrame m c d)
      (fun i => (v i).windowSlide a b c d) = w.windowSlide a b c d := by
  by_cases h : a ≤ c ∧ b ≤ d
  · apply (w.windowProj_epic a b).cancel.mp
    rw [w.windowProj_slide h.1 h.2, ← br.mor_windowProj m, ← GoodBridge.mor_seq,
      ← br.mor_step, ← Bridge.good_mor _ _ m, ← br.mor_windowProj m, ← GoodBridge.mor_seq]
    simp only [Place.windowProj_slide _ h.1 h.2]
  · simp only [Place.windowSlide, ite_eq_right h]
    exact GoodBridge.mor_zero _ _

variable [GoodModelAPI]

theorem mor_slide (a b c d : ℝ) :
    br.mor q q (fun i => (v i).slide a b c d (A i).obj) =
      w.slide a b c d B.obj := by
  let r := q.good p.model
  exact (r.mor_tMap (br.windowFrame _ a b) r (br.windowFrame _ c d) (fun _ => aid _)
    (fun i => (v i).windowSlide a b c d)).trans (by
      rw [GoodBridge.mor_aid,mor_windowSlide]; rfl)


theorem win_push_slide (a b c d) (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    br.win q c d (fun i => ((v i).slide a b c d _).push (X i)) =
      (w.slide a b c d _).push (br.win q a b X) := by
  rw [br.win_push q, mor_slide]

theorem win_pull_slide (a b c d) (X : ∀ i, Sb ((v i).reduce c d (A i).obj)) :
    br.win q a b (fun i => ((v i).slide a b c d _).pull (X i)) =
      (w.slide a b c d _).pull (br.win q c d X) := by
  rw [br.win_pull q q, mor_slide]

variable {B' : S.Bundle}

theorem mor_comp (r : Bridge p A B') (a b) :
    br.mor q r (fun i => aid ((v i).reduce a b (A i).obj)) =
      (w.reduce a b).map (q.comp r).hom := by
  rw [Bridge.comp_hom, ← mor_reduce br]
  simp

theorem mor_to_via (e : IsoA B.obj B'.obj) (a b) :
    br.mor q (q.via e) (fun i => aid ((v i).reduce a b (A i).obj)) =
      (w.reduce a b).map e.hom := by
  rw [mor_comp,Bridge.comp_via]

theorem win_via (e : IsoA B.obj B'.obj) (a b) (X) :
    br.win (q.via e) a b X =
      ((w.reduce a b).map e.hom).push (br.win q a b X) := by
  rw [← br.mor_to_via q e, ← br.win_push]
  simp only [Mor.aid_push]

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
