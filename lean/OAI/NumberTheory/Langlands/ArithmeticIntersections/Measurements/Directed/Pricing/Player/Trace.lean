module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tickets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer.Gather

/-!
# Contracting over tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L K T : Label I}

abbrev squash (x : Offer C H (T ×ₗ L ×ₗ K)) : Offer C H (T ×ₗ L) :=
  (x.pull (K := (T ×ₗ L) ×ₗ K) fun _ l => (l.1.1,l.1.2,l.2)).sum

/-- Simulation after summing out an extra ticket. -/
def Forgets (P : Player w (L ×ₗ K)) (Q : Player w L) :=
  ∀ ⦃T⦄ ⦃x : Offer C H (T ×ₗ L ×ₗ K)⦄, P.permits x →
    ∃ y, Q.permits y ∧ (squash x).Twin w y

namespace Forgets
variable {P : Player w (L ×ₗ K)} {Q : Player w L} {ε z : ℝ}

lemma click (h : P.Forgets Q) (a : P.Click ε z) : Q.Click ε z := by
  obtain ⟨S,s,x,px,win⟩ := a
  obtain ⟨_,py,t⟩ := h px
  refine ⟨_,s,_,py,t.win ((P.legal px).pull _).sum (Q.legal py) ?_⟩
  rw [squash, Offer.win_sum_iff]
  exact (x.win_equiv (K := (S ×ₗ L) ×ₗ K) (fun _ => Equiv.prodAssoc ..)).mpr win

lemma mul (h : P.Forgets Q) (R : Player w L) :
    (P * R.pull (fun _ => Prod.fst)).Forgets (Q*R) := by
  rintro T _ ⟨x,_,px,⟨y,py,rfl⟩,rfl⟩
  obtain ⟨_,pu,t⟩ := h px
  let x' := x.pull (K := (T ×ₗ L) ×ₗ K) fun _ l => (l.1.1,l.1.2,l.2)
  refine ⟨_,pu.mul py,?_⟩
  change (x'.pair (y.pull fun _ => Prod.fst)).sum.Twin w _
  rw [Offer.sum_pair]
  exact t.pair (R.legal py).twin

lemma hit (h : P.Forgets Q) (a : P.Hit ε z) : Q.Hit ε z := by
  have g := h.mul (poker w L)
  rw [poker_pull] at g
  exact g.click a

lemma attain (h : P.Forgets Q) (a : P.Attain z) : Q.Attain z :=
  fun _ _ e u => h.hit (a e u)

lemma pull (h : P.Forgets Q) (f : T.Arr L) :
    (P.pull (K := T ×ₗ K) fun i l => (f i l.1,l.2)).Forgets (Q.pull f) := by
  rintro S _ ⟨_,px,rfl⟩
  obtain ⟨_,py,t⟩ := h px
  exact ⟨_,py.pull f,t.pull (K := S ×ₗ T) (fun i l => (l.1,f i l.2))⟩

end Forgets

/-- Constant player. -/
def frozen {x : Offer C H L} (h : x.Legal w.t w.k) : Player w L where
  permits y := y = x.pull (fun _ => Prod.snd)
  legal := by rintro _ _ rfl; exact h.pull _
  adapt := by rintro _ _ _ rfl _; rfl

lemma frozen_pull {x : Offer C H L} (h : x.Legal w.t w.k) (f : K.Arr L) :
    (frozen h).pull f = frozen (h.pull f) := by
  apply Player.ext
  intro _ _
  exact ⟨by rintro ⟨_,rfl,rfl⟩; rfl, by rintro rfl; exact ⟨_,rfl,rfl⟩⟩

lemma attain_day {P : Player w L} {x : Offer C H (Label.one ×ₗ L)}
    (px : P.permits x) {z} (win : x.Win w z) : P.Attain z :=
  fun _ _ he h => Click.hit ⟨_,(small_one w.t).slack he, _,px,
    win.mono (P.legal px) h.le⟩

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
