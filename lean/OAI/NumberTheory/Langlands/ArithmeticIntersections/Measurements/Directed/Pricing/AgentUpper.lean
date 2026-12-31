module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

/-!
# Price bound for one agent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L : Label I}

lemma Offer.Win.lt {x : Offer C H L} {z u} (h : x.Win w z) (l : x.Legal w.t w.k)
    (e : w.b.call x.src x.tgt x.total u = 0) : z < u + x.bill := by
  by_contra! g
  have a := w.law.anti (l.safe h.balance) (le_sub_iff_add_le.mpr g)
  rw [e] at a
  exact h.pos.not_ge a

lemma agent_click_neg {x} {p : Info L} {ε z} (h : (agent w x p).Click ε z) :
    z < 0 := by
  obtain ⟨S,_,_,⟨g,hg,_,rfl⟩,win⟩ := h
  have l := hg.legal w.k x
  have clean : w.b.clean _ _ (g.offer C x).total := by
    refine w.clean_pure hg.src hg.tgt win.balance x.1 _ fun i => ?_
    let := Fintype.ofFinite ((S ×ₗ L) i)
    rw [Offer.total,finsum_eq_sum_of_fintype]
    exact Box.Pure.sum fun _ _ => ⟨_,rfl⟩
  have r : g.rate = 0 := l.toValid.rate_zero win.balance
  have b : (g.offer C x).bill = 0 := mul_eq_zero_of_right _ r
  exact (win.lt l clean).trans_eq ((zero_add _).trans b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
