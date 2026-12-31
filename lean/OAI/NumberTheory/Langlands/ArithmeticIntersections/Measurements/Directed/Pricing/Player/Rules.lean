module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesAPI

/-!
# Passing to cut values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L K : Label I} {P Q : Player w L}
variable {z u : ℝ}

/-- Like Attain, but no poker is granted. -/
def Bid (P : Player w L) (z : ℝ) :=
  ∀ ⦃ε u⦄, 0 < ε → u < z → P.Click ε u

theorem Sim.bid (h : P.Sim Q) (a : P.Bid z) : Q.Bid z :=
  fun _ _ he hu => h.click (a he hu)

theorem Bid.mono (a : P.Bid z) (le : u ≤ z) : P.Bid u :=
  fun _ _ he hu => a he (hu.trans_le le)

theorem Bid.attain (a : P.Bid z) : P.Attain z :=
  fun _ _ he hu => (a he hu).hit

theorem Attain.bid (a : P.Attain z) : (P*poker w L).Bid z := a
theorem of_bid (a : (P*poker w L).Bid z) : P.Attain z := a

lemma ahead_of_click (h : ∀ (R : Player w L) {ε v}, (R*P).Click ε v → (R*Q).Click ε v) :
    P.Ahead Q := by
  intro R z a ε v he hv
  exact (Sim.right_comm ..).click (h _ ((Sim.right_comm ..).click (a he hv)))

theorem Sim.absorb_agent (x) {p q : Info L} (h : p ≤ q) :
    (agent w x p * agent w x q).Sim (agent w x p) := by
  simpa only [inf_of_le_left h] using agent_mul w x p q

variable [TableLaw w] {x : H × ℝ} {p : Info L}

theorem Bid.move (h : (P * agent w x p).Bid z) (y) {r} (s : Small w.t p.quotient r) :
    (P * agent w y p).Bid (z-r*w.g.dist x y) := by
  intro ε v he hv
  let f (d : ℝ) := v + (d+r)*w.g.dist x y
  have hf : Continuous f :=
    continuous_const.add ((continuous_id.add continuous_const).mul continuous_const)
  have hz : f 0 < z := by simpa only [f,zero_add] using lt_sub_iff_add_lt.mp hv
  have g := (gt_mem_nhds he).and (hf.continuousAt.eventually (gt_mem_nhds hz))
  obtain ⟨d,hd,hdε,k⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (g.filter_mono nhdsWithin_le_nhds)).exists
  change d < ε at hdε
  exact (TableLaw.move_click y s (h hd k)).mono hdε.le (by dsimp [f]; rw [add_sub_cancel_right])

theorem Attain.blind (a : P.Attain z) (y) :
    (P * agent w y ⊤).Bid z := by
  simpa only [zero_mul,sub_zero] using
    Bid.move (x := (0,0)) a.bid y (Info.small_top ..)

theorem blind_unpad (P : Player w L) (x) : (P * agent w x ⊤).Ahead P := by
  intro R z a
  have e := ((Sim.rassoc ..).attain a).blind x
  have h : (R * P * agent w x ⊤).Bid z :=
    ((Sim.assoc ..).trans ((Sim.absorb_agent x le_top).left _)).bid e
  have g := h.move (0,0) (Info.small_top ..)
  rw [zero_mul,sub_zero] at g
  exact g


theorem Attain.direct (a : (P * agent w x p).Attain z) :
    (P * agent w x p).Bid z :=
  ((Sim.assoc ..).trans ((Sim.absorb_agent x le_top).left _)).bid (a.blind x)

theorem split_agent (m : Modest w.t L) (x) (p q : Info L) :
    (agent w x (p ⊓ q)).Ahead (agent w x p * agent w x q) :=
  ahead_of_click fun _ => TableLaw.split_click m

theorem split_stack (m : Modest w.t L) (x) {a b} (ab : a ≤ b) (p q : Info L) :
    (stacked w x a b p q).Ahead (agent w (x,a) p * agent w (x,b) q) :=
  ahead_of_click fun _ => TableLaw.stack_click m ab

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
