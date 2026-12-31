module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Step
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Gain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Place

/-!
# Finiteness and structural cap

Move ordinary agents to one location; combine vertical gain bound
and temporal bill bound. Gives the jobs cap seams.
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Real
open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L : Type} [Finite L] {P Q : Ports C} {f : L → Mor P.obj Q.obj}

namespace Caps

lemma Gain.cap [TableLaw w] {c} {x y z r : ℝ}
    (gain : Gain w.t w.k P Q f c x y z) (s : ℝ)
    (bill : ∀ {S}, Small w.t S 1 → ∀ {u v : Offer C H (S ×ₗ words w.t L)},
      (job w P Q f).permits u → (agent w (0,s) ⊥).permits v →
      ∀ {h}, (u.pair v).Win w h → (u.pair v).bill ≤ r) :
    (job w P Q f * agent w (0,s) ⊥).Cap (x+(y+z)+r) := by
  intro t a
  by_contra! lt
  obtain ⟨_,small,_,⟨_,_,u,v,rfl⟩,win⟩ := a.direct one_pos lt
  have safe := (((job w P Q f).legal u).pair ((agent w _ _).legal v)).safe win.balance
  have h := gain.zero (u.mul v) win.balance
  have b := bill small.small u v win
  exact win.pos.not_ge ((w.law.anti safe (by linarith only [b])).trans h.le)

lemma cap [TableLaw w] {c x y z r}
    (gain : Gain w.t w.k P Q f c x y z) (bill : Bill w P Q f r)
    (D : Desk (H × ℝ) (words w.t L)) :
    (job w P Q f * D.play w).Cap
      (x + (y+z) + r + log (Nat.card L) * D.toll w.g (0,0)) := by
  intro _ a
  refine sub_le_iff_le_add.mp (gain.cap 0 ?_ _
    (Desk.collapse (small_words ..) (0,0) a))
  intro _ small u _ p q _ win
  have b := bill small p ((agent w _ _).legal q) win
  obtain ⟨m,_,_,rfl⟩ := q
  change u.bill + 0*m.rate ≤ r
  simpa

end Caps

public theorem uniformCaps [Tables]
    (routes : ∀ w : World I C H, Routes w)
    (t : Timer I) (k : Kit C) (g : Gap H) :
    UniformCaps t k g := by
  intro P Q hp hq L _ f hf D
  obtain ⟨x,y,z,gain⟩ := Caps.gain t hp hq f
  obtain ⟨r,bill⟩ := Caps.curb t k g hf
  exact ⟨x + (y+z) + r + log (Nat.card L) * D.toll g (0,0),
    fun b law wire => Caps.cap gain (bill b law wire (routes _)) D⟩

public theorem freeCap (w : World I C H) [TableLaw w] : FreeCap w := by
  intro P Q a b s c p q L _ f h
  have gain := Caps.gain_free w.t a b (fun i => (p i).2) (fun i => (q i).2) h
  rw [show (0 : ℝ) = 0+(0+0)+0 by simp]
  refine gain.cap s ?_
  intro _ _ _ _ u v _ win
  have e := (((job w P Q f).legal u).pair ((agent w _ _).legal v)).toValid.rate_zero win.balance
  obtain ⟨x,y,hx,hy,rfl⟩ := u
  obtain ⟨m,_,_,rfl⟩ := v
  change x.rate + y.rate + m.rate = 0 at e
  change x.bill + y.bill + s*m.rate ≤ 0
  rw [hx.bill_eq (fun i => (p i).1),hy.bill_eq (fun i => (q i).1),
    ← mul_add,← mul_add,e,mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
