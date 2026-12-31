module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Lower

/-!
Rounding and thus comparison with the semantic sensor state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {c : ℕ → LocalScene p N}
variable (X : Reel r t a rte c)
open Wind

variable [Engine] [Nontrivial N]

omit [Nontrivial N] in
private lemma install {c : LocalScene p N} {m n} (x : Run r t a c m n)
    {s : State c.D.data L} {b : ℝ} (h : x.net ≤ s.val.shift ↑(b/2))
    (h' : s.val ≤ x.net.shift ↑(b/2)) :
    Spend c s.val Kit.empty x.kit b := by
  have hu := mul_le_mul_right h s.val
  have hl := mul_le_mul_right h' s.val
  simp only [Run.net, Probe.mul_shift, Probe.shift_shift, State.mul_self] at hu hl
  refine Bounded.spend (x := x.fare - b/2) (y := x.fare + b/2)
    (Bounded.of_empty x.kit_good ?_ ?_) (by linarith)
  · rw [Probe.shift_le_iff,← EReal.coe_neg,neg_sub,sub_eq_add_neg,add_comm,EReal.coe_add]
    exact hl
  · have k := (Probe.shift_le_iff _).mp hu
    rwa [Probe.shift_shift,← EReal.coe_neg,neg_neg,add_comm, ← EReal.coe_add] at k

variable [ProfileAPI] [Nonempty J]

lemma achieves {S : ∀ k, State (c k).D.data L}
    (h : Probe.Approx mix X.net (fun k => (S k).val)) :
    Goal r t a (⊥ : World (stateStage tail_mix c S)) := by
  refine (X.win rfl).of_free X.hr ?_
  intro b hb
  filter_upwards [h.le _ (half_pos hb),h.ge _ (half_pos hb)] with k h₁ h₂
  exact install (X.x k) h₁ h₂

lemma compare (T : ∀ k, State (c k).D.data L)
    (ht : ∀ k, r.index a (c k) L ≤ T k)
    (goal : ∀ S, Goal r t a (⊥ : World (stateStage tail_mix c S)) ↔ State.Free mix S T) :
    Probe.Approx mix X.net (fun k => (T k).val) := by
  have up := X.net_le ht ((goal T).mpr (.refl ..))
  have pt (l) : ∀ᶠ k in mix, (X.net k).point l ≠ ⊤ := by
    filter_upwards [up _ one_pos] with k hk
    exact Probe.point_ne_top_of_shift hk (by simp)
  obtain ⟨S,hS⟩ := Probe.approx_state X.net_lower X.net_mul pt
  exact ⟨up,(Probe.weakLE_state.mpr ((goal S).mp (X.achieves hS))).trans hS.ge⟩

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
