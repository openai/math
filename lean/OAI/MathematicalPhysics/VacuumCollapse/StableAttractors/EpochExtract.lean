module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams

/-!
# Extracting fixed parameters for Theorem "Local attraction"

Usual validity of the construction combined with the timing of the
choice of the interval of rates (`Early`) gives the nested quantifiers.
Indeed the hierarchy is implemented as a game: at each step
we can still prescribe the parameter to be any sufficiently large value.
An additional pair of reals is completely unconstrained.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

namespace Epoch

private def play (a : (i : ℕ) → Past i → Raw) (i : ℕ) : Raw :=
  a i (fun j _ => play a j)
termination_by i

public theorem obeys_some (s : Schedule) : ∃ p, Obeys s p := by
  refine ⟨⟨play fun i ps => (s i ps, 0, 0)⟩, fun i => ?_⟩
  unfold past
  simp only [raw]
  conv_rhs => rw [play]

private def Same (k : ℕ) (q p : Epoch) : Prop :=
  ∀ i, i < k → @raw q i = @raw p i

-- Given agreement through stage k-1 with p, past behavior
-- is unaffected. Change the stage k move freely above the bound;
-- resume obeying the schedule from there on.

private theorem obeys_next (s : Schedule) (p : Epoch) (hp : Obeys s p)
    (k : ℕ) (b : Raw) (hb : s k (@past p k) ≤ b.1) :
    ∃ q, Obeys s q ∧ Same k q p ∧ @raw q k = b := by
  let a : (i : ℕ) → Past i → Raw := fun i ps =>
    if i < k then @raw p i else if i = k then b else (s i ps, 0, 0)
  let q : Epoch := ⟨play a⟩
  have step (i : ℕ) : @raw q i = (if i < k then @raw p i else
      if i = k then b else (s i (@past q i), 0, 0)) := by
    change play a i = _
    rw [play]
    rfl
  have prev {i : ℕ} (h : i ≤ k) : @past q i = @past p i := by
    funext j hj
    exact (step j).trans (ite_eq_left (lt_of_lt_of_le hj h))
  refine ⟨q, fun i => ?_, fun i hi => (step i).trans (ite_eq_left hi),
    (step k).trans (by simp)⟩
  rw [step]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [ite_eq_left h, prev h.le]
    exact hp i
  · rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl, prev le_rfl]
    exact hb
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne']

private theorem Same.num {k : ℕ} {q p : Epoch} (h : Same k q p)
    (i : ℕ) (hi : i < k) : @num q i = @num p i :=
  Early.num hi _ _ h

private theorem next_num (s : Schedule) (p : Epoch) (hp : Obeys s p) (k : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∃ q, Obeys s q ∧ Same k q p ∧ @num q k = n := by
  let b := s k (@past p k)
  refine ⟨b.1 + 1, fun n hn => ?_⟩
  obtain ⟨q, hq, h, r⟩ :=
    obeys_next s p hp k ((n-1, b.2), 0, 0)
      (show b ≤ (n-1, b.2) from ⟨show b.1 ≤ n-1 by omega, le_rfl⟩)
  refine ⟨q, hq, h, ?_⟩
  rw [num, r]
  exact Nat.sub_add_cancel (by omega : 1 ≤ n)

end Epoch

namespace Ep

open Epoch

/-- Extraction with the local attraction theorem's quantifier order.
Take x to be the open interval. -/
public theorem extractM {Z : Sort*} (R : ℕ → ℕ → Z → ℝ → ℝ → Prop) (x : [Epoch] → Z)
    (h : Early challenge_stage x)
    (valid : BySchedule (R preM J x challenge tol)) :
    ∃ m₀, ∀ m ≥ m₀, ∃ j₀, ∀ j ≥ j₀, ∃ z, ∀ κ δ, 0 < δ → R m j z κ δ := by
  obtain ⟨s, hs⟩ := valid
  obtain ⟨v, hv⟩ := obeys_some s
  obtain ⟨m₀, hm₀⟩ := next_num s v hv preM_stage
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨u, hu, _, mu⟩ := hm₀ m hm
  obtain ⟨j₀, hj₀⟩ := next_num s u hu J_stage
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨p, hp, hpu, jp⟩ := hj₀ j hj
  refine ⟨@x p, fun κ δ hδ => ?_⟩
  obtain ⟨q, hq, prev, rq⟩ :=
    obeys_next s p hp challenge_stage (s _ (@past p challenge_stage), κ, δ) le_rfl
  have mq : @preM q = m :=
    (prev.num preM_stage (by decide)).trans ((hpu.num preM_stage (by decide)).trans mu)
  have jq : @J q = j :=
    (prev.num J_stage (by decide)).trans jp
  have kq : @challenge q = κ := by rw [challenge, rq]
  have dq : @tol q = δ := by simp only [tol, rq, ite_eq_left hδ]
  have success : R (@preM q) (@J q) (@x q) (@challenge q) (@tol q) := hs hq
  rwa [mq, jq, kq, dq, show @x q = @x p from h q p prev] at success

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
