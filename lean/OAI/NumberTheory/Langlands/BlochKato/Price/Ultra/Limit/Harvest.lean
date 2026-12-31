module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.Eval
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-!
# Harvesting witnesses

We use rooms rich in local normalized witnesses. Here is the
basic lemma: if the inputs to an ultralimit have such witnesses for a
fixed test, then the coordinate of the profile carries through to the
limit room exactly, as does existence of witnesses.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology

namespace Ultra.Limit

variable {k I J : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  {U : Ultrafilter J} {C : J → Room k s} {D : Room k s}
  (L : Limit U C D)

include L

/-- One direction is automatic by representatives. -/
public lemma le_limit {t : Test k I} (ht : t.On s)
    {r : ℝ} (lim : Tendsto (fun j => (C j).profile t) U (𝓝 r)) :
    D.profile t ≤ r := by
  have nn : 0 ≤ r := ge_of_tendsto' lim fun j => (C j).profile_nn t
  apply D.profile_le_of_eval ht nn
  intro v
  choose z hz using fun i => L.repr (v i)
  have go P := L.price (L.eval (z := fun j i => z i j) P hz)
  exact le_of_tendsto_of_tendsto' (go t.P) (lim.mul (go t.Q)) fun j =>
    (C j).eval_le_profile ht _

lemma harvest {t : Test k I} (ht : t.On s) (p : Finset I)
    (ae : ∀ᶠ j in U, (C j).Attains t p) :
    Tendsto (fun j => (C j).profile t) U (𝓝 (D.profile t)) ∧ D.Attains t p := by
  classical
  obtain ⟨A, m, att⟩ := ae.exists_mem
  unfold Room.Attains at att
  choose! z hz norm val using att
  have live : ∀ᶠ j in U, ∀ i, (C j).Lives p (z j i) :=
    eventually_of_mem m hz
  obtain ⟨v, hv, read⟩ := L.witness live (Q := t.Q) fun a => by
    filter_upwards [m] with j hj
    exact ((C j).eval_entry_le ht.2 a (z j)).trans (norm j hj).le
  have den : D.h (D.eval t.Q v) = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (L.price (read _ le_rfl)) tendsto_const_nhds
      (eventually_of_mem m norm)
  have num : Tendsto (fun j => (C j).profile t) U (𝓝 (D.h (D.eval t.P v))) :=
    (L.price (read _ t.spans)).congr' (eventually_of_mem m val)
  have eq : D.h (D.eval t.P v) = D.profile t := by
    refine le_antisymm ?_ (L.le_limit ht num)
    simpa [den] using D.eval_le_profile ht v
  rw [eq] at num
  exact ⟨num, v, hv, den, eq⟩

/-- If each test (with nonzero denominator) is attained by a
normalized witness on a fixed patch in almost all rooms, then the
limit room realizes the limit profile. -/
public lemma harvest_profile
    (att : ∀ t : Test k I, t.On s → t.Q ≠ 0 →
      ∃ p : Finset I, ∀ᶠ j in U, (C j).Attains t p) :
    Tendsto (fun j => (C j).profile) U (𝓝 D.profile) := by
  rw [tendsto_pi_nhds]
  intro t
  by_cases h : t.On s
  · by_cases z : t.Q = 0
    · simp only [Room.profile_zero_Q _ z]
      exact tendsto_const_nhds
    obtain ⟨p, hp⟩ := att t h z
    exact (L.harvest h p hp).1
  simp only [Room.profile, ite_eq_right h]
  exact tendsto_const_nhds

end Ultra.Limit
end OAI.NumberTheory.Langlands.BlochKato.Price
