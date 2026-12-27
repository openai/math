module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Run.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Stage.Harmony

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
open P2 Tune

section
open Log Short Response
variable {R : Realization} [R.World] {α : Type} {b : Budget α}
variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)
variable (F : N.toModelPlan.Forest)

private lemma duo (h : ∀ i, (F.plan N.toModelPlan).Allows (W i)) :
    ∃ d : P.Duo, ∀ i, (F.plan N.toModelPlan).Allows (d.A i) := by
  let M := F.plan N.toModelPlan
  let U (a : Ax) (i : α) : AxBlock ℝ Unit := {
    k := ⟨fun _ => (W i).k a,fun _ _ _ => Subsingleton.elim ..⟩
    s := M.pool ((W i).k a)
    mem := fun _ => M.mem_pool _ }
  have ok (a i) : M.Allows (U a i) := ⟨fun _ => (h i).mem a, by intros; exact Set.Subset.rfl⟩
  have pad : Foyer (U y) (U x) W := {
    spare i := ⟨(h i).pool y,fun _ => rfl⟩
    active i := ⟨(h i).pool x,fun _ => rfl⟩
    disjoint i := M.pool_disjoint ((h i).mem y) ((h i).mem x) ((W i).k.injective.ne y_ne_x) }
  exact ⟨⟨_, _, pad, fun i => F.allows (ok x i), fun i => F.allows (ok y i)⟩, ok x⟩

end

public theorem edgeSeeds {R : Realization} [R.World] (N : Model R)
    (ht : plus ∈ N.alphabet) (F : N.toModelPlan.Forest)
    (e : Response.Chord) (v₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ e.Seeds N.catalog (F.plan N.toModelPlan).Allows v₀ K := by
  obtain ⟨t,rfl,rfl,eq⟩ := Rhythm.choose e v₀ (10 + 10 * N.cost plus + 1)
  refine ⟨t.K,t.K_nonneg, ?_⟩
  intro r hr α b hb W h ax c u v l _ hu hv hl
  have high := eq.ge.trans (t.covers.trans (t.v_le_K.trans hr))
  obtain ⟨m, -, rfl⟩ := CoverM.Stage.encloses ht zero_lt_one high
  let P : Stage N b W :=
    ⟨t, by rw [eq]; linarith [N.cost_nonneg plus], hb, ax, c, m, hr⟩
  obtain ⟨d,ha⟩ := duo P F h
  obtain ⟨g⟩ := (d.solo.goal F ha).comparator
  obtain ⟨f⟩ := d.bridge g
  obtain rfl : u = P.short := Subtype.ext hu
  obtain rfl : v = P.mid := Subtype.ext hv
  obtain rfl : l = P.long := Subtype.ext hl
  exact P.retune (P.highSeed f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
