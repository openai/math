module

public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
import OAI.NumberTheory.Langlands.BlochKato.SR.FleetBind
import OAI.NumberTheory.Langlands.BlochKato.Wrapped
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.BlochKato.Eye.WeakBill
import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-!
# Hydration under replication

Choose fleets at each replicated plan through which hydration recovers
stage readings. Then bind these fleets using stage replication APIs.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Analysis.Langlands

open _root_.Filter _root_.MeasureTheory TimeGroup Lab EN SR WeakMean

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit} [ReplicaAPI]
  (E : Engine B) (d : PosReal)

lemma copies_strength (n) {σ : Script B.D A} (h : σ.Valid) (z) :
    repScale d n ^ 2 * E.strength (σ.copies n) z = (E.repl d).strength σ z := by
  rw [strength,Script.rel_copies,strength,← mul_pow, ← dist_repEmbed,
    repEmbed_zero,(h.rel_good z).repEmbed]
  rfl

variable {E d} [IsCone E.X] (l : E.rel.Law (kappa G)) (h : E.Iterated d)

include l h

private lemma readInc_weak (b : Bill (kappa G)) {σ : Script B.D A} (hs : σ.Valid)
    (x y : State (replica d E.X) A) :
    Weak UFrame.omega.ultra (fun _ => b)
      (fun n z => repScale d n ^ 2 *
        E.readInc (σ.copies n) (repRealizer x n) (repRealizer y n) z)
      ((E.repl d).readInc σ x y) := by
  obtain ⟨M,bdd⟩ := σ.rel_state_bounded (replica d E.X)
  have j (x : State (replica d E.X) A) :=
    h.rel.J_weak l b (repTo_realizer x) σ.measurable_rel.aemeasurable
      (.of_forall hs.rel_good) (.of_forall bdd)
  simp only [readInc,Script.rel_copies,mul_sub]
  exact (j y).sub (j x)

private lemma tank_repl {P : Plan (E.remote.repl d) A}
    (hp : P.Valid) {v} (hv : E.remote.RepRefs v P.rig)
    {F} (hf : ∀ n, E.Tank (P.below n (v n)) (repScale d n) (F n)) :
    (E.repl d).Tank P 1 (Fleet.bind (repUR d E.X A) F) where
  ready := by
    rw [one_pow,one_mul]
    exact Fleet.ready_bind (h.recovers hp hv) (Lower.of_tendsto (h.cost hp hv))
      (fun n => (hf n).ready)
  sees {f} g := by
    simp only [one_mul]
    refine Fleet.sees_bind (Bill.chosen _) ?_ (fun n => (hf n).sees g)
    intro x y
    simp only [mul_pow]
    obtain ⟨T,hT⟩ := f.bounded
    exact h.rel.δ_weak l (Bill.chosen _) (repTo_realizer x) (repTo_realizer y)
      g.continuous.measurable ((abs_nonneg _).trans (hT 1)) (fun z =>
        ⟨g.nonneg z,(le_abs_self _).trans (hT _)⟩)
  swims {f} g σ hs ho hw := by
    simp only [one_pow,one_mul]
    have hp' : Plan.Valid { P with rel := σ } := ⟨hs,hp.axis,ho,hp.axisOnly⟩
    refine Fleet.swims_bind (Bill.chosen _) (Lower.of_tendsto (h.cost hp' hv))
      (k := fun n x y z => repScale d n ^ 2 * E.readInc (σ.copies n) x y z)
      (readInc_weak l h _ hs) ?_
    intro n
    have k := (hf n).swims g (hs.copies n) (by rw [Script.relOnly_copies,ho])
      (hw.copies g.nonneg n)
    simp only [copies_strength _ _ _ hs] at k
    exact k

/-- A provenance predicate on mints can be preserved under replica
(at unit scale there; further unit changes can then be made by rescaling). -/
theorem tank_repl_of (C : Mint B.score (kappa G) id → Prop)
    (hy : ∀ {A} (P : Plan E.remote A), P.Valid → P.rel = 0 →
      ∀ c : ℝ, 0 < c → ∃ f, E.Tank P c f ∧ ∀ i, C (f.B i))
    (P : Plan (E.remote.repl d) A) (hp : P.Valid) (hz : P.rel = 0) :
    ∃ f, (E.repl d).Tank P 1 f ∧ ∀ i, C (f.B i) := by
  let v (n) : E.remote.Refs (rep n A) := fun i q => repRealizer (P.rig i q) n
  have hv : E.remote.RepRefs v P.rig := fun i q => repTo_realizer _
  choose F hf cf using fun n => hy (P.below n (v n)) (hp.below ..)
    (by change P.rel.copies n = 0; rw [hz, Script.copies_zero]) _ (repScale_pos d n)
  exact ⟨_, tank_repl l h hp hv hf, fun i => cf i.1 i.2⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine
