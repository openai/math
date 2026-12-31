module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Riser
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-! # Regular doubling trails -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {E : Engine B} {d : PosReal}
  {A U C : Lab finiteKit}
  {x : State (replica d E.X) A} {y : State (replica d E.X) U}
  {a b : ℝ} {u : RepSeq E.X A} {v : RepSeq E.X U}
  {σ τ : ℕ → ℝ}

/-- A controlled trail that simply doubles after a finite stage. -/
structure Trail (E : Engine B) (x : State (replica d E.X) A) (u : RepSeq E.X A) : Prop where
  riser : ∃ a σ, E.Riser x a u σ
  step : ∀ᶠ n in atTop, (∃ c, Still E.free (u n) c) ∧ u (n+1) = repNext (u n)

variable [ReplicaAPI]

private lemma trail_further (D : Sharp E.free)
    {n : ℕ} {z : State E.X (rep n A)} (hz : Still E.free z a) (d : PosReal) :
    E.Trail (repEmbed d z) (repFurther z) := by
  let c := repScale d n * a
  let σ (m) := c / repScale d m
  have s (m) (hm : n ≤ m) : Still E.free (repFurther z m) (σ m) := by
    induction m, hm using Nat.le_induction with
    | base =>
      simpa [repFurther_self, σ, c, (repScale_pos d n).ne'] using hz
    | succ m hm ih =>
      have w : σ (m+1) = √2 * σ m := by simp [σ, repScale_succ, div_eq_mul_inv]; ring
      rw [repFurther_succ _ hm,w]
      exact D.double ih
  refine ⟨⟨c,σ,repTo_further .., UFrame.omega_le_atTop
    ((eventually_ge_atTop n).mono s), ?_⟩, ?_⟩
  · exact tendsto_const_nhds.congr (fun m => (mul_div_cancel₀ c (repScale_pos d m).ne').symm)
  · exact (eventually_ge_atTop n).mono fun m hm => ⟨⟨_,s m hm⟩, repFurther_succ _ hm⟩

theorem dense_trail (D : Sharp E.free) (d : PosReal) (A : Lab finiteKit) :
    Dense {x : State (replica d E.X) A | ∃ u, E.Trail x u} := by
  intro x
  have l := repTo_realizer x
  apply isClosed_closure.mem_of_tendsto l.tendsto
  apply Eventually.of_forall
  intro n
  let z := repRealizer x n
  let f := (E.free (rep n A)).mix 1 1
  have k := f.tendsto_prox_zero_of_closure (x := z) (by
    rw [show f.dom = _ from DegreePair.mix_dom ..]; exact D.law.dense _ z)

  have c : Continuous (fun w : State E.X (rep n A) => repEmbed d w) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_, (repScale_pos d n).le⟩)
      (fun _ _ => (dist_repEmbed ..).le)).continuous
  apply mem_closure_of_tendsto ((c.tendsto z).comp k)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨_,trail_further D (still_of_mix D.law (f.slopeLe_prox ht z)) d⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine
