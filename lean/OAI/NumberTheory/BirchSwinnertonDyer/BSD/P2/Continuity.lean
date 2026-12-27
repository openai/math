module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.UL

/-!
Passing the entropy law by levels at continuity scores.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat Filter Topology
open Score

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, MetricSpace (L i)] [∀ i, LengthLattice (L i)] [∀ i, CompleteSpace (L i)]
variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
variable {φ : BoundedLatticeHom (∀ i, L i) K} {α : Type*}
variable {x : α → ∀ i, Score (L i)} {y : α → Score K}

open MeasureTheory in
lemma Score.dense_regular (f : Score K) : Dense {x | ContinuousAt f.level x} := by
  apply Measure.dense_of_ae (μ:=volume)
  have anti : Antitone (size ∘ f.level) :=
    fun _ _ h => size_strictMono.monotone (f.antitone h)
  have ae : ∀ᵐ x, ContinuousAt (size ∘ f.level) x :=
    ae_iff.mpr (anti.countable_not_continuousAt.measure_zero _)
  filter_upwards [ae] with x hx
  have e : size (f.level x) = size (f.strict x) :=
    tendsto_nhds_unique (hx.tendsto.mono_left nhdsWithin_le_nhds)
      (continuous_size.continuousAt.tendsto.comp (f.tendsto_level_right x))
  apply (f.continuousAt_level_iff x).mpr
  symm
  exact (f.strict_le_level x).eq_or_lt.resolve_right (fun h => (size_strictMono h).ne e.symm)

lemma EntropyLaw.limit_scaled {l : Filter I} [l.NeBot]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ z, Tendsto (fun i => w i * size (z i)) l (𝓝 (size (φ z))))
    (h : ∀ a, Tracks φ (x a) (y a))
    (b : ∀ᶠ i in l, EntropyLaw (fun a => x a i)) :
    EntropyLaw y := by
  choose t _ reg lim using fun e : Term α => (e.eval y).dense_regular.exists_seq_strictMono_tendsto 0
  let cut n e := (Term.eval e y).level (t e n)
  let lvl n e i := (Term.eval e (fun a => x a i)).level (t e n)
  have eq (n e) : φ (lvl n e) = cut n e := by
    have tr := Tracks.eval h e
    apply le_antisymm (tr.le_level _)
    rw [(Score.continuousAt_level_iff _ _).mp (reg e n).2]
    exact (tr.strict_le _).trans (OrderHomClass.monotone φ (fun i => strict_le_level ..))
  have at_n (n) : EntropyIneq fun A => size (A.inf (cut n)) := by
    have pull (A) : Finset.inf A (cut n) = φ (A.inf (lvl n)) := by
      rw [map_finset_inf, ← funext (eq n)]
      rfl
    simp_rw [pull]
    refine EntropyIneq.of_tendsto (fun A => hs (A.inf (lvl n))) ?_
    filter_upwards [b] with i bi
    simp_rw [Finset.inf_apply]
    exact (bi.sectors _ (fun e => IsSensor.level _ e (t e n))).mul (hw i)
  refine .of_terms (EntropyIneq.of_tendsto (F:=atTop) ?_ (.of_forall at_n))
  intro A
  exact continuous_size.continuousAt.tendsto.comp (Tendsto.finset_inf_nhds_apply
    (fun e _ => ((e.eval y).tendsto_level_left 0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨lim e,.of_forall fun n => (reg e n).1⟩)))
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
