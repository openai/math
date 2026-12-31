module

public import OAI.NumberTheory.Langlands.AG.Rows
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Gauges

Abstract sites are linear measurements of vertical classes, with
positivity and preserving disjointness. Each `Touch` gives such a
measurement (upon scaling to common depth units). Measurements form a
compact set in the sense of ultrafilters.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Parameter

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

structure Gauge (d : ℝ) (u : VDivR t →ₗ[ℝ] ℝ) : Prop where
  nonneg {a} : VDivR.Effective a → 0 ≤ u a
  scalar : u (VDivR.scalar _) = d
  apart {a b} : VDivR.Eff a → VDivR.Eff b →
    Disjoint (VDivR.supp a) (VDivR.supp b) → u a = 0 ∨ u b = 0

variable {d : ℝ} {u : VDivR t →ₗ[ℝ] ℝ}

lemma Touch.gauge (p : Touch t) (ht : t.Regular) (hd : 0 ≤ d) :
    Gauge d (d • p.eval) where
  nonneg ha := mul_nonneg hd (p.eval_nonneg ha)
  scalar := by simp
  apart {a b} ha hb h := by
    have r : p.center ∈ a.supp → p.center ∉ b.supp := fun hy => Set.disjoint_left.mp h hy
    simp only [p.center_mem ht ha, p.center_mem ht hb] at r
    have A := p.eval_nonneg ha.effective
    have B := p.eval_nonneg hb.effective
    rcases A.eq_or_lt with a | a
    · left; simp [← a]
    · right; simp [B.antisymm' (not_lt.mp (r a))]

lemma Gauge.mono (g : Gauge d u) {a b} (h : VDivR.Effective (b-a)) : u a ≤ u b :=
  sub_nonneg.mp (by rw [← map_sub]; exact g.nonneg h)

lemma Rows.bounded_gauges (r : t.Rows) (d : ℝ) (a : VDivR t) :
    ∃ c : ℝ, ∀ u, Gauge d u → u a ≤ c := by
  obtain ⟨c, h⟩ := (Set.finite_range (fun i => r.val i a)).bddAbove
  refine ⟨c * d, fun u g => ?_⟩
  rw [← g.scalar, ← smul_eq_mul, ← map_smul]
  refine g.mono (r.effective fun i => ?_)
  simpa [sub_nonneg] using h (Set.mem_range_self i)

lemma Rows.tendsto_gauge (r : t.Rows) {I : Type*} {U : Ultrafilter I}
    (v : I → VDivR t →ₗ[ℝ] ℝ) (g : ∀ᶠ i in U, Gauge d (v i)) :
    ∃ u, Gauge d u ∧ ∀ a, Tendsto (fun i => v i a) U (𝓝 (u a)) := by
  have step (a) : ∃ x : ℝ, Tendsto (fun i => v i a) U (𝓝 x) := by
    obtain ⟨c, h⟩ := r.bounded_gauges d a
    obtain ⟨c', h'⟩ := r.bounded_gauges d (-a)
    have ev : ∀ᶠ i in U, v i a ∈ Set.Icc (-c') c := g.mono fun i hi =>
      ⟨neg_le.mp (by rw [← map_neg]; exact h' _ hi), h _ hi⟩
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := -c') (b := c)).ultrafilter_le_nhds
      (U.map (fun i => v i a)) (le_principal_iff.mpr ev)
    exact ⟨x, hx⟩
  choose f hf using step
  let u : VDivR t →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq
      (hf _) ((hf a).add (hf b)) (Eventually.of_forall fun i => map_add _ _ _)
    map_smul' := fun c a => tendsto_nhds_unique_of_eventuallyEq
      (hf _) ((hf a).const_mul c) (Eventually.of_forall fun i => map_smul (v i) _ _) }
  refine ⟨u, ⟨fun {a} ha => ge_of_tendsto (hf _) (g.mono fun i hi => hi.nonneg ha), ?_, ?_⟩, hf⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      (g.mono fun _ hi => hi.scalar)
  · intro a b ha hb hab
    refine (Ultrafilter.eventually_or.mp (g.mono fun i hi => hi.apart ha hb hab)).imp ?_ ?_
    · exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
    · exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds

end OAI.NumberTheory.Langlands.AG.Parameter
