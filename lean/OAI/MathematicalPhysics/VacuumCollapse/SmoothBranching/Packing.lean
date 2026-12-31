module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Elementary packing and mesh

A finite anchored mesh for a bounded set, with continuous interpolation
weights. We use this on finite-dimensional parameter sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing

set_option autoImplicit false

@[expose] public section

noncomputable section

open Metric Module

variable {E : Type*} [NormedAddCommGroup E]

def Separated (δ : ℝ) (s : Finset E) : Prop :=
  (s : Set E).Pairwise (fun x y => δ ≤ dist x y)

section Volume

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory Set

variable {R δ : ℝ} {x : E} {s : Finset E}

/-- Ordinary volume bound via disjoint open balls. -/
theorem Separated.card_le (hs : Separated δ s) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hb : ∀ y ∈ s, dist y x ≤ R) :
    (s.card : ℝ) ≤ (1 + 2*R/δ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd : (s : Set E).PairwiseDisjoint fun y => ball y (δ/2) :=
    fun _ hy _ hz h => ball_disjoint_ball (by rw [add_halves]; exact hs hy hz h)
  have sub : (⋃ y ∈ s, ball y (δ/2)) ⊆ ball x ((1 + 2*R/δ) * (δ/2)) := by
    rw [show _ * (δ/2) = δ/2 + R from by field_simp]
    exact iUnion₂_subset fun y hy z hz =>
      (dist_triangle z y x).trans_lt (add_lt_add_of_lt_of_le hz (hb _ hy))
  have h := measure_mono (μ := μ) sub
  rw [μ.addHaar_ball_mul_of_pos x (by positivity),
    measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at h
  simp only [μ.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul] at h
  rw [ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ (half_pos hδ)).ne'
      measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

end Volume

variable {K : Set E} {δ : ℝ} {s s₀ : Finset E}

theorem Separated.subset (hs : Separated δ s) (h : s₀ ⊆ s) : Separated δ s₀ :=
  fun _ ha _ hb => hs (h ha) (h hb)

theorem separated_empty : Separated δ (∅ : Finset E) := by
  rw [Separated, Finset.coe_empty]; exact Set.pairwise_empty _

theorem separated_singleton (x : E) : Separated δ ({x} : Finset E) := by
  rw [Separated, Finset.coe_singleton]; exact Set.pairwise_singleton ..

/-- Mesh: points from the set, δ-separated, covering up to distance < δ. -/
structure Mesh (K : Set E) (δ : ℝ) (s : Finset E) : Prop where
  pos : 0 < δ
  sub : ↑s ⊆ K
  sep : Separated δ s
  cover (x : E) : x ∈ K → ∃ y ∈ s, dist x y < δ

variable {R : ℝ} {x : E}

section

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Separated.mesh (hs₀ : Separated δ s₀) (hδ : 0 < δ) (hR : 0 ≤ R)
    (h₀ : ↑s₀ ⊆ K) (hb : ∀ y ∈ K, dist y x ≤ R) :
    ∃ s, Mesh K δ s ∧ s₀ ⊆ s := by
  classical
  let c := {k | ∃ s : Finset E, s₀ ⊆ s ∧ ↑s ⊆ K ∧ Separated δ s ∧ s.card = k}
  have ne : c.Nonempty := ⟨_, s₀, le_rfl, h₀, hs₀, rfl⟩
  have bd : BddAbove c := by
    refine ⟨⌈(1 + 2*R/δ) ^ finrank ℝ E⌉₊, ?_⟩
    rintro _ ⟨_, _, hK, hs, rfl⟩
    exact Nat.cast_le.mp ((hs.card_le hR hδ (fun _ h => hb _ (hK h))).trans (Nat.le_ceil _))
  obtain ⟨s, h₀s, hK, hs, hcard⟩ := Nat.sSup_mem ne bd
  refine ⟨s, ⟨hδ, hK, hs, fun y hy => ?_⟩, h₀s⟩
  by_contra! miss
  have hn : y ∉ s := fun h => by simpa [hδ.not_ge] using miss y h
  have hgrow : s.card + 1 ∈ c := by
    refine ⟨insert y s, h₀s.trans (Finset.subset_insert ..), ?_, ?_,
      Finset.card_insert_of_notMem hn⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset hy hK
    · rw [Separated, Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hs, fun z hz _ => ⟨miss _ hz, dist_comm y z ▸ miss _ hz⟩⟩
  exact (Nat.not_succ_le_self _) ((le_csSup bd hgrow).trans_eq hcard.symm)

theorem exists_mesh (hδ : 0 < δ) (hR : 0 ≤ R) (hb : ∀ y ∈ K, dist y x ≤ R) :
    ∃ s, Mesh K δ s := by
  obtain ⟨s, hs, _⟩ := separated_empty.mesh hδ hR
    (by rw [Finset.coe_empty]; exact Set.empty_subset _) hb
  exact ⟨s, hs⟩

theorem exists_mesh_at (hδ : 0 < δ) (hR : 0 ≤ R) (hb : ∀ y ∈ K, dist y x ≤ R)
    {y : E} (hy : y ∈ K) :
    ∃ s, Mesh K δ s ∧ y ∈ s := by
  obtain ⟨s, hs, h⟩ := (separated_singleton y).mesh hδ hR
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hy) hb
  exact ⟨s, hs, h (Finset.mem_singleton_self _)⟩

theorem Mesh.card_le (h : Mesh K δ s) (hR : 0 ≤ R) (hb : ∀ y ∈ K, dist y x ≤ R) :
    (s.card : ℝ) ≤ (1 + 2*R/δ) ^ finrank ℝ E :=
  h.sep.card_le hR h.pos fun _ hy => hb _ (h.sub hy)

end

/-! ## Interpolation weights -/

def tent (δ : ℝ) (x y : E) := max (δ - dist x y) 0

/-- For `x` in the set, `y` in the mesh. -/
def weight (δ : ℝ) (s : Finset E) (x y : E) :=
  tent δ x y / ∑ z ∈ s, tent δ x z

def active (δ : ℝ) (s : Finset E) (x : E) :=
  s.filter fun y => dist x y < δ

theorem active_subset : active δ s x ⊆ s :=
  Finset.filter_subset ..

variable {y : E}

theorem mem_active : y ∈ active δ s x ↔ y ∈ s ∧ dist x y < δ :=
  Finset.mem_filter

theorem active_dist (h : y ∈ active δ s x) : dist x y < δ :=
  (mem_active.mp h).2

theorem tent_nonneg : 0 ≤ tent δ x y := le_max_right ..

theorem tent_pos : 0 < tent δ x y ↔ dist x y < δ := by
  simp [tent]

theorem weight_nonneg : 0 ≤ weight δ s x y :=
  div_nonneg tent_nonneg (Finset.sum_nonneg fun _ _ => tent_nonneg)

theorem weight_zero (hy : y ∈ s) (h : y ∉ active δ s x) : weight δ s x y = 0 := by
  have : tent δ x y = 0 :=
    le_antisymm (not_lt.mp (fun hp => h (mem_active.mpr ⟨hy, tent_pos.mp hp⟩))) tent_nonneg
  rw [weight, this, zero_div]

namespace Mesh

variable (h : Mesh K δ s)
include h

theorem active_nonempty (hx : x ∈ K) : (active δ s x).Nonempty :=
  (h.cover x hx).imp fun _ => mem_active.mpr

theorem active_card [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (active δ s x).card ≤ 3 ^ finrank ℝ E := by
  have H := (h.sep.subset active_subset).card_le h.pos.le h.pos
    (x := x) (fun y hy => (dist_comm y x).trans_le (active_dist hy).le)
  rw [mul_div_cancel_right₀ _ h.pos.ne', show (1:ℝ) + 2 = 3 by norm_num] at H
  exact_mod_cast H

theorem active_eq (hx : x ∈ s) : active δ s x = {x} := by
  ext y
  rw [mem_active, Finset.mem_singleton]
  exact ⟨fun hy => by_contra fun hn => hy.2.not_ge (h.sep hx hy.1 (Ne.symm hn)),
    fun e => by subst y; exact ⟨hx, by rw [dist_self]; exact h.pos⟩⟩

theorem sum_tent_pos (hx : x ∈ K) : 0 < ∑ z ∈ s, tent δ x z := by
  obtain ⟨z, hz, hd⟩ := h.cover x hx
  exact Finset.sum_pos' (fun _ _ => tent_nonneg) ⟨z, hz, tent_pos.mpr hd⟩

theorem weight_pos (hx : x ∈ K) (hy : y ∈ active δ s x) : 0 < weight δ s x y :=
  div_pos (tent_pos.mpr (active_dist hy)) (h.sum_tent_pos hx)

theorem sum_weight (hx : x ∈ K) : ∑ z ∈ s, weight δ s x z = 1 := by
  unfold weight
  rw [← Finset.sum_div, div_self (h.sum_tent_pos hx).ne']

theorem weight_le_one (hx : x ∈ K) (hy : y ∈ s) : weight δ s x y ≤ 1 := by
  rw [← h.sum_weight hx]
  exact Finset.single_le_sum (f := weight δ s x) (fun _ _ => weight_nonneg) hy

theorem sum_active (hx : x ∈ K) : ∑ z ∈ active δ s x, weight δ s x z = 1 :=
  (Finset.sum_subset active_subset (fun _ => weight_zero)).trans (h.sum_weight hx)

theorem weight_self (hx : x ∈ s) : weight δ s x x = 1 := by
  simpa only [h.active_eq hx, Finset.sum_singleton] using h.sum_active (h.sub hx)

theorem continuousAt_weight (hx : x ∈ K) (y : E) :
    ContinuousAt (fun z => weight δ s z y) x := by
  have H (w : E) : Continuous (fun z => tent δ z w) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
  exact (H y).continuousAt.div (continuous_finsetSum _ (fun w _ => H w)).continuousAt
    (h.sum_tent_pos hx).ne'

end Mesh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
