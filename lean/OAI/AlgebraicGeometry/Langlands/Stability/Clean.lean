module

public import OAI.AlgebraicGeometry.Langlands.Stability.Wild
import Mathlib.Analysis.SpecificLimits.Normed

/-! A leading-term criterion for Cartesian wild steps. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable (p : ℕ) {F L : Type} [NormedField F] [NormedField L]

def Clean (t : F) : Prop := ∀ x : F, ‖x‖ ^ p ≤ ‖x ^ p - t‖

def Reduces (t : F) : Prop :=
  (∃ y, Clean p (t - y ^ p)) ∧ (∃ y, Clean p (t - (y ^ p - y)))

variable [Fact p.Prime]

lemma as_small [CompleteSpace F] [CharP F p] {t : F} (ht : ‖t‖ < 1) :
    ∃ y : F, y ^ p - y = t := by
  let f (n : ℕ) := t ^ p ^ n
  have hs : Summable f :=
    (summable_geometric_of_norm_lt_one ht).comp_injective
      (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective
  have eq (n : ℕ) : frobenius F p (f n) = f (n+1) := by
    rw [frobenius_def]; unfold f; rw [pow_succ, pow_mul]
  refine ⟨-(∑' n, f n), ?_⟩
  rw [← frobenius_def, map_neg, hs.map_tsum _ (continuous_pow p)]
  simp_rw [eq]
  rw [hs.tsum_eq_zero_add]
  simp [f]

variable {p} [NormedAlgebra F L]

omit [Fact p.Prime] in
lemma Clean.dense {t : F} (ht : Clean p t) (hd : DenseRange (algebraMap F L)) :
    Clean p (algebraMap F L t) := by
  intro x
  refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [← map_pow, ← map_sub, norm_algebraMap', norm_algebraMap']
  exact ht y

omit [Fact p.Prime] in
lemma Reduces.dense {t : F} (ht : Reduces p t) (hd : DenseRange (algebraMap F L)) :
    Reduces p (algebraMap F L t) := by
  obtain ⟨⟨y, hy⟩, z, hz⟩ := ht
  exact ⟨⟨_, by simpa using hy.dense hd⟩, algebraMap F L z, by simpa using hz.dense hd⟩

variable [CharP F p]

lemma as_shift {x : L} {t : F} (h : x ^ p - x = algebraMap F L t) (y : F) :
    (x - algebraMap F L y) ^ p - (x - algebraMap F L y) = algebraMap F L (t - (y ^ p - y)) := by
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  rw [sub_pow_char, sub_sub_sub_comm, h, map_sub, map_sub, map_pow]

variable [CompleteSpace F]

lemma as_base {x : L} {t : F} (h : x ^ p - x = algebraMap F L t) (ht : ‖t‖ < 1) :
    x ∈ (⊥ : IntermediateField F L) := by
  obtain ⟨y, hy⟩ := as_small p ht
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  have he := as_shift h y
  rw [hy, sub_self, map_zero, sub_eq_zero] at he
  simpa using add_mem (fixed_base F he) ((⊥ : IntermediateField F L).algebraMap_mem y)

/-- Approximate the RHS of an AS equation by an exact new RHS.
Returns a base shift to subtract. -/
lemma as_approx {x : L} {t t' : F} (h : x ^ p - x = algebraMap F L t)
    (h' : ‖t - t'‖ < 1) :
    ∃ y, (x - algebraMap F L y) ^ p - (x - algebraMap F L y) = algebraMap F L t' := by
  obtain ⟨y, hy⟩ := as_small p h'
  exact ⟨y, by rw [as_shift h, hy, sub_sub_cancel]⟩

variable [IsUltrametricDist F] [IsUltrametricDist L] [FiniteDimensional F L]

omit [CompleteSpace F] in
lemma Clean.of_noncart {t : F} (ht : Clean p t) (hd : finrank F L ≤ p) (hc : ¬Cartesian F L) :
    Clean p (algebraMap F L t) := by
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  intro x
  by_contra! h
  obtain ⟨y, hy⟩ := power_closer hd hc h
  have he := nclose hy
  rw [norm_algebraMap'] at he
  apply (ht y).not_gt
  rw [← norm_algebraMap' L, map_sub, map_pow, he]
  apply ntri' _ h
  rw [norm_sub_rev, ← sub_pow_char, norm_pow]
  exact pow_lt_pow_left₀ hy (norm_nonneg _) (Fact.out : p.Prime).ne_zero

lemma as_clean_base (hd : finrank F L ≤ p) (hc : ¬Cartesian F L)
    {x : L} {t : F} (h : x ^ p - x = algebraMap F L t) (ht : Clean p t) :
    x ∈ (⊥ : IntermediateField F L) := by
  have hp := (Fact.out : p.Prime)
  have hh := ht.of_noncart hd hc x
  rw [← h, sub_sub_cancel] at hh
  have hx : ‖x‖ ≤ 1 := by
    by_contra! h'
    exact hh.not_gt (lt_self_pow₀ h' hp.one_lt)
  obtain ⟨y, hy⟩ := unit_closer hd hc hx t (.inr (by simp [h]))
  suffices x - algebraMap F L y ∈ (⊥ : IntermediateField F L) by
    simpa using add_mem this ((⊥ : IntermediateField F L).algebraMap_mem y)
  apply as_base (as_shift h y)
  rw [← norm_algebraMap' L, ← as_shift h y]
  exact nsub' (by rw [norm_pow]; exact pow_lt_one₀ (by positivity) hy hp.ne_zero) hy

lemma Wild.of_reduces (hw : Wild p F L) (dense : Dense {t : F | Reduces p t}) : Cartesian F L := by
  by_contra hc
  have hp := (Fact.out : p.Prime)
  have hd := hw.degree_le
  obtain ⟨x, _, hx, he⟩ := hw
  apply hx
  rw [mem_bot, mem_bot] at he
  rcases he with ⟨t, ht⟩ | ⟨t, ht⟩
  · have := charP_of_injective_algebraMap (algebraMap F L).injective p
    rw [mem_bot, ← (algebraMap_isometry F L).isClosedEmbedding.isClosed_range.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨u, ⟨⟨y, hy⟩, _⟩, hu⟩ :=
      Metric.mem_closure_iff.mp (dense t) (ε ^ p) (pow_pos hε _)
    refine ⟨_, ⟨y, rfl⟩, ?_⟩
    have hb := hy.of_noncart hd hc (x - algebraMap F L y)
    rw [sub_pow_char, map_sub, map_pow, sub_sub_sub_cancel_right, ← ht, ← map_sub,
      norm_algebraMap', ← dist_eq_norm, ← dist_eq_norm] at hb
    exact lt_of_pow_lt_pow_left₀ p hε.le (hb.trans_lt hu)
  · obtain ⟨u, ⟨_, y, hy⟩, hu⟩ := Metric.mem_closure_iff.mp (dense t) 1 zero_lt_one
    rw [dist_eq_norm] at hu
    obtain ⟨b, hb⟩ := as_approx ht.symm hu
    have hm := as_clean_base hd hc (as_shift hb y) hy
    let A : IntermediateField F L := ⊥
    simpa using add_mem (add_mem hm (A.algebraMap_mem y)) (A.algebraMap_mem b)

end OAI.AlgebraicGeometry.Langlands.Stability
