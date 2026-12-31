module

public import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0Flat
import Mathlib.Tactic.LinearCombination

/-!
# Strongly convex minimization

As in Paper 7 wave-spaces etc.: a minimizing sequence is Cauchy;
comparing the limit with a chord out of it gives the variance gap.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [PseudoMetricSpace X]

/-- Strong convexity of energy levels (`P x a` means level a is feasible at x).
Modulus normalized so squared distance has modulus 1. -/
def StrongGeoLevels (K : ℝ) (P : X → ℝ → Prop) : Prop :=
  ∀ ⦃x a⦄, P x a → ∀ ⦃y b⦄, P y b → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    ∃ c, P (interp x y t) c ∧
      c ≤ (1 - t) * a + t * b - K * t * (1 - t) * dist x y ^ 2

variable {K : ℝ} {P : X → ℝ → Prop}

lemma StrongGeoLevels.gap (h : StrongGeoLevels K P)
    {x a} (hx : P x a) (hmin : ∀ y b, P y b → a ≤ b)
    {y b} (hy : P y b) : a + K * dist x y ^ 2 ≤ b := by
  apply CAT0.le_of_le_add_mul (K * dist x y ^ 2)
  intro t ht ht'
  obtain ⟨c, hc, hc'⟩ := h hx hy ht.le ht'
  apply (mul_le_mul_iff_right₀ ht).mp
  linear_combination hmin _ _ hc + hc'

lemma StrongGeoLevels.exists_min (h : StrongGeoLevels K P) (hK : 0 < K)
    (hne : ∃ x a, P x a) (hb : ∃ M : ℝ, ∀ x a, P x a → M ≤ a)
    (hc : ∀ (x : ℕ → X) (a : ℕ → ℝ) (m : ℝ), (∀ n, P (x n) (a n)) →
      CauchySeq x → Tendsto a atTop (𝓝 m) → ∃ y b, P y b ∧ b ≤ m) :
    ∃ x a, P x a ∧ ∀ y b, P y b → a + K * dist x y ^ 2 ≤ b := by
  let S := {a | ∃ x, P x a}
  obtain ⟨_, _, hp⟩ := hne
  obtain ⟨M, hM⟩ := hb
  have hS : S.Nonempty := ⟨_, _, hp⟩
  have hb' : BddBelow S := ⟨M, fun _ ⟨x, hx⟩ => hM x _ hx⟩
  have hl (x a) (hx : P x a) : sInf S ≤ a := csInf_le hb' ⟨x, hx⟩
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sInf hS hb'
  change ∀ n, ∃ x, P x (a n) at ha
  choose x hx using ha
  have hcx : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hlt : sInf S < sInf S + K * ε ^ 2 / 4 :=
      lt_add_of_pos_right _ (div_pos (mul_pos hK (pow_pos hε _)) (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hlt))
    refine ⟨N, fun m hm n hn => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
    obtain ⟨c, hc, hc'⟩ := h (hx m) (hx n) (t := 1 / 2) (by norm_num) (by norm_num)
    apply (mul_lt_mul_iff_right₀ hK).mp
    linear_combination 4 * hl _ _ hc + 4 * hc' + 2 * hN m hm + 2 * hN n hn
  obtain ⟨y, b, hy, hb⟩ := hc x a _ hx hcx ht
  exact ⟨y, b, hy, fun _ _ => h.gap hy (fun z c hz => hb.trans (hl z c hz))⟩

/-- Strong geodesic convexity of modulus K (no factor 1 / 2), on a convex subset. -/
def StrongGeoConvexOn (K : ℝ) (s : Set X) (f : X → ℝ) : Prop :=
  GeoConvex s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    f (interp x y t) ≤ (1 - t) * f x + t * f y - K * t * (1 - t) * dist x y ^ 2

namespace StrongGeoConvexOn

variable {s : Set X} {f : X → ℝ}

lemma levels (h : StrongGeoConvexOn K s f) :
    StrongGeoLevels K (fun x a => x ∈ s ∧ a = f x) := by
  rintro _ _ ⟨hx, rfl⟩ _ _ ⟨hy, rfl⟩ _ ht ht'
  exact ⟨_, ⟨h.1 hx hy ht ht', rfl⟩, h.2 hx hy ht ht'⟩

lemma gap (h : StrongGeoConvexOn K s f) {x : X} (hx : x ∈ s) (hmin : ∀ y ∈ s, f x ≤ f y)
    (y : X) (hy : y ∈ s) : f x + K * dist x y ^ 2 ≤ f y :=
  h.levels.gap ⟨hx, rfl⟩ (fun z _ hz => (hmin z hz.1).trans_eq hz.2.symm) ⟨hy, rfl⟩

lemma exists_min (h : StrongGeoConvexOn K s f) (hK : 0 < K)
    (hc : IsComplete s) (hne : s.Nonempty) (hf : ContinuousOn f s)
    (hb : ∃ M : ℝ, ∀ x ∈ s, M ≤ f x) :
    ∃ x ∈ s, ∀ y ∈ s, f x + K * dist x y ^ 2 ≤ f y := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hM⟩ := hb
  refine (h.levels.exists_min hK ⟨x, _, hx, rfl⟩
    ⟨M, fun y _ hy => (hM y hy.1).trans_eq hy.2.symm⟩ ?_).imp (fun p z => by
      obtain ⟨_, ⟨hp, rfl⟩, hg⟩ := z
      exact ⟨hp, fun y hy => hg y _ ⟨hy, rfl⟩⟩)
  intro u a m ha hu ht
  have hs : Tendsto u atTop (𝓟 s) := tendsto_principal.mpr (.of_forall fun n => (ha n).1)
  obtain ⟨p, hp, hu'⟩ := hc _ hu hs
  have hm : Tendsto (f ∘ u) atTop (𝓝 (f p)) :=
    (hf p hp).tendsto.comp (tendsto_inf.mpr ⟨hu', hs⟩)
  exact ⟨p, _, ⟨hp, rfl⟩, (tendsto_nhds_unique hm (ht.congr fun n => (ha n).2)).le⟩

end StrongGeoConvexOn

lemma GeoConvex.strong_dist_sq [CAT0 X] {s : Set X} (hs : GeoConvex s) (p : X) :
    StrongGeoConvexOn 1 s (fun x => dist p x ^ 2) := by
  refine ⟨hs, fun x _ y _ t ht ht' => ?_⟩
  dsimp only
  rw [dist_comm p, dist_comm p, dist_comm p, one_mul]
  exact dist_interp_sq_le x y p ht ht'

end OAI.NumberTheory.Langlands
