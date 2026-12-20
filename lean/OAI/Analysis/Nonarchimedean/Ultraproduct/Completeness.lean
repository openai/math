module

public import OAI.Analysis.Nonarchimedean.Ultraproduct.Basic
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness

/-!
# Completeness and spherical completeness of the metric ultraproduct

If the ultrafilter is countably incomplete (here witnessed by a natural-valued function
tending to infinity), then diagonalization gives spherical completeness directly,
regardless of completeness of the individual spaces.

If instead all spaces are complete or all spherically complete, then the ultraproduct
too, for any ultrafilter.
-/

public section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Diagonal

variable {ι : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)] {l : Filter ι}

private lemma diagonal_aux (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x)
    (ha : ∀ i, (∀ n, ∃ x, P n i x) → ∃ x, ∀ n, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  classical
  have h' (i) : ∃ x, ∀ n, (∃ z, P n i z) → P n i x := by
    by_cases hall : ∀ n, ∃ x, P n i x
    · obtain ⟨x, hx⟩ := ha i hall
      exact ⟨x, fun n _ => hx n⟩
    push Not at hall
    let k := Nat.find hall
    have hk (n) (hn : ∃ z, P n i z) : n < k := by
      by_contra! hle
      obtain ⟨z, hz⟩ := hn
      exact Nat.find_spec hall z (hp k n hle i z hz)
    by_cases h0 : k = 0
    · exact ⟨Classical.ofNonempty, fun n hn => False.elim (by have := hk n hn; omega)⟩
    have hk' : k - 1 < k := by omega
    have := Nat.find_min hall hk'
    push Not at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, fun n hn => hp n (k-1) (by have := hk n hn; omega) i x hx⟩
  choose x hx using h'
  exact ⟨x, fun n => (h n).mono fun i => hx i n⟩

/-- A diagonal selection principle for sequences of decreasing predicates. -/
lemma exists_diagonal {k : ι → ℕ} (hk : Tendsto k l atTop)
    (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  obtain ⟨x, hx⟩ := diagonal_aux (l := l) (fun n i x => n ≤ k i ∧ P n i x)
    (fun m n hmn i x h => ⟨hmn.trans h.1, hp _ _ hmn _ _ h.2⟩)
    (fun n => by
      filter_upwards [hk.eventually (eventually_ge_atTop n), h n] with i hi ⟨x,hx⟩
      exact ⟨x,hi,hx⟩)
    (fun i ha => by
      obtain ⟨_, hki, -⟩ := ha (k i + 1)
      omega)
  exact ⟨x, fun n => (hx n).mono fun _ => And.right⟩

end Diagonal

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private lemma nest (c : ℕ → Ultraproduct U R) (r : ℕ → ℝ)
    (h : ∀ j k, j ≤ k → dist (c j) (c k) ≤ r j)
    (ha : (∃ d : ι → ℕ, Tendsto d U atTop) ∨
      ∀ i (e : ℕ → R i), (∀ j k, j ≤ k → dist (e j) (e k) ≤ r j) →
        ∃ x, ∀ j, dist x (e j) ≤ r j) :
    ∃ x, ∀ j, dist x (c j) ≤ r j := by
  obtain ⟨ε, hm, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have lim (j) : Tendsto (fun n => r j + ε n) atTop (𝓝 (r j)) := by
    simpa only [add_zero] using ht.const_add (r j)
  let e j := (c j).rep
  let Q (n : ℕ) i := ∀ k ≤ n, ∀ j ≤ k, dist (e j i) (e k i) ≤ r j + ε n
  let P (n : ℕ) i (x : R i) := Q n i ∧ ∀ j ≤ n, dist x (e j i) ≤ r j + ε n
  have hp m n (hmn : m ≤ n) i x (hx : P n i x) : P m i x :=
    ⟨fun k hk j hj => (hx.1 k (hk.trans hmn) j hj).trans
      (by gcongr; exact hm.antitone hmn),
      fun j hj => (hx.2 j (hj.trans hmn)).trans (by gcongr; exact hm.antitone hmn)⟩
  have hfinite n : ∀ᶠ i in U, ∃ x, P n i x := by
    have hq : ∀ᶠ i in U, Q n i := by
      unfold Q
      change ∀ᶠ i in (U : Filter ι), ∀ k ∈ Set.Iic n, ∀ j ∈ Set.Iic k, dist (e j i) (e k i) ≤ r j + ε n
      refine (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ =>
        (eventually_all_finite (Set.finite_Iic _)).mpr fun j hj => ?_
      exact ((tendsto_order.mp ((c j).represents.dist (c k).represents)).2 _
        ((h j k hj).trans_lt (lt_add_of_pos_right _ (hε n)))).mono fun i => le_of_lt
    exact hq.mono fun i hi => ⟨e n i, hi, fun j hj => by rw [dist_comm]; exact hi n le_rfl j hj⟩
  obtain ⟨x, hx⟩ : ∃ x : ∀ i, R i, ∀ n, ∀ᶠ i in U, P n i (x i) := by
    rcases ha with ⟨d, hd⟩|ha
    · exact exists_diagonal hd P hp hfinite
    · refine diagonal_aux P hp hfinite fun i hi => ?_
      have hq n : Q n i := (hi n).choose_spec.1
      obtain ⟨y, hy⟩ := ha i (fun j => e j i) (fun j k hj =>
        ge_of_tendsto (lim j) ((eventually_ge_atTop k).mono fun n hn => hq n k hn j hj))
      exact ⟨y, fun n => ⟨hq n, fun j _ => (hy j).trans (le_add_of_nonneg_right (hε n).le)⟩⟩
  have hb : EventuallyNormBounded U x := by
    obtain ⟨C, hC⟩ := (c 0).represents.bounded
    refine ⟨(r 0 + ε 0) + C, ?_⟩
    filter_upwards [hx 0, hC] with i hi hi'
    exact (norm_le_norm_add_norm_sub (e 0 i) (x i)).trans (by
      rw [← dist_eq_norm, dist_comm, add_comm]
      exact add_le_add (hi.2 0 le_rfl) hi')
  obtain ⟨y, hy⟩ := hb.exists_rep
  exact ⟨y, fun j => ge_of_tendsto (lim j)
    ((eventually_ge_atTop j).mono fun n hn =>
      le_of_tendsto (hy.dist (c j).represents) ((hx n).mono fun _ hi => hi.2 j hn))⟩

/-- Spherical completeness for a countably incomplete ultrafilter. No completeness
assumption on the component rings is required here. -/
theorem sphericallyComplete_of_tendsto (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {d : ι → ℕ} (hd : Tendsto d U atTop) : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r _ h := nest c r h (.inl ⟨d, hd⟩)

instance [∀ i, SphericallyComplete (R i)] : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r hr h := nest c r h (.inr fun _ e => SphericallyComplete.exists_seq e r hr)

instance [∀ i, CompleteSpace (R i)] : CompleteSpace (Ultraproduct U R) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := nest c r (fun j k hj => (hc _ _ _ le_rfl hj).le)
    (.inr fun i e he => by
      have he' : CauchySeq e := by
        refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
        obtain ⟨j, hj⟩ := ((tendsto_order.mp ht).2 _ hε).exists
        exact ⟨j, fun k hk => by rw [dist_comm]; exact (he _ _ hk).trans_lt hj⟩
      exact ⟨limUnder atTop e, fun j =>
        le_of_tendsto (he'.tendsto_limUnder.dist tendsto_const_nhds)
          ((eventually_ge_atTop j).mono fun k hk => by
            rw [dist_comm]
            exact he _ _ hk)⟩)
  exact ⟨x, Metric.tendsto_nhds.mpr fun ε hε =>
    ((tendsto_order.mp ht).2 _ hε).mono fun j hj => by
      rw [dist_comm]; exact (hx j).trans_lt hj⟩

end OAI.Analysis.Nonarchimedean.Ultraproduct
