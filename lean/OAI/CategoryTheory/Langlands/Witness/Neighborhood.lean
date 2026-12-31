module

public import OAI.CategoryTheory.Langlands.Witness.Threshold

/-!
# Small overlap for lists in two neighborhoods
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Witness

open NumberTheory.Langlands

open Set Filter
open scoped Topology
open Real (exp)

universe u

/-- A constant is harmless when passing to a slightly larger exponential rate. -/
theorem eventually_pow {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * a ^ n ≤ b ^ n := by
  have hb : 0 < b := ha.trans_lt h
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le)
    ((div_lt_one hb).mpr h)).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually_lt_const zero_lt_one] with n hn
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hb _)] at hn
  exact hn.le

private theorem pair_parameters (m : ℝ) {t A : ℝ} (h : t < A) :
    ∃ u ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      exp (u * (δ + δ)) * (t + 2 * exp (-u) * m) ≤ A := by
  have H : Tendsto (fun u => t + 2 * exp (-u) * m) atTop (𝓝 t) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const m).const_add t
  obtain ⟨u, hu, hu'⟩ := ((eventually_ge_atTop 0).and (H.eventually_lt_const h)).exists
  let B := t + 2 * exp (-u) * m
  have H' : Tendsto (fun δ => exp (u * (δ + δ)) * B) (𝓝[>] 0) (𝓝 B) := by
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hδ.add hδ).const_mul u).rexp.mul_const B)
  obtain ⟨δ, hδ', hδ⟩ :=
    ((H'.eventually_lt_const hu').and self_mem_nhdsWithin).exists
  exact ⟨u, hu, δ, hδ, hδ'.le⟩

private theorem tail_parameters (m : ℝ) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ u ≥ (0 : ℝ), exp (-(u * δ)) * m < A := by
  have H : Tendsto (fun u => exp (-(u * δ)) * m) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hδ)).mul_const m)
  exact ((eventually_ge_atTop 0).and (H.eventually_lt_const hA)).exists

variable {L G : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

private theorem gap_finset (x : G → L) (y : L) (B : ℝ) (s : Finset G)
    (h : ∀ a ∈ s, gap (x a) y ≤ B) :
    gap (s.sup x) y ≤ s.card * B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add (h a (Finset.mem_insert_self ..))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    simpa only [sup_idem] using
      (le_add_of_nonneg_right (gap_nonneg _ _)).trans (gap_sup_add_gap_inf (x a) (s.sup x) y y)

/-- Estimate for intersections of two spans on sets `A`, `B`, both at the `3 ^ n` budget. -/
def SmallOverlap (n : ℕ) (x : G → L) (A B : Set G) (c : ℝ) : Prop :=
  ∀ (s t : Finset G), (s : Set G) ⊆ A → (t : Set G) ⊆ B →
    s.card ≤ 3 ^ n → t.card ≤ 3 ^ n → rk (s.sup x ⊓ t.sup x) ≤ c

/-- Around each pair we can localize the small-intersection estimate on single
cuts to an estimate for lists, losing an arbitrarily small amount in exponential rate. -/
theorem local_pair [TopologicalSpace G] (x : G → L) (hb : rk (⊥ : L) = 0)
    (hc : ∀ c, Tendsto (fun d => gap (x d) (x c)) (𝓝 c) (𝓝 0))
    (a b : G) {R : ℝ} (h : rk (x a ⊓ x b) < R) :
    ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∀ᶠ n in atTop,
      ∀ {M : Type u} [Lattice M] [BoundedOrder M] [Ranked M],
        ∀ v : G → M, Model x n v → SmallOverlap n v U V (R ^ n) := by
  let m := rk (⊤ : L)
  have pos (z : L) : 0 ≤ rk z := hb ▸ rk_mono bot_le
  obtain ⟨A, hA, hAR⟩ := exists_between h
  have hA' : 0 < A := (pos _).trans_lt hA
  obtain ⟨u, hu, δ, hδ, hu'⟩ := pair_parameters m hA
  obtain ⟨t, ht, ht'⟩ := tail_parameters m hδ (show 0 < A / 3 by positivity)
  let D (c : G) := {d | exp (-(t * δ)) * (m + exp t * gap (x d) (x c)) < A / 3}
  have hD (c) : D c ∈ 𝓝 c := by
    have H := (((hc c).const_mul (exp t)).const_add m).const_mul (exp (-(t * δ)))
    rw [mul_zero, add_zero] at H
    exact H.eventually_lt_const ht'
  refine ⟨D a, hD a, D b, hD b, ?_⟩
  filter_upwards [eventually_pow hA'.le hAR 3] with n hn
  intro M _ _ _ v hv
  obtain ⟨T, hp, hl⟩ := hv
  let j : ℝ := n * δ
  have hp' : rk (T a j ⊓ T b j) ≤ A ^ n := by
    refine (hp a b j j u hu).trans ?_
    rw [show u * (j + j) = n * (u * (δ + δ)) by dsimp [j]; ring, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (add_nonneg (pos _)
      (mul_nonneg (by positivity) (pos _)))) hu' n
  have hl' (c : G) (s : Finset G) (hs : (s : Set G) ⊆ D c) (hsc : s.card ≤ 3 ^ n) :
      gap (s.sup v) (T c j) ≤ A ^ n := by
    refine (gap_finset _ _ ((A / 3) ^ n) _ ?_).trans ?_
    · intro d hd
      refine (hl d c j t ht).trans ?_
      rw [show -t * j = n * -(t * δ) by dsimp [j]; ring, Real.exp_nat_mul, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (add_nonneg (pos _)
        (mul_nonneg (Real.exp_nonneg _) (gap_nonneg _ _)))) ?_ n
      exact (mul_le_mul_of_nonneg_left (add_le_add (rk_mono le_top) le_rfl)
        (Real.exp_nonneg _)).trans (le_of_lt (hs hd))
    · have hc' : (s.card : ℝ) ≤ 3 ^ n := by exact_mod_cast hsc
      refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  intro s r hs hr hsc hrc
  exact (rk_overlap _ _ (T a j) (T b j)).trans <|
    (add_le_add (add_le_add (hl' a s hs hsc) (hl' b r hr hrc)) hp').trans
      (by linarith only [hn])

theorem split_union {A B : Set G} (s : Finset G) (hs : (s : Set G) ⊆ A ∪ B)
    [DecidableEq G] :
    ∃ r t : Finset G, (r : Set G) ⊆ A ∧ (t : Set G) ⊆ B ∧
      r.card ≤ s.card ∧ t.card ≤ s.card ∧ r ∪ t = s := by
  classical
  exact ⟨s.filter (· ∈ A), s.filter (· ∈ B),
    fun _ h => (Finset.mem_filter.mp h).2, fun _ h => (Finset.mem_filter.mp h).2,
    Finset.card_filter_le .., Finset.card_filter_le .., by
      ext x
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        ← and_or_left, and_iff_left_iff_imp]
      exact fun h => hs h⟩

variable [TopologicalSpace G]

/-- Subexponential loss overall when passing from cuts to lists. -/
theorem thin_model [CompactSpace G] (x : G → L) (hb : rk (⊥ : L) = 0)
    (hc : ∀ c, Tendsto (fun d => gap (x d) (x c)) (𝓝 c) (𝓝 0))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hrk : ∀ c, rk (x c) ≤ r) :
    ∀ᶠ n in atTop,
      ∀ {M : Type u} [Lattice M] [BoundedOrder M] [Ranked M], rk (⊥ : M) = 0 →
        ∀ v : G → M, Model x n v → ∀ s : Finset G, s.card ≤ 3 ^ n →
          rk (s.sup v) ≤ R ^ n := by
  classical
  obtain ⟨p, hp, hp'⟩ := exists_between hrR
  let P (A : Set G) := ∃ C : ℝ, ∀ᶠ n in atTop,
    ∀ {M : Type u} [Lattice M] [BoundedOrder M] [Ranked M], rk (⊥ : M) = 0 →
      ∀ v : G → M, Model x n v → ∀ s : Finset G, (s : Set G) ⊆ A → s.card ≤ 3 ^ n →
        rk (s.sup v) ≤ C * p ^ n
  suffices P univ by
    obtain ⟨C, hC⟩ := this
    filter_upwards [hC, eventually_pow (hr.trans hp.le) hp' C] with n hn he
    exact fun hz v hv s h => (hn hz v hv s (subset_univ _) h).trans he
  apply isCompact_univ.induction_on (p := P)
  · refine ⟨0, Eventually.of_forall ?_⟩
    intro n M _ _ _ hz v hv s hs _
    simp at hs
    rw [hs, Finset.sup_empty, hz, zero_mul]
  · rintro A B h ⟨C, hC⟩
    exact ⟨C, hC.mono fun n hn => fun hz v hv s hs => hn hz v hv s (hs.trans h)⟩
  · rintro A B ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with n h₁ h₂
    intro M _ _ _ hz v hv s hs hsc
    obtain ⟨r', t, hr', ht, hrc, htc, he⟩ := split_union s hs
    rw [← he, Finset.sup_union, add_mul]
    exact (le_add_of_nonneg_right (hz ▸ rk_mono bot_le)).trans <|
      (rk_sup_add_rk_inf ..).le.trans (add_le_add
        (h₁ hz v hv _ hr' (hrc.trans hsc)) (h₂ hz v hv _ ht (htc.trans hsc)))
  · intro a _
    obtain ⟨U, hU, V, hV, h⟩ := local_pair.{u} x hb hc a a
      (by simpa only [inf_idem] using (hrk a).trans_lt hp)
    refine ⟨U ∩ V, nhdsWithin_le_nhds (inter_mem hU hV), 1, ?_⟩
    filter_upwards [h] with n hn
    intro M _ _ _ hz v hv s hs hsc
    simpa only [inf_idem, one_mul] using
      hn v hv s s (hs.trans inter_subset_left) (hs.trans inter_subset_right) hsc hsc

end OAI.CategoryTheory.Langlands.Witness
