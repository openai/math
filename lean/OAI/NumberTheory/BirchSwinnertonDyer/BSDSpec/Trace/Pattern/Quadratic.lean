module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Signs
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Prescribing symbols

Quadratic occurrence theorem deduced from the simultaneous estimates.
Cost and independence in the first-primes example.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian BSD Function Filter MeasureTheory TopologicalSpace
open scoped Classical

section Positive

variable {H : Type} [CommGroup H] [Fintype H]
  {W : H → ℝ} {N τ X δ : ℝ} {m : ℕ}

lemma Fits.pos {a b : ℝ} (h : Fits τ a b) (ht : τ < 1) (ha : 0 < a) :
    0 < b := by
  nlinarith [(abs_le.mp h).1]

lemma Estimates.positive (h : Estimates W N X m δ τ) (hx : 1 < X)
    (hN : 0 < N) (ht : τ < 1) {r : ℕ} (hr : 4 ≤ (r : ℝ) * τ * δ) :
    ({a | ¬ 0 < W a}.ncard : ℝ) ≤ X ^ (-δ/2) * Nat.card H ∧
    ∃ J : Subgroup H, Nat.card J ≤ m^r ∧ ∀ a, ∃ j ∈ J, 0 < W (a * j) := by
  obtain ⟨A, small, _, _, good, tail⟩ := h
  have card : 0 < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  constructor
  · apply le_trans _ small
    rw [← Set.ncard_coe_finset]
    apply Nat.cast_le.mpr
    refine Set.ncard_le_ncard ?_
    intro a ha
    by_contra hn
    exact ha ((good a hn).pos ht (div_pos hN card))
  have ex : ∃ u : Fin r → H, Nat.card (generated u) ≤ m^r ∧
      QuotientOK W N τ A (generated u) := by
    by_contra hn
    have bad := tail r hr
    have eq : {u : Fin r → H | ¬ (Nat.card (generated u) ≤ m^r ∧
        QuotientOK W N τ A (generated u))} = Set.univ :=
      Set.eq_univ_of_forall fun u hu => hn ⟨u,hu⟩
    rw [eq, Set.ncard_univ] at bad
    apply not_lt_of_ge bad
    have lt : X ^ (-(1/2) : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
    simpa using mul_lt_mul_of_pos_right lt (pow_pos card r)
  obtain ⟨u, size, ok⟩ := ex
  refine ⟨generated u, size, fun a => ?_⟩
  have pos := (ok a).pos ht (div_pos (mul_pos hN (Nat.cast_pos.mpr Nat.card_pos)) card)
  by_contra! hn
  apply not_le.mpr pos
  refine Finset.sum_nonpos fun j _ => ?_
  split
  · exact le_rfl
  · exact hn _ j.property

end Positive

variable {kc : IntermediateField ℚ (AlgebraicClosure ℚ)}

section Occurrence

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] [CompactSpace S]
    {x : (standard ℚ).V → S} {μ : Measure S} [IsProbabilityMeasure μ]

private lemma continuity_subset {Ω : Set S} (ho : IsOpen Ω) (h : 0 < μ Ω) :
    ∃ U ⊆ Ω, 0 < μ U ∧ μ (frontier U) = 0 := by
  let := metrizableSpaceMetric S
  obtain ⟨K, sub, compact, pos⟩ := ho.exists_lt_isCompact h
  obtain ⟨δ, hd, hδ⟩ := compact.exists_thickening_subset_open ho sub
  obtain ⟨r, ⟨hr, hr'⟩, null⟩ := exists_null_frontier_thickening μ K hd
  exact ⟨_, (Metric.thickening_mono hr'.le K).trans hδ,
    pos.trans_le (measure_mono (Metric.self_subset_thickening hr K)), null⟩

theorem Simultaneous.quadratic (h : Simultaneous (standard ℚ) kc x μ) :
    Quadratic (standard ℚ) kc x μ := by
  intro Ω ho pos δ hd
  obtain ⟨U, sub, posU, null⟩ := continuity_subset ho pos
  obtain ⟨β, hb, est⟩ := h U posU null 2 (by decide) δ hd (1/2) (by constructor <;> norm_num)
  refine ⟨β, hb, ?_⟩
  filter_upwards [eventually_gt_atTop 1, est] with X hx hX
  intro k hk R hR d indep excludes
  obtain ⟨π, surj, openπ, disj, unram, frob⟩ := kummer_signs indep excludes
  have hx0 : 0 < X := by linarith
  have card : (Nat.card (Signs k) : ℝ) ≤ X ^ (1-δ) := calc
    _ = (2 : ℝ) ^ (k : ℝ) := by rw [card_signs]; push_cast; rw [Real.rpow_natCast]
    _ ≤ 2 ^ ((1-δ) * Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ = _ := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hx0]
  have result := hX R hR (Signs k) card signs_sq π surj openπ disj unram
  have hN : 0 < mainTerm μ U X :=
    div_pos (mul_pos (ENNReal.toReal_pos posU.ne' (measure_ne_top _ _)) hx0)
      (Real.log_pos hx)
  have hr : 4 ≤ (⌈8/δ⌉₊ : ℝ) * (1/2) * δ := by
    linarith [(div_le_iff₀ hd.1).mp (Nat.le_ceil (8/δ))]
  obtain ⟨small, J, size, cosets⟩ := result.positive hx hN (by norm_num) hr
  have hit (a) (ha : 0 < count (standard ℚ) x U X R π a) :
      Occurs (standard ℚ) x Ω X R d a := by
    unfold count at ha
    obtain ⟨v, ⟨win, hv, mem⟩, e⟩ :=
      Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp ha).ne'
    subst a
    exact ⟨v, ⟨win, hv, sub mem⟩, frob v hv⟩
  constructor
  · rw [card_signs] at small
    push_cast at small
    exact le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun a ha hpos => ha (hit a hpos)))) small
  obtain ⟨l, hl, dim, τ, s, surjτ, ker, proj⟩ := signs_quotient J
  refine ⟨l, hl, ?_, s, ?_, ?_⟩
  · rw [← Nat.pow_le_pow_iff_right (show 1 < 2 by decide), dim, pow_add]
    exact Nat.mul_le_mul_left _ size
  · have e : (fun a : Signs k => fun j => ∏ i ∈ s j, a i) = τ :=
      funext fun a => funext fun j => (proj a j).symm
    rw [e]
    exact surjτ
  intro b
  obtain ⟨a, rfl⟩ := surjτ b
  obtain ⟨z, hz, hpos⟩ := cosets a
  obtain ⟨v, hv, symbols⟩ := hit _ hpos
  refine ⟨v, hv, fun j => ?_⟩
  have e : τ (a*z) = τ a := by
    rw [← ker, MonoidHom.mem_ker] at hz
    rw [map_mul, hz, mul_one]
  rw [← e, proj, Units.coe_prod]
  exact (map_prod (legendreSym.hom _) d (s j)).trans
    (Finset.prod_congr rfl (fun i _ => symbols i))

end Occurrence

section Families

private def omitSet (u : ℕ → Nat.Primes) (k : ℕ) : Finset Nat.Primes :=
  insert ⟨2, Nat.prime_two⟩ ((Finset.range k).image u)

private lemma omit_excludes (u : ℕ → Nat.Primes) (k : ℕ) :
    Excludes (omitSet u k) (fun i : Fin k => (u i).val) := by
  intro p hp
  constructor
  · intro e
    have eq : p = ⟨2, Nat.prime_two⟩ := Subtype.ext e
    exact hp (by subst p; exact Finset.mem_insert_self _ _)
  · intro i h
    have dvd : p.val ∣ (u i).val := by dsimp at h; exact_mod_cast h
    have e : p = u i := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property (u i).property).mp dvd)
    exact hp (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr i.isLt, e.symm⟩))

lemma independent_eligible {k : ℕ} (u : Fin k → Nat.Primes)
    (inj : Injective u) (hu : ∀ i, Eligible (standard ℚ) kc (u i)) :
    Independent kc (fun i => (u i).val) := by
  rintro s ⟨i, hi⟩ ⟨y, hy⟩
  let p := u i
  let d := ∏ j ∈ s, (u j).val
  have eq : d = p.val * ∏ j ∈ s.erase i, (u j).val :=
    (Finset.mul_prod_erase _ (fun j => (u j).val) hi).symm
  have dvd : p.val ∣ d := eq ▸ dvd_mul_right _ _
  have sq : (p.val : ℤ)^2 ∣ d := by
    have hy' := congrArg kc.val hy
    apply sq_dvd_of_fixed (y := y) (ratPlace p)
    · simpa [pow_two, d] using hy'.symm
    · exact_mod_cast dvd
    · intro σ hσ
      exact (kc.mem_fixingSubgroup_iff σ).mp
        ((hu i).2 (ratPlace p) rfl hσ) _ y.property
  have sq' : p.val ^ 2 ∣ d := by exact_mod_cast sq
  rw [pow_two, eq, mul_dvd_mul_iff_left p.property.ne_zero,
    p.property.prime.dvd_finsetProd_iff] at sq'
  obtain ⟨j, hj, hj'⟩ := sq'
  have same := (Nat.prime_dvd_prime_iff_eq p.property (u j).property).mp hj'
  exact (Finset.mem_erase.mp hj).1 (inj (Subtype.ext same.symm))

private lemma enumerate (P : Nat.Primes → Prop)
    (many : ∀ᶠ k : ℕ in atTop, k < {p | P p ∧ p.val ≤ k^2}.ncard) :
    ∃ u : ℕ → Nat.Primes, StrictMono (fun i => (u i).val) ∧
      (∀ p, P p ↔ p ∈ Set.range u) ∧
      ∀ᶠ k in atTop, (u k).val ≤ k^2 := by
  let s := Subtype.val '' {p | P p}
  have inf : s.Infinite := by
    intro fin
    obtain ⟨k, hk, hk'⟩ := (many.and (eventually_ge_atTop s.ncard)).exists
    exact (hk.trans_le (Set.ncard_le_ncard_of_injOn (t := s) Subtype.val
      (fun p hp => ⟨p, hp.1, rfl⟩) Subtype.val_injective.injOn fin)).not_ge hk'
  have := inf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat s
  choose u hu eq using (show ∀ i, ∃ p, P p ∧ p.val = (e i).val from
    fun i => (e i).property)
  have mono : StrictMono (fun i => (u i).val) := by
    simp_rw [eq]
    exact fun _ _ h => e.strictMono h
  have rng (p) : P p ↔ p ∈ Set.range u := by
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := e.surjective ⟨p.val, p, hp, rfl⟩
      exact ⟨i, Subtype.ext (by rw [eq, hi])⟩
    · rintro ⟨i, rfl⟩
      exact hu _
  refine ⟨u, mono, rng, ?_⟩
  filter_upwards [many] with k hk
  by_contra! big
  have sub : {p | P p ∧ p.val ≤ k^2} ⊆ u '' Set.Iio k := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨i, rfl⟩ := (rng p).mp hp
    exact ⟨i, mono.lt_iff_lt.mp (hp'.trans_lt big), rfl⟩
  have le := (Set.ncard_le_ncard sub ((Set.finite_Iio _).image u)).trans
    (Set.ncard_image_le (Set.finite_Iio k))
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at le
  exact hk.not_ge le

private lemma cost_omit (u : ℕ → Nat.Primes)
    (mono : StrictMono (fun i => (u i).val))
    (small : ∀ᶠ k in atTop, (u k).val ≤ k^2) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧
      ∀ k ≤ n, cost (omitSet u k) ≤ 4 * n * Real.log (2*n) := by
  filter_upwards [small, eventually_ge_atTop 2] with n hn ge
  have ge' : (2:ℝ) ≤ n := by exact_mod_cast ge
  refine ⟨by linarith, fun k hk => ?_⟩
  have card : (omitSet u k).card ≤ 2*n := by
    refine (Finset.card_insert_le _ _).trans ?_
    have : ((Finset.range k).image u).card ≤ k :=
      Finset.card_image_le.trans (Finset.card_range k).le
    omega
  calc
    _ ≤ ∑ _p ∈ omitSet u k, Real.log ((n:ℝ)^2) := by
      refine Finset.sum_le_sum fun p hp => Real.log_le_log
        (Nat.cast_pos.mpr p.property.pos) ?_
      norm_cast
      rcases Finset.mem_insert.mp hp with rfl | hp
      · change 2 ≤ _; nlinarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact le_trans (mono.monotone ((Finset.mem_range.mp hi).le.trans hk)) hn
    _ ≤ (2 * n) * (2 * Real.log (2*n)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.log_pow]
      norm_num
      apply mul_le_mul
      · exact_mod_cast card
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
          (by norm_num)
      · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      · positivity
    _ = _ := by ring

open Real in
lemma firstFamily_of_many
    (many : ∀ᶠ k : ℕ in atTop,
      k < {p | Eligible (standard ℚ) kc p ∧ p.val ≤ k^2}.ncard) :
    FirstFamily (standard ℚ) kc := by
  obtain ⟨u, mono, rng, small⟩ := enumerate _ many
  have bound := cost_omit u mono small
  refine ⟨u, omitSet u, mono, rng, ?_, bound.mono (fun k h => h.2 k le_rfl), ?_⟩
  · intro k
    refine ⟨independent_eligible (fun i => u i.val) ?_ ?_, omit_excludes _ _⟩
    · exact fun _ _ h => Fin.ext (mono.injective (congrArg Subtype.val h))
    · exact fun i => (rng _).mpr ⟨_,rfl⟩
  intro β hb
  have ht : Tendsto (fun X => ⌊logb 2 X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_logb_atTop (by norm_num))
  have slow := ((isLittleO_log_rpow_rpow_atTop 2 hb).const_mul_left
    (8 / (log 2)^2)).eventuallyLE
  filter_upwards [eventually_gt_atTop 1, ht.eventually bound, slow] with X hx h hX
  set n := ⌊logb 2 X⌋₊
  have hn : 0 < (n : ℝ) := h.1
  have le : (n : ℝ) ≤ logb 2 X :=
    Nat.floor_le (logb_pos (by norm_num) hx).le
  intro k hk
  calc
    _ ≤ 4 * n * log (2*n) := h.2 k (Nat.le_floor hk)
    _ ≤ 4 * n * (2*n) := by
      gcongr; exact log_le_self (by positivity)
    _ ≤ 4 * logb 2 X * (2 * logb 2 X) := by gcongr; linarith
    _ = (8 / (log 2)^2) * (log X)^(2:ℝ) := by rw [logb, rpow_two]; ring
    _ ≤ _ := (le_abs_self _).trans (le_trans hX (le_of_eq
      (abs_of_nonneg (rpow_nonneg (by linarith) _))))

end Families

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
