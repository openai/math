module

public import OAI.NumberTheory.ABC.Rational.IntegerObstruction
public import OAI.NumberTheory.ABC.Obstruction
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Transfer the finite obstruction to integer probes

We apply the finite obstruction over ℚ. The norm argument itself
works over any number field, using the product formula normalized as in
`Transcendence.Arith.Gauge`.

For three divisors `d i` and desired saving `s`, the place cost budget is

`(∑ i, log |d i|ᵥ) - arch(v,s)`.

Its mean is exactly `-s`. At infinity pay from the size bound on
the first probe. At a finite place at most one divisor can be a non-unit,
so we can take its probe; if there is none, any probe works.
-/

namespace OAI.NumberTheory.ABC.Rational
open Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type} [Field K] [NumberField K]

private lemma choose_divisor {d : Fin 3 → ℕ}
    (hc : Pairwise fun i j => (d i).Coprime (d j)) (v : FinPlace K) :
    ∃ i, ∀ j ≠ i, v.abv (d j) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i, v.resPrime.val ∣ d i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  refine ⟨i, fun j hji => ?_⟩
  have hn : (d j : 𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn

private lemma inf_abv_int (v : InfinitePlace K) (n : ℤ) :
    (Place.inf v).abv n = |(n : ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)

private lemma fin_abv_le_one (v : FinPlace K) (n : ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n : 𝓞 K)

section
variable {Row Col : Type} {M : Fin 3 → Matrix Row Col ℤ} {s h : ℝ}

public lemma Saving.place (hs : Saving s M) :
    ∃ f : Place K → ℝ, HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c, v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -, hc, hdiv, hbound⟩ := hs
  have hm : HasMean (fun v : Place K => ∑ i, log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v : Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i, log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0, fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he, arch_eq (v := Place.inf w) rfl, inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i, hi⟩ := choose_divisor hc w
    refine ⟨i, fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin, arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k, hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk, Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji, log_one]

public lemma place_upper {b : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ exp b) (v : Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int, arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), exp_zero]
    exact fin_abv_le_one w _

private lemma GoodProbe.upper (hs : GoodProbe s h M) (v : Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3 * h)) :=
  place_upper (hs.1 i r c) v

end

private noncomputable def mkData (K : Type) [Field K] [NumberField K]
    {σ : Scale} (seed : Seed σ) {T : ℕ} (hT : 0 < T)
    {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect : log (Fintype.card Row) ≤ σ.n + log (Fintype.card Col))
    (hM : ∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1, by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T * seed.H i
  h_pos i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply, map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f, hf, h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [Matrix.map_apply, map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c', Int.cast_zero]
  aspect := aspect

open Filter

/-- The number-field obstruction with K=ℚ implies the integer one. -/
public theorem integerObstruction_of_finiteObstruction :
    FiniteObstruction → IntegerObstruction := by
  rintro h σ seed ⟨growth, hT⟩
  apply h σ seed ℚ
  refine ⟨growth, (hT.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro T ⟨⟨Row, Col, _, _, _, _, _, M, hr, hc, ha, hM, hp⟩, hTpos⟩
  let d := mkData ℚ seed hTpos M ha hM
  refine ⟨d, fun _ => rfl, hr, hc, hp.mono ?_⟩
  rintro p ⟨hp, hcert⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  exact hcert target

end OAI.NumberTheory.ABC.Rational
