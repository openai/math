module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Charts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart.Rebin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Closure

/-!
# Full ridge averaging

Take fixed small widening of the band; then use the restricted
result at a fixed sufficiently large coarse grid. Choose new
threshold on J, q. No growth relation remains.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Filter Finset Chart
open Real (log)
open scoped Topology

def allowance (a b ℓ CF : ℝ) (q N : ℕ) : ℝ :=
  (1/a - 1/b) * (log N + CF * q / ℓ^2)

variable {d R CI a b ℓ CF : ℝ}

def margin (a b ℓ d R CI CF m : ℝ) : Prop :=
  (m^2 * (1/a - 1/(b*m))) * (CI + CF/(ℓ+log m)^2) + 8 * slip d R CI m ≤
  (1/a - 1/b) * (CI + (CF+1)/ℓ^2)

theorem width (d R CI CF : ℝ) (ha : 0 < a) (hb : a < b)
    (hl : 0 < ℓ) (ht : ℓ < log 2) :
    ∃ m : ℝ, 1 < m ∧ ℓ + log m < log 2 ∧ margin a b ℓ d R CI CF m := by
  let f := fun m => (m^2 * (1/a - 1/(b*m))) * (CI + CF/(ℓ+log m)^2) + 8 * slip d R CI m
  have bp := ha.trans hb
  have hm : ℓ + log 1 ≠ 0 := by simpa using hl.ne'
  have hf : ContinuousAt f 1 := by
    unfold f slip
    fun_prop (disch := positivity)

  have c := sub_pos.mpr (one_div_lt_one_div_of_lt ha hb)
  have hf1 : f 1 < (1/a - 1/b) * (CI + (CF+1)/ℓ^2) := by
    simp only [f, slip, one_pow, one_mul, mul_one, Real.log_one, sub_self, mul_zero, add_zero]
    gcongr
    linarith
  have hg : ContinuousAt (fun m => ℓ + log m) 1 := by fun_prop (disch := positivity)
  have h : ∀ᶠ m in 𝓝[>] (1 : ℝ), 1 < m ∧ ℓ + log m < log 2 ∧ margin a b ℓ d R CI CF m := by
    filter_upwards [self_mem_nhdsWithin,
      (hg.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show ℓ + log 1 < log 2 by simpa)),
      (hf.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hf1)] with m hm ht hf
    exact ⟨hm, ht, le_of_lt hf⟩
  exact h.exists

theorem margin.adjust {m} (h : margin a b ℓ d R CI CF m) (ha : 0 < a) (hb : a < b)
    (hm : 1 ≤ m) {q N : ℕ} (hn : log N ≤ CI * q) :
    m^2 * allowance a (b*m) (ℓ+log m) CF q N + 8 * q * slip d R CI m ≤
    allowance a b ℓ (CF+1) q N := by
  let t := m^2 * (1/a - 1/(b*m)) - (1/a - 1/b)
  have bp := ha.trans hb
  have ht : 0 ≤ t := by
    have c := sub_pos.mpr (one_div_lt_one_div_of_lt ha hb)
    refine sub_nonneg.mpr ((le_mul_of_one_le_left c.le (one_le_pow₀ hm (n := 2))).trans ?_)
    gcongr
    exact le_mul_of_one_le_right bp.le hm
  unfold margin at h
  unfold allowance
  linear_combination (q:ℝ)*h + t*hn

theorem transfer {J q N : ℕ} (T : Chart J) (hT : T.Near)
    (ha : 0 < a) (hb : a < b) (hl : 0 < ℓ) (hd : 1 ≤ d) (hR : 1 ≤ R) (hc : 1 ≤ CI)
    (hm : margin a b ℓ d R CI CF T.m)
    (hlog : log (1 + 2 * (T.H:ℝ)^2) ≤ q) (hn : log N ≤ CI * q)
    {M} (hM : 1 ≤ M) (Y) :
    let C := charge d R CI (ℓ + log T.m) (T.m*M) T.H q N Y
    let A := allowance a (b*T.m) (ℓ+log T.m) CF q N
    (∀ k ∈ range T.H, 0 ≤ C k) →
    (∑ k ∈ range T.H, alpha T.H k ^ 2 * C k) ≤ T.H / (2 * (T.m*M)) * q * A →
    (∑ j ∈ range J, alpha J j ^ 2 * T.cost d R CI ℓ M q N (Y ∘ T.g) j) ≤
      J / (2 * M) * q * allowance a b ℓ (CF+1) q N := by
  intro C A hC hA
  let f k := alpha T.H k ^ 2 * C k
  have hM' := zero_lt_one.trans_le hM
  have hh := T.pos
  have mm := zero_lt_one.trans_le T.one_le
  let e := slip d R CI T.m
  have he : 0 ≤ e := by
    have d0 := zero_le_one.trans hd
    have R0 := zero_le_one.trans hR
    have c0 := zero_le_one.trans hc
    have := Real.log_nonneg T.one_le
    have := sub_nonneg.mpr T.one_le
    unfold e slip
    positivity
  have hf : ∑ j ∈ range J, f (T.g j) ≤ J / (2 * M) * q * A := by
    refine (hT.sums f (fun k hk =>
      mul_nonneg (sq_nonneg _) (hC k (mem_range.mpr hk)))).trans ?_
    refine (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ T.m * J / T.H)).trans_eq ?_
    field_simp
  calc
    _ ≤ ∑ j ∈ range J, (T.m^2 * f (T.g j) + 2^2 * ((q:ℝ)^2/M * e)) := by
      refine sum_le_sum fun j hj => ?_
      replace hj := mem_range.mp hj
      refine (mul_le_mul_of_nonneg_left
        (T.cost_le hT hd hR hc hl.le hlog hn hM Y hj) (sq_nonneg _)).trans ?_
      rw [mul_add]
      change alpha J j ^2 * C (T.g j) + alpha J j ^2 * ((q:ℝ)^2/M * e) ≤ _
      unfold f
      rw [← mul_assoc (T.m^2), ← mul_pow]
      have hp := hC _ (mem_range.mpr (T.first hj))
      have := alpha_pos J j
      gcongr
      · exact T.starts hj
      · exact (alpha_lt_two hj).le
    _ ≤ T.m^2 * (J / (2 * M) * q * A) + J * (2^2 * ((q:ℝ)^2/M * e)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      gcongr
    _ = J / (2 * M) * q * (T.m^2 * A + 8 * q * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm.adjust ha hb T.one_le hn) (by positivity)

public theorem charts : Charts := by
  intro d C hd hC
  obtain ⟨CF, hCF, h⟩ := bound d C hd hC
  refine ⟨CF+1, by linarith, ?_⟩
  intro R CI a b ℓ hR hc ha hb he ht
  have hl : 0 < ℓ := he.symm ▸ Real.log_pos ((one_lt_div ha).mpr hb)
  obtain ⟨m, hm, ht', margin⟩ := width d R CI CF ha hb hl ht
  have bp := ha.trans hb
  have mp := zero_lt_one.trans hm
  have hb' : a < b*m := hb.trans_le (le_mul_of_one_le_right bp.le hm.le)
  have he' : ℓ + log m = log (b*m/a) := by
    rw [he, mul_div_right_comm, Real.log_mul (by positivity) mp.ne']
  obtain ⟨U, hU⟩ := h R CI a (b*m) _ hR hc ha hb' he' ht'
  obtain ⟨H, grids, hH, hH0⟩ := ((exists_near hm).and
    ((eventually_ge_atTop U).and (eventually_gt_atTop 0))).exists
  obtain ⟨V, hV⟩ := eventually_atTop.mp grids
  obtain ⟨W, hW⟩ := exists_nat_gt (log (1 + 2 * (H:ℝ)^2))
  refine ⟨max (max H V) W, ?_⟩
  intro J q N _ hq hN hJ hq' hn hdvd
  have hlog : log (1 + 2 * (H:ℝ)^2) ≤ q :=
    hW.le.trans (Nat.cast_le.mpr (by omega))
  have hi : H ≤ CI * (q:ℝ) :=
    (Nat.cast_le.mpr (by omega : H ≤ q)).trans (le_mul_of_one_le_left (by positivity) hc)
  have hqU : U ≤ q := by omega
  obtain ⟨T, rfl, rfl, hT⟩ := hV J (by omega)
  use T
  intro M hM S
  obtain ⟨Y, hy, low⟩ := hU T.H q N hH0 hq hN hH hqU hi hn hdvd
    _ (T.one_le_prod hM) S
  refine ⟨Y ∘ T.g, T.good_coarse hT ha hb hM hq hN S hy, ?_⟩
  rw [mul_assoc (_ * (q:ℝ))]
  refine transfer T hT ha hb hl hd hR hc margin hlog hn hM Y ?_ ?_
  · intro k hk
    exact charge_nonneg hd hR hc ha hb' he' ht' (T.one_le_prod hM)
      hH0 hq hN hdvd S hy (mem_range.mp hk)
  · unfold allowance
    rw [← mul_assoc]
    exact low

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
