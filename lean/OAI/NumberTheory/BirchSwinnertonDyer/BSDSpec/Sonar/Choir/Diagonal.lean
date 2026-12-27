module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Chant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Diagonal

/-!
# Prime diagonal and proper prime powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open BSD.Sonar
open scoped ComplexConjugate

variable (P : Profile)

/-! ## Estimates from local bounds -/

private lemma atom_bound (U : Voice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖atom base (tones U.D) i‖ ≤ C * Real.exp (-7/16 * time base i) := by
  obtain ⟨C,h⟩ := U.beacon.weil
  refine ⟨16*|C|, by positivity, fun i => ?_⟩
  let t := time base i
  rw [atom, norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, ← tick, abs_of_pos (tick_pos i.1)]
  have l : tick i.1 ≤ 16 * Real.exp (t/16) :=
    (tick_le i).trans (show t ≤ _ by linarith [Real.add_one_le_exp (t/16)])
  have := tick_pos i.1
  grw [h, le_abs_self C]
  rw [← base_band.exp_time, ← Real.exp_half]
  calc
    _ ≤ (16 * Real.exp (t/16)) * (|C| * Real.exp (t/2)) / Real.exp t := by
      gcongr
    _ = 16 * |C| * (Real.exp (t/16) * Real.exp (t/2) / Real.exp t) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_sub, show t/16+t/2-t = -7/16*t by ring]

private lemma note_bound (U : Voice) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃q : Pitch⦄, q.Valid → ∀ u ∈ q.range, ∀ k,
        ‖note P q U u k‖ ≤ C * Real.exp (-q.L/32 - 3/8 * q.freq k) := by
  obtain ⟨C,hC,h⟩ := atom_bound U
  obtain ⟨B,hB,b⟩ := psi_bounded P
  refine ⟨B*C, by positivity, fun q hq u hu k => ?_⟩
  by_cases hz : note P q U u k = 0
  · rw [hz, norm_zero]; positivity
  have r := (note_support P q hq hu U hz).1
  have hl : 1 ≤ Real.sqrt q.L := by rw [Real.one_le_sqrt]; linarith [hq.L]
  rw [note, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) hl).trans ?_
  grw [b hq, h]
  rw [mul_comm _ B, mul_assoc B, ← Pitch.freq]
  gcongr
  linarith [hq.L_pos]

private lemma note_sum (U : Voice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ u ∈ q.range, ∀ v : q.Pool,
      ∀ s : Finset q.Slot, ∀ r : ℝ, (∀ j ∈ s, r ≤ q.freq (v,j)) →
        ∑ j ∈ s, ‖note P q U u (v,j)‖ ≤
          C * Real.exp (-(1/64)*q.L) * Real.exp (-(3/8)*r) := by
  obtain ⟨C,hC,h⟩ := note_bound P U
  refine ⟨(6*64)*C, by positivity, fun q hq u hu v s r hr => ?_⟩
  have count : (s.card:ℝ) ≤ (6*64) * Real.exp (q.L/64) := by
    refine (Nat.cast_le.mpr s.card_le_univ).trans ((q.slot_card hq).trans ?_)
    linarith [Real.add_one_le_exp (q.L/64)]
  calc
    _ ≤ ∑ _j ∈ s, C * Real.exp (-q.L/32 - 3/8*r) := Finset.sum_le_sum fun j hj =>
      (h hq u hu _).trans (by have := hr j hj; gcongr)
    _ ≤ ((6*64) * Real.exp (q.L/64)) * (C * Real.exp (-q.L/32 - 3/8*r)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by
      rw [mul_mul_mul_comm _ _ C, ← Real.exp_add, mul_assoc ((6*64)*C), ← Real.exp_add]
      ring_nf

theorem note_small (U : Voice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ u ∈ q.range, ∀ v : q.Pool,
        ∑ j, ‖note P q U u (v,j)‖ ≤ C * Real.exp (-(1/64)*q.L) := by
  obtain ⟨C,hC,h⟩ := note_sum P U
  refine ⟨C, hC, fun q hq u hu v => ?_⟩
  simpa only [mul_zero, Real.exp_zero, mul_one] using
    h hq u hu v Finset.univ 0 (fun _ _ => (base_band.time_pos _).le)

private lemma proper_freq (q : Pitch) (v : q.Pool) :
    ∀ j ∈ Finset.univ.erase (0 : q.Slot), 2*tick v.val ≤ q.freq (v,j) := by
  intro j hj
  have hn : (1:ℝ) ≤ j.val := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)) : 1 ≤ j.val)
  rw [q.freq_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) (tick_pos _).le

private lemma proper_series :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Pitch,
      ∑ v : q.Pool, (Real.exp (-(3/8)*(2*tick v.val)))^2 ≤ B := by
  let w (v : Place) := (Real.exp (-(3/8)*(2*tick v)))^2
  have hs : Summable w := by
    refine (base_band.summable_q (by norm_num : (1:ℝ) < 3/2)).congr (fun v => ?_)
    have pos : 0 < (base v:ℝ) := by exact_mod_cast (base_prime v).pos
    rw [Real.rpow_def_of_pos pos]
    dsimp [w,tick]
    rw [sq, ← Real.exp_add]
    ring_nf
  refine ⟨∑' v, w v, tsum_nonneg (fun _ => sq_nonneg _), fun q => ?_⟩
  have := hs.sum_le_tsum (Finset.univ.map ⟨_,q.pool_injective⟩) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_map] at this
  exact this

private lemma point_bound {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ j ∈ s, x j * conj (y j)‖ ≤ (∑ j ∈ s, ‖x j‖) * (∑ j ∈ s, ‖y j‖) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun j hj => ?_))
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) hj)
    (norm_nonneg _)

private lemma proper_diagonal (U V : Voice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ r ∈ q.range, ∀ s ∈ q.range,
        ‖∑ v, ∑ j ∈ Finset.univ.erase (0 : q.Slot),
            note P q U r (v,j) * conj (note P q V s (v,j))‖ ≤
          C * Real.exp (-(1/32)*q.L) := by
  obtain ⟨B,hB,b⟩ := proper_series
  obtain ⟨C,hC,c⟩ := note_sum P U
  obtain ⟨D,hD,d⟩ := note_sum P V
  refine ⟨C*D*B, by positivity, fun q hq r hr s hs => ?_⟩
  rw [mul_right_comm _ B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b q) (by positivity))
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun v _ => ?_))
  refine (point_bound _ (fun j => note P q U r (v,j)) (fun j => note P q V s (v,j))).trans ?_
  refine (mul_le_mul (c hq r hr v _ _ (proper_freq q v)) (d hq s hs v _ _ (proper_freq q v))
    (by positivity) (by positivity)).trans ?_
  rw [show -(1/32)*q.L = -(1/64)*q.L + -(1/64)*q.L by ring, Real.exp_add]
  exact le_of_eq (by ring)

/-! ## First powers -/

private def window (q : Pitch) (r s t : ℝ) : ℂ :=
  ((psi P q (t-r) * psi P q (t-s) / q.L : ℝ) : ℂ)

section
variable {q : Pitch} (hq : q.Valid)
include hq

private lemma window_support {r s t : ℝ} (hr : r ∈ q.range) (h : window P q r s t ≠ 0) :
    t ∈ Icc (15*q.L/16) q.cap :=
  psi_support P hq hr (fun z => h (by rw [window,z,zero_mul,zero_div,Complex.ofReal_zero]))

private lemma window_cpt {r s : ℝ} (hr : r ∈ q.range) :
    HasCompactSupport (window P q r s) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ => window_support P hq hr) isClosed_Icc)

private lemma deriv_window (r s t : ℝ) :
    HasDerivAt (window P q r s)
      (((deriv (psi P q) (t-r) * psi P q (t-s) +
         psi P q (t-r) * deriv (psi P q) (t-s)) / q.L : ℝ) : ℂ) t := by
  have d := (psi_smooth P hq).differentiable (by simp)
  have h (u) : HasDerivAt (fun t => psi P q (t-u)) (deriv (psi P q) (t-u)) t := by
    simpa only [mul_one] using! (d _).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const u)
  exact (((h r).mul (h s)).div_const _).ofReal_comp

private lemma fee : 1 ≤ Real.sqrt q.w * q.L := by
  have w : q.w ≤ Real.sqrt q.w := by
    rw [Real.le_sqrt hq.w_pos.le hq.w_pos.le, sq]
    exact mul_le_of_le_one_right hq.w_pos.le hq.w_le
  refine le_trans (b := q.D) (by linarith [hq.large]) ?_
  exact mul_le_mul_of_nonneg_right w hq.L_pos.le

end

private lemma by_cost {f f' : ℝ → ℂ} {g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hi : Integrable g) (hb : ∀ t, ‖f' t‖ ≤ g t) (hC : (∫ t, g t) ≤ C) :
    VariationBound f univ C :=
  let i := hi.mono' hc.aestronglyMeasurable (.of_forall hb)
  (VariationBound.of_integral_deriv hd i).mono ((integral_mono i.norm hi hb).trans hC)

private theorem window_var :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ r s, VariationBound (window P q r s) univ V := by
  obtain ⟨B,hB,b⟩ := deriv_psi_bounded P
  obtain ⟨C,hC,c⟩ := psi_L1 P
  refine ⟨B * (C+C), by positivity, fun q hq r s => ?_⟩
  have ir := (psi_shift_int P hq r).abs
  have i := (psi_shift_int P hq s).abs
  have l := hq.L_pos
  refine by_cost (deriv_window P hq r s) ?_
    (g := fun t => B * (|psi P q (t-s)| + |psi P q (t-r)|) / q.L)
    (((i.add ir).const_mul B).div_const _) ?_ ?_
  · have := psi_continuous P hq
    have := (psi_smooth P hq).continuous_deriv (by simp)
    fun_prop
  · intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos l]
    grw [abs_add_le]
    rw [abs_mul, abs_mul]
    grw [b hq, b hq]
    exact le_of_eq (by ring)
  · rw [integral_div, integral_const_mul, integral_add i ir]
    simp_rw [integral_sub_right_eq_self (fun t => |psi P q t|)]
    grw [c hq]
    rw [← add_div, ← mul_div_assoc, div_div]
    exact div_le_self (by positivity) (fee hq)

private def firstMass (U V : Voice) (w : ℝ → ℂ) (v : Place) :=
  atom base (tones U.D) (v,0) * conj (atom base (tones V.D) (v,0)) * w (tick v)

private lemma prime_sum {q : Pitch} (hq : q.Valid) (U V : Voice) {r s : ℝ}
    (hr : r ∈ q.range) :
    ∑ᶠ v, firstMass U V (window P q r s) v =
      ∑ v, note P q U r (v,0) * conj (note P q V s (v,0)) := by
  rw [finsum_on _ q.pool_injective]
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    have e : q.freq (v,0) = tick v.val := by simp [q.freq_eq]
    rw [firstMass, window, note, note, e, show q.code (v,0) = (v.val,0) from rfl,
      map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, div_mul_div_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hq.L_pos.le]
    push_cast
    ring
  · intro v hv
    exact ⟨⟨v,(window_support P hq hr (right_ne_zero_of_mul hv)).2⟩,rfl⟩

private lemma overlap_eq (q : Pitch) (r s : ℝ) :
    (∫ t : ℝ, (t : ℂ) * window P q r s t) = overlap P q r s := by
  rw [overlap, ← integral_div, ← integral_complex_ofReal]
  simp only [window, ← Complex.ofReal_mul, ← mul_div_assoc, ← mul_assoc]

private theorem prime_diagonal (U V : Voice) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ r ∈ q.range, ∀ s : ℝ,
        ‖(∑ v, note P q U r (v,0) * conj (note P q V s (v,0))) -
            (multiplicity U V : ℂ) * overlap P q r s‖ ≤
          C * Real.exp (-c*q.L) := by
  obtain ⟨η,hη,C,hC,h⟩ :=
    Trace.Moment.diagonal _ _ _ _ _ _ U.av V.av U.idem V.idem U.proj V.proj
  obtain ⟨W,hW,w⟩ := window_var P
  refine ⟨η*15/16,C*W,by positivity, by positivity, fun q hq r hr s => ?_⟩
  rw [← prime_sum P hq U V hr, ← overlap_eq, mul_right_comm C W,
    show -(η*15/16)*q.L = -η*(15*q.L/16) by ring]
  exact h _ (by linarith [hq.L]) (window P q r s) (window_cpt P hq hr)
    (fun _ ht => (window_support P hq hr ht).1) W (w hq r s)

/-- The Gram form of exponential coefficients. -/
def chord {κ : Type} [Fintype κ] (a b : κ → ℂ) := ∑ k, a k * conj (b k)

theorem note_diagonal (U V : Voice) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ r ∈ q.range, ∀ s ∈ q.range,
        ‖chord (note P q U r) (note P q V s) -
            (multiplicity U V : ℂ) * overlap P q r s‖ ≤
          C * Real.exp (-c*q.L) := by
  obtain ⟨c,C,hc,hC,h⟩ := prime_diagonal P U V
  obtain ⟨D,hD,d⟩ := proper_diagonal P U V
  refine ⟨min c (1/32),D+C,by positivity, by positivity, fun q hq r hr s hs => ?_⟩
  have split (f : q.Slot → ℂ) : ∑ j, f j = (∑ j ∈ Finset.univ.erase 0, f j) + f 0 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  rw [chord, Fintype.sum_prod_type]
  simp_rw [split]
  rw [Finset.sum_add_distrib, add_sub_assoc, add_mul]
  refine (norm_add_le ..).trans ((add_le_add (d hq r hr s hs) (h hq r hr s)).trans ?_)
  have := hq.L_pos
  gcongr
  · exact min_le_right ..
  · exact min_le_left ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
