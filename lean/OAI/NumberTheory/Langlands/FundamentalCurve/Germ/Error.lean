module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Leak
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Kernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Exhaust

/-!
# Error cost

For a sum of interval waves plus an exact wave at the same mode,
control energy by the train's delta and the norm of the combined mixed degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
  {M : UDual G → Measure ℝ} {p : TimeMode G}

open scoped Classical in
def spill' (p q : TimeMode G) : ℝ :=
  spill p q + if q ∈ ({p, p.dual} : Finset _) then 1 else 0

lemma lid_spill' (hs : WaveSpectrum M) (p : TimeMode G) : Lid M (spill' p) := by
  classical
  refine (lid_spill hs p).add ⟨fun q => by split <;> norm_num, ?_⟩
  refine summable_of_ne_finset_zero (s := {p, p.dual}) ?_
  intro q hq
  rw [ite_eq_right hq]; simp

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] {Q : LProfile G}

def error (M : UDual G → Measure ℝ) (s : Train p)
    (A : p.Mat) : ℝ :=
  (s.delta + ‖s.val.coord p - A‖) ^ 2 * ∑' q, fee M q * spill' p q ^ 2

lemma error_nn (s : Train p) (A : p.Mat) : 0 ≤ error M s A :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => mul_nonneg (fee_nn ..) (sq_nonneg _))

lemma tendsto_error {α : Type} {l : Filter α} {s : α → Train p} {A : p.Mat}
    (hd : Tendsto (fun n => (s n).delta) l (𝓝 0))
    (hc : Tendsto (fun n => (s n).val.coord p) l (𝓝 A)) :
    Tendsto (fun n => error M (s n) A) l (𝓝 0) := by
  simpa [error] using ((hd.add (hc.sub_const A).norm).pow 2).mul_const
    (∑' q, fee M q * spill' p q ^ 2)

lemma Train.off (s : Train p) {q : TimeMode G} (hq : q ≠ TimeMode.triv G)
    (hne : q ≠ p) (hne' : q ≠ p.dual) :
    ‖s.val.coord q‖ ≤ s.delta * spill p q := by
  induction s using Train.induction with
  | nil => simp
  | cons w s ih =>
    rw [val_cons, LProfile.coord_add, delta_cons, add_mul]
    apply (norm_add_le ..).trans (add_le_add _ ih)
    have le : √(w.I.len) ≤ w.I.len := by
      have := w.I.long; change 1 ≤ w.I.len at this
      exact (Real.sqrt_le_left w.I.pos.le).mpr (by nlinarith)
    exact (w.off_coord hq hne hne').trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left w.b_nn (Real.sqrt_pos.mpr w.I.pos) le) (spill_nn ..))

private lemma estimate (hs : WaveSpectrum M) (s : Train p) {A : p.Mat}
    (hQ : PureWave M p Q) (he : Q.coord p = -A) :
    Summable (term M (s.val + Q)) ∧ bill M (s.val + Q) ≤ error M s A := by
  classical
  let c := s.delta + ‖s.val.coord p - A‖
  have hc : 0 ≤ c := add_nonneg s.delta_nn (norm_nonneg _)
  have bd (q) : term M (s.val + Q) q ≤ c ^ 2 * (fee M q * spill' p q ^ 2) := by
    rw [mul_left_comm, ← mul_pow]
    apply fee_mono M q (norm_nonneg _)
    intro hq
    unfold spill'
    split
    · rename_i heq
      apply le_trans _ (le_mul_of_one_le_right hc (le_add_of_nonneg_left (spill_nn ..)))
      have h : ‖(s.val + Q).coord p‖ ≤ c := by
        rw [LProfile.coord_add, he, ← sub_eq_add_neg]
        exact le_add_of_nonneg_left s.delta_nn
      simp only [Finset.mem_insert, Finset.mem_singleton] at heq
      rcases heq with rfl | rfl
      · exact h
      · rwa [norm_dual]
    · rename_i hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      rw [add_zero, LProfile.coord_add, pure_vanish hQ hne.1 hne.2 hq, add_zero]
      exact (s.off (costly_ne hs hq) hne.1 hne.2).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (spill_nn ..))
  have hi := (lid_spill' hs p).summable.mul_left (c ^ 2)
  have hi' := hi.of_nonneg_of_le (term_nn M _) bd
  rw [error, ← tsum_mul_left]
  exact ⟨hi', hi'.tsum_le_tsum bd hi⟩

lemma error_bound (hs : WaveSpectrum M) (s : Train p) {A : p.Mat}
    (hQ : PureWave M p Q) (he : Q.coord p = -A) :
    bill M (s.val + Q) ≤ error M s A :=
  (estimate hs s hQ he).2

lemma Train.compact (s : Train p) : HasCompactSupport s.val.toFun := by
  induction s using Train.induction with
  | nil => exact HasCompactSupport.zero
  | cons w s ih =>
    rw [val_cons]; exact w.piece.hasCompactSupport.add ih

lemma Train.good (hs : WaveSpectrum M) (s : Train p) : Good M s.val := by
  refine Good.stopped ?_ (stop_compact s.compact)
  simpa using (estimate hs s (A := 0) (PureWave.zero ..) (by simp)).1

open Set Real

lemma time_kappa : MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (kappa G) volume :=
  preserving_toAdd.comp measurePreserving_fst

set_option backward.isDefEq.respectTransparency.types false in
lemma Wave.moment (w : Wave p) :
    w.val.moment ≤ √(exp w.I.r) * (2 * w.b) := by
  let c := √(exp w.I.r) * (2 * w.b)
  have hs : kappa G w.slab = ENNReal.ofReal w.I.len := by
    rw [show kappa G w.slab = volume (Ioo w.I.l w.I.r) from
      time_kappa.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    rfl
  have ub : (∫ z, w.slab.indicator (fun _ => c / w.I.len) z ∂kappa G) = c := by
    rw [integral_indicator w.isOpen.measurableSet, setIntegral_const, smul_eq_mul,
      measureReal_def, hs, ENNReal.toReal_ofReal w.I.pos.le, mul_div_cancel₀ _ w.I.pos.ne']
  apply le_of_le_of_eq _ ub
  apply integral_mono w.val.integrable_weight
  · exact (integrable_indicator_iff w.isOpen.measurableSet).mpr
      (integrableOn_const (by rw [hs]; simp))
  intro z
  change scale z * w.val z ≤ _
  rw [← Real.mul_self_sqrt (scale_pos z).le, mul_assoc]
  change √(scale z) * w.val.signal z ≤ _
  simp only [Wave.slab, indicator, mem_ofPred_eq]
  split
  · rename_i hz
    calc
      _ ≤ √(exp w.I.r) * (w.I.len⁻¹ * (2 * w.b)) := by
        apply mul_le_mul (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hz.2.le)) _
          (w.val.signal_nonneg _) (by positivity)
        rw [w.signal, ite_eq_left hz]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr w.I.pos.le)
        linarith [(abs_le.mp (w.abs_cross z)).2, w.b_nn]
      _ = _ := by unfold c; ring
  · rename_i hz; rw [w.signal, ite_eq_right hz, mul_zero]

/-- Prescribe any added mixed degree in the limit. -/
theorem train_exists (hp : p ≠ TimeMode.triv G) {A : p.Mat} (hA : A ∈ p.alg) :
    ∃ s : ℕ → Train p, Tendsto (fun n => (s n).delta) atTop (𝓝 0) ∧
      Tendsto (fun n => (s n).val.moment) atTop (𝓝 0) ∧
      Tendsto (fun n => (s n).val.coord p) atTop (𝓝 A) := by
  have g : 0 < gain p := by
    have := p.orbitCard_pos
    have := p.dim_pos_real
    unfold gain; positivity
  let c := (gain p)⁻¹ • A
  let b := 2 * (‖c‖ / √(p.dim : ℝ))
  let w (n : ℕ) : Wave p :=
    ⟨⟨-2 * n - 1, -n, by linarith⟩, b, c, p.alg.smul_mem hA _, le_rfl⟩
  have hn : Tendsto (fun n => (w n).I.len) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ -n - (-2 * n - 1) by linarith)
      tendsto_natCast_atTop_atTop
  refine ⟨fun n => .cons (w n) .nil, ?_⟩
  simp only [Train.delta_cons, Train.delta_nil, Train.val_cons, Train.val_nil, add_zero]
  refine ⟨(tendsto_const_nhds (x := b)).div_atTop (Real.tendsto_sqrt_atTop.comp hn), ?_, ?_⟩
  · have h : Tendsto (fun n => exp (w n).I.r) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun _ => LProfile.moment_nonneg _) (fun n => (w n).moment) ?_
    simpa using h.sqrt.mul_const (2 * b)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim : Tendsto (fun n => b / (w n).I.len * spill p p) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := b)).div_atTop hn).mul_const (spill p p)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
    have h := (w n).at_coord hp
    rwa [show gain p • (w n).c = A from smul_inv_smul₀ g.ne' A] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
