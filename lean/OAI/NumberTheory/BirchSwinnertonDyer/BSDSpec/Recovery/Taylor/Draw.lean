module
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Expansion
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# One random coefficient per interval
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

open MeasureTheory ProbabilityTheory

private def avg (f : ℕ → ℝ) (k : ℕ) : ℝ := (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, f j

private theorem deleted {S : Set ℕ} {C : ℝ} (hs : Sparse S) (f : ℕ → ℝ)
    (bd : ∀ j, f j ∈ Set.Icc 0 C)
    (ht : Tendsto f (atTop ⊓ 𝓟 Sᶜ) (𝓝 0)) : Tendsto (avg f) atTop (𝓝 0) := by
  classical
  let g j := if j ∈ S then 0 else f j
  let cost k := ((S ∩ Set.Iio k).ncard : ℝ) / k
  have cut : Tendsto g atTop (𝓝 0) := by
    intro s sn
    change ∀ᶠ j in atTop, g j ∈ s
    filter_upwards [eventually_inf_principal.mp (ht.eventually (eventually_mem_set.mpr sn))]
      with j hj
    dsimp [g]
    split
    · exact mem_of_mem_nhds sn
    · exact hj ‹_›
  have upper : Tendsto (fun k => avg g k + cost k * C) atTop (𝓝 0) := by
    have t : Tendsto cost atTop (𝓝 0) := hs
    simpa [avg] using cut.cesaro.add (t.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (bd j).1)) ?_
  intro k
  have card : (S ∩ Set.Iio k).ncard = ((Finset.range k).filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp [and_comm]
  have cover : f ≤ fun j => g j + if j ∈ S then C else 0 := by
    intro j
    dsimp [g]
    split
    · simpa using (bd j).2
    · simp
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range k) fun j _ => cover j)
    (by positivity : 0 ≤ (k : ℝ)⁻¹))
  apply le_of_eq
  dsimp [avg, cost]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card]
  ring

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem persists {X : ℕ → Ω → ℝ} {C L : ℝ}
    (bd : ∀ j ω, X j ω ∈ Set.Icc 0 C) (meas : ∀ j, Measurable (X j))
    (indep : iIndepFun X μ) (pos : 0 < L)
    (mean : Tendsto (fun j => ∫ ω, X j ω ∂μ) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, ∀ S : Set ℕ, Sparse S →
      ¬ Tendsto (fun j => X j ω) (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) := by
  have lp j : MemLp (X j) 2 μ := by
    refine MemLp.of_bound (meas j).aestronglyMeasurable C
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (bd j ω).1]
    exact (bd j ω).2
  let Y k ω := avg (fun j => X j ω) k
  have lpY k : MemLp (Y k) 2 μ :=
    (memLp_finsetSum _ (fun j _ => lp j)).const_mul _
  let E k := ∫ ω, Y k ω ∂μ
  have e : Tendsto E atTop (𝓝 L) := by
    refine mean.cesaro.congr fun k => ?_
    unfold E Y avg
    rw [integral_const_mul, integral_finsetSum]
    exact fun j _ => (lp j).integrable (by norm_num)
  have v : Tendsto (fun k => Var[Y k; μ]) atTop (𝓝 0) := by
    let B := ((C - 0)/2)^2
    have up : Tendsto (fun k : ℕ => B / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (.of_forall fun k => variance_nonneg ..) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have eq : Y k = fun ω => (k : ℝ)⁻¹ * (∑ j ∈ Finset.range k, X j) ω := by
      ext; simp [Y, avg]
    rw [eq, variance_const_mul, IndepFun.variance_sum (fun j _ => lp j)
      (fun _ _ _ _ ne => indep.indepFun ne)]
    calc _ ≤ (k : ℝ)⁻¹^2 * ∑ _j ∈ Finset.range k, B :=
               mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                 variance_le_sq_of_bounded (.of_forall (bd j)) (meas j).aemeasurable)
                 (sq_nonneg _)
         _ = _ := by simp; field_simp
  have conv : TendstoInMeasure μ (fun k ω => Y k ω - E k) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_norm.mpr fun ε h => ?_
    simp only [sub_zero, Real.norm_eq_abs]
    have up := ENNReal.tendsto_ofReal (v.div_const (ε^2))
    rw [zero_div, ENNReal.ofReal_zero] at up
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun _ => bot_le)
      fun k => meas_ge_le_variance_div_sq (lpY k) h
  obtain ⟨k, mono, ae⟩ := conv.exists_seq_tendsto_ae
  filter_upwards [ae] with ω hw S hs ht
  have t : Tendsto (fun j => Y (k j) ω) atTop (𝓝 L) := by
    simpa [Function.comp_def] using hw.add (e.comp mono.tendsto_atTop)
  apply pos.ne'
  exact tendsto_nhds_unique t ((deleted hs _ (fun j => bd j ω) ht).comp mono.tendsto_atTop)

end

variable (a b : ℕ → ℕ)

private theorem draw_avg (f : ℕ → ℝ) (j : ℕ) :
    (∫ i, f (a j + (i j : Fin (b j + 1)).val) ∂draws b) =
      avg (fun n => f (a j + n)) (b j + 1) := by
  let g : Fin (b j + 1) → ℝ := fun n => f (a j + n.val)
  change (∫ i, g (i j) ∂draws b) = _
  have mg : Measurable g := measurable_of_finite _
  rw [← integral_map (measurable_pi_apply j).aemeasurable mg.aestronglyMeasurable,
    draws, Measure.infinitePi_map_eval, integral_fintype (Integrable.of_finite ..),
    avg, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  rfl

private theorem persists_draw {L C : ℝ} (f : ℕ → ℝ) (bd : ∀ n, f n ∈ Set.Icc 0 C)
    (pos : 0 < L)
    (mean : Tendsto (fun j => avg (fun n => f (a j + n)) (b j + 1)) atTop (𝓝 L)) :
    ∀ᵐ i ∂draws b, ∀ S : Set ℕ, Sparse S →
      ¬ Tendsto (fun j => f (a j + (i j : ℕ))) (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) := by
  let g j (n : Fin (b j + 1)) := f (a j + (n : ℕ))
  have mg j : Measurable (g j) := measurable_of_finite _
  have : IsProbabilityMeasure (draws b) := by unfold draws; infer_instance
  refine persists (μ := draws b) (X := fun j i => g j (i j)) (fun _ _ => bd _)
    (fun j => (mg j).comp (measurable_pi_apply _)) ?_ pos ?_
  · unfold draws; exact iIndepFun_infinitePi mg
  exact mean.congr fun j => (draw_avg a b f j).symm

private def kernel (z : ℂ) (j : ℕ) : ℂ :=
  ((b j + 1 : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (b j + 1), z ^ (a j + n)

private theorem kernel_one (j : ℕ) : kernel a b 1 j = 1 := by
  have ne : ((b j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b j)
  simp only [kernel, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ ne

private theorem kernel_ne (hb : Tendsto b atTop atTop) (z : ℂ) (hz : ‖z‖ = 1) (ne : z ≠ 1) :
    Tendsto (kernel a b z) atTop (𝓝 0) := by
  have t : Tendsto (fun j => (((b j + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hb))
  have up := t.mul_const (2 / ‖z-1‖)
  rw [zero_mul] at up
  refine squeeze_zero_norm (fun j => ?_) up
  simp only [kernel, pow_add, ← Finset.mul_sum, geom_sum_eq ne, norm_mul, norm_inv,
    Complex.norm_natCast, norm_pow, hz, one_pow, norm_div, one_mul]
  gcongr
  exact (norm_sub_le ..).trans (by rw [← pow_add, norm_pow, hz, one_pow, norm_one]; norm_num)

section

open scoped ComplexConjugate

variable (s : Finset ℂ) (d : ℂ → ℝ) (z : ℂ → ℂ)

private def energy (n : ℕ) : ℝ := ‖∑ x ∈ s, (d x : ℂ) * z x ^ n‖^2

private theorem expansion_sq (j : ℕ) :
    (avg (fun n => energy s d z (a j + n)) (b j + 1) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ((d x : ℂ) * d y) * kernel a b (z x * conj (z y)) j := by
  simp only [avg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp only [energy, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
    map_pow, Complex.conj_ofReal]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => arg 2; simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [kernel, Finset.mul_sum, mul_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mass (hb : Tendsto b atTop atTop) (unit : ∀ x ∈ s, ‖z x‖ = 1)
    (inj : Set.InjOn z s) :
    Tendsto (fun j => avg (fun n => energy s d z (a j + n)) (b j + 1))
      atTop (𝓝 (∑ x ∈ s, (d x)^2)) := by
  suffices t : Tendsto (fun j => (avg (fun n => energy s d z (a j + n)) (b j + 1) : ℂ))
      atTop (𝓝 ((∑ x ∈ s, (d x)^2 : ℝ) : ℂ)) by
    have := (Complex.continuous_re.tendsto _).comp t
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  simp only [expansion_sq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine tendsto_finsetSum _ (fun x hx => ?_)
  rw [show (d x : ℂ)^2 = ∑ y ∈ s, if x = y then (d x : ℂ)^2 else 0 by simp [hx]]
  refine tendsto_finsetSum _ (fun y hy => ?_)
  have self : z y * conj (z y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit y hy]; norm_num
  split
  · subst y
    simp only [self, kernel_one, mul_one, sq]
    exact tendsto_const_nhds
  · next ne =>
      have norm : ‖z x * conj (z y)‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, unit x hx, unit y hy, one_mul]
      have cn : conj (z y) ≠ 0 := right_ne_zero_of_mul (self.symm ▸ one_ne_zero)
      have off : z x * conj (z y) ≠ 1 :=
        fun e => ne (inj hx hy (mul_right_cancel₀ cn (e.trans self.symm)))
      simpa only [mul_zero] using (kernel_ne a b hb _ norm off).const_mul ((d x : ℂ) * d y)

private theorem not_fade (hb : Tendsto b atTop atTop) (unit : ∀ x ∈ s, ‖z x‖ = 1)
    (inj : Set.InjOn z s) (nz : ∀ x ∈ s, d x ≠ 0) (ne : s.Nonempty) :
    ∀ᵐ i ∂draws b, ∀ S : Set ℕ, Sparse S →
      ¬ Tendsto (fun j => energy s d z (a j + (i j : ℕ))) (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) := by
  have pos := Finset.sum_pos (fun x hx => sq_pos_of_ne_zero (nz x hx)) ne
  refine persists_draw a b (C := (∑ x ∈ s, ‖(d x : ℂ)‖)^2) _ ?_ pos
    (mass a b s d z hb unit inj)
  intro n
  refine ⟨sq_nonneg _, ?_⟩
  unfold energy
  gcongr
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun x hx => by
    rw [norm_mul, norm_pow, unit x hx, one_pow, mul_one]

end

theorem random_pair (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (T U : Target) :
    ∀ᵐ i ∂draws b, ∀ S : Set ℕ, Sparse S →
      rate T U (fun j => a j + (i j : ℕ)) Sᶜ = (radius T U)⁻¹ := by
  have sample (i : (j : ℕ) → Fin (b j + 1)) :
      Tendsto (fun j => a j + (i j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right ..) ha
  by_cases h : radius T U = ⊤
  · exact .of_forall fun i S _ =>
      (rate_le T U (sample i) Sᶜ).antisymm (by simp [h])
  obtain ⟨d, pos, e, ne, norm⟩ := nearest h
  let z := fun x : ℂ => (d : ℂ) / x
  have inj : Function.Injective z := by
    intro x y eq
    have dn : (d : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    dsimp [z] at eq
    rw [div_eq_mul_inv, div_eq_mul_inv] at eq
    exact inv_injective (mul_left_cancel₀ dn eq)
  have unit x (hx : x ∈ sites T U d) : ‖z x‖ = 1 := by
    dsimp [z]
    rw [norm_div, norm x hx, Complex.norm_real,
      Real.norm_of_nonneg pos.le, div_self pos.ne']
  filter_upwards [not_fade a b _ (gap T U) z hb unit inj.injOn
    (fun _ hx => (mem_sites.mp hx).2.1) ne] with i hi S hs
  apply (rate_le T U (sample i) Sᶜ).antisymm
  by_contra! lt
  rw [← e] at lt
  apply hi S hs
  have t := (wave_tendsto pos (sample i) lt).norm.pow 2
  rw [norm_zero, zero_pow (by decide)] at t
  exact t

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
