module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Board
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-!
# Discrete and continuous Fourier setup

Polynomial evaluation on unit torus, circle mean, orthogonality on translated grids.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

namespace Arch

open UnitAddTorus MeasureTheory

abbrev T (d : ℕ) := UnitAddTorus (Fin d)

variable {d n : ℕ}

def μ : Measure (T d) := Measure.pi (fun _ => AddCircle.haarAddCircle)

instance : IsProbabilityMeasure (μ (d := d)) := by unfold μ; infer_instance
instance : Measure.IsAddHaarMeasure (μ (d := d)) := by unfold μ; infer_instance

section
open AddMonoidAlgebra

def freq (x : T d) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun m := mFourier m.toAdd x
  map_one' := by simp [mFourier_zero]
  map_mul' _ _ := mFourier_add

def play (x : T d) : LP d →+* ℂ :=
  liftNCRingHom (Int.castRingHom ℂ) (freq x) (fun _ _ => Commute.all _ _)

theorem play_eq (x : T d) (p : LP d) :
    play x p = ∑ m ∈ p.coeff.support, (p.coeff m : ℂ) * mFourier m x := rfl

theorem play_X (x : T d) (i : Fin d) : play x (LP.X i) = fourier 1 (x i) := by
  rw [LP.val_X, play, liftNCRingHom_single, map_one, one_mul]
  exact mFourier_single x i

theorem continuous_play (p : LP d) : Continuous (fun x => play x p) := by
  simp_rw [play_eq]
  fun_prop

def logVol (p : LP d) (x : T d) : ℝ := Real.log ‖play x p‖

def rv (p : LP d) : ℝ := ∫ x, logVol p x ∂μ

theorem rv_nat (a : ℕ) : rv (a : LP d) = Real.log a := by
  simp [rv, logVol]

end

private theorem integral_coord {g : ℂ → ℝ} (hg : Measurable g) (i : Fin d) :
    (∫ x : T d, g (fourier 1 (x i)) ∂μ) = Real.circleAverage g 0 1 := by
  let f (y : UnitAddCircle) := g (fourier 1 y)
  have hf : Measurable f := hg.comp (fourier 1).continuous.measurable
  have hm : MeasurePreserving (fun x : T d => x i) μ AddCircle.haarAddCircle :=
    measurePreserving_eval _ _
  change (∫ x : T d, f (x i) ∂μ) = _
  rw [← integral_map_of_stronglyMeasurable hm.measurable hf.stronglyMeasurable,
    hm.map_eq, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  have eq (t : ℝ) : f t = g (circleMap 0 1 (2 * Real.pi * t)) := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul]
    dsimp only [f]
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  simp_rw [eq]
  have nz : 2 * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => g (circleMap 0 1 t)) nz,
    mul_zero, mul_one, Real.circleAverage]

theorem rv_near (a : ℕ) (ha : 2 ≤ a) (i : Fin d) :
    rv ((a : LP d) - (LP.X i : LP d)) = Real.log a := by
  unfold rv logVol
  simp_rw [map_sub, map_natCast, play_X, norm_sub_rev (a : ℂ)]
  rw [integral_coord (g := fun z => Real.log ‖z - a‖) (by fun_prop),
    circleAverage_log_norm_sub_const₂, Complex.norm_natCast]
  rw [Complex.norm_natCast]
  exact_mod_cast (by omega : 1 < a)

theorem tone_norm (m : ℤ) (x : UnitAddCircle) : ‖fourier m x‖ = 1 := by
  simp [fourier_apply]

theorem chord_norm (m : Fin d → ℤ) (x : T d) : ‖mFourier m x‖ = 1 := by
  simp [mFourier, norm_prod]

theorem tone_add (m : ℤ) (x y : UnitAddCircle) :
    fourier m (x + y) = fourier m x * fourier m y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem tone_nsmul (m : ℤ) (x : UnitAddCircle) (k : ℕ) :
    fourier m (k • x) = fourier m x ^ k := by
  induction k with
  | zero => rw [zero_smul, fourier_eval_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, tone_add, ih, pow_succ]

theorem chord_add (m : Fin d → ℤ) (x y : T d) :
    mFourier m (x + y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, tone_add, Finset.prod_mul_distrib]

def pitch (n : ℕ) : UnitAddCircle := ((1 / n : ℝ) : UnitAddCircle)

def tick (k : Fin n) := k.val • pitch n

def grid (k : GridBox d n) : T d := fun i => tick (k i)

theorem tick_ortho {m : ℤ} (hm : m ≠ 0) (hm' : m.natAbs < n) :
    ∑ k : Fin n, fourier m (tick k) = 0 := by
  have ord : addOrderOf (pitch n) = n :=
    AddCircle.addOrderOf_period_div (by omega)
  have nz : fourier m (pitch n) ≠ 1 := by
    intro h
    have eq : m • pitch n = 0 := by
      apply AddCircle.injective_toCircle one_ne_zero
      rw [AddCircle.toCircle_zero]
      exact Subtype.ext h
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ord] at eq
    rw [← Int.dvd_natAbs] at eq
    have := Int.le_of_dvd (by omega) eq
    omega
  have kill : n • pitch n = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ord]
  simp_rw [tick, tone_nsmul]
  rw [Fin.sum_univ_eq_sum_range (fun i => fourier m (pitch n) ^ i),
    geom_sum_eq nz, ← tone_nsmul, kill, fourier_eval_zero, sub_self, zero_div]

theorem grid_ortho {m : Fin d → ℤ} {i : Fin d}
    (hm : m i ≠ 0) (hm' : (m i).natAbs < n) (x : T d) :
    ∑ k : GridBox d n, mFourier m (x + grid k) = 0 := by
  simp_rw [chord_add, ← Finset.mul_sum]
  have e := Fintype.prod_sum (fun j (k : Fin n) => fourier (m j) (tick k))
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (tick_ortho hm hm')] at e
  exact mul_eq_zero_of_right _ e.symm

theorem pitch_gap {m : ℤ} (hm : m ≠ 0) (hm' : m.natAbs < n) :
    1 / n ≤ ‖1 - fourier m (pitch n)‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let w := fourier m (pitch n)
  have h (k : ℕ) : ‖1 - w ^ k‖ ≤ (k : ℝ) * ‖1 - w‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul,
        show 1 - w ^ k * w = (1 - w ^ k) * w + (1 - w) by ring]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul, show ‖w‖ = 1 from tone_norm .., mul_one]
      exact ih
  rw [div_le_iff₀' hn]
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ‖∑ k : Fin n, (1 - fourier m (tick k))‖ := by
      rw [Finset.sum_sub_distrib, tick_ortho hm hm']
      simp
    _ ≤ ∑ _k : Fin n, ((n : ℝ) * ‖1 - w‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [tick, tone_nsmul]
      refine (h k.val).trans ?_
      gcongr
      exact k.isLt.le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem tick_gap {k l : Fin n} (hne : k ≠ l) :
    1 / n ≤ dist (fourier 1 (tick k)) (fourier 1 (tick l)) := by
  let m : ℤ := (l.val : ℤ) - k.val
  have hm : m ≠ 0 := by unfold m; omega
  have hm' : m.natAbs < n := by unfold m; omega
  have e : tick k + m • pitch n = tick l := by
    unfold m tick
    rw [sub_smul, natCast_zsmul, natCast_zsmul]
    abel
  rw [dist_eq_norm, ← e, tone_add, fourier_one (x := m • pitch n),
    ← fourier_apply, ← mul_one_sub, norm_mul, tone_norm, one_mul]
  exact pitch_gap hm hm'

open Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (n : ℕ) (f : T d → E) (x : T d) :=
  ((n : ℝ) ^ d)⁻¹ • ∑ k : GridBox d n, f (x + grid k)

theorem integrable_avg {f : T d → E} (hf : Integrable f μ) :
    Integrable (avg n f) μ :=
  (integrable_finsetSum _ (fun k _ => hf.comp_add_right (grid k))).smul ((n : ℝ) ^ d)⁻¹

theorem integral_avg {f : T d → E} (hf : Integrable f μ) (hn : 0 < n) :
    (∫ x, avg n f x ∂μ) = ∫ x, f x ∂μ := by
  unfold avg
  rw [integral_smul, integral_finsetSum _ (fun k _ => hf.comp_add_right (grid k))]
  simp_rw [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ, card_box]
  rw [← Nat.cast_pow, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

theorem avg_distance {f g : T d → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hn : 0 < n) :
    (∫ x, ‖avg n f x - avg n g x‖ ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [← integral_avg (hf.sub' hg).norm hn]
  refine integral_mono ((integrable_avg hf).sub' (integrable_avg hg)).norm
    (integrable_avg (hf.sub' hg).norm) fun x => ?_
  simp only [avg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ d)⁻¹), smul_eq_mul]
  gcongr
  exact norm_sum_le _ _

end

private theorem trig_exact {g : C(T d, ℂ)} (hg : g ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : T d,
      (∑ k : GridBox d n, g (x + grid k)) = ∑ k : GridBox d n, g (y + grid k) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    obtain rfl | hm := eq_or_ne m 0
    · filter_upwards with n x y
      simp [mFourier_zero]
    obtain ⟨i, hi : m _ ≠ 0⟩ := Function.ne_iff.mp hm
    filter_upwards [eventually_gt_atTop (m i).natAbs] with n hn x y
    rw [grid_ortho hi hn, grid_ortho hi hn]
  | zero =>
    filter_upwards with n x y
    simp
  | add g h _ _ hg hh =>
    filter_upwards [hg, hh] with n hn hk x y
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib]
    rw [hn x y, hk x y]
  | smul a g _ hg =>
    filter_upwards [hg] with n hn x y
    simp only [ContinuousMap.smul_apply, ← Finset.smul_sum]
    rw [hn x y]

private theorem via {f g h : T d → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) {c : ℝ}
    (hc : ∀ x, ‖g x - h x‖ ≤ c) :
    (∫ x, ‖f x - h x‖ ∂μ) ≤ (∫ x, ‖f x - g x‖ ∂μ) + c := by
  have e : (∫ _x : T d, c ∂μ) = c := by simp
  rw [← e, ← integral_add (hf.sub' hg).norm (integrable_const _)]
  refine integral_mono (hf.sub' hh).norm ((hf.sub' hg).norm.add (integrable_const _))
    fun x => ?_
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add_right (hc x) _)

theorem tends_complex {f : T d → ℂ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, ‖avg n f x - ∫ y, f y ∂μ‖ ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 5 := by positivity
  obtain ⟨h, hfh, ih⟩ := hf.exists_boundedContinuous_integral_sub_le hp
  have mem : h.toContinuousMap ∈ closure
      (Submodule.span ℂ (Set.range (mFourier (d := Fin d))) : Set C(T d, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hhg⟩ := Metric.mem_closure_iff.mp mem _ hp
  have ig : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have fg : (∫ x, ‖f x - g x‖ ∂μ) ≤ 2 * (ε / 5) := by
    rw [two_mul]
    refine (via hf ih ig ?_).trans (add_le_add_left hfh _)
    intro x
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans hhg.le
  filter_upwards [trig_exact hg, eventually_gt_atTop 0] with n hconst hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
  have close (x : T d) : ‖avg n g x - ∫ y, f y ∂μ‖ ≤ 2 * (ε / 5) := by
    have eq (y : T d) : avg n g y = avg n g x := by rw [avg, avg, hconst y x]
    have val : avg n g x = ∫ y, g y ∂μ := by
      rw [← integral_avg ig hn, integral_congr_ae (Filter.Eventually.of_forall eq)]
      simp
    rw [val, norm_sub_rev, ← integral_sub hf ig]
    exact (norm_integral_le_integral_norm _).trans fg
  refine (via (integrable_avg hf) (integrable_avg ig) (integrable_const _) close).trans_lt ?_
  refine (add_le_add_left ((avg_distance hf ig hn).trans fg) _).trans_lt ?_
  linarith only [hε]

theorem tends_avg {f : T d → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, |avg n f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  have he (n : ℕ) (x : T d) : avg n (fun y => (f y : ℂ)) x = ((avg n f x : ℝ) : ℂ) := by
    simp [avg, Complex.real_smul]
  have h := tends_complex (f := fun y => (f y : ℂ)) hf.ofReal
  simp_rw [integral_complex_ofReal, he, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
