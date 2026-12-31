module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Knobs
import OAI.NumberTheory.Langlands.BlochKato.SW.Wheel
import OAI.NumberTheory.Langlands.BlochKato.SW.Life

/-!
# Theater supplies numerical input

The zero-weight inputs use weighted primes because no effective
uniformity is needed: we can choose the test and take the asymptotic
regime in prime length afterwards.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

namespace Knobs

open MeasureTheory.Langlands

variable (d : Knobs B)

lemma J : 0 < d.input.J := show 0 < (B.C.mask.d:ℝ) by exact_mod_cast B.C.mask.d_pos

lemma finite : d.input.LocallyFinite :=
  fun u => B.C.primes.finite_window (s:=Set.Iic u) bddAbove_Iic

variable (a : B.SW)
include a

private lemma mean (f : Cub n → ℝ) (cf : Continuous f) {m}
    (mm : (∫ x, testFn B f x ∂haarProb B.C.base.G) = m / d.input.J)
    {r : B.C.split → ℝ}
    (e : ∀ p, (∫ x, f (wheel B p x) ∂haarProb B.C.base.G) = r p) :
    d.input.Mean d.finite r m := by
  unfold Input.Mean
  rw [← mm]
  refine (a.quality.mean _ (continuous_test a cf) (fun _ hx => test_zero hx f)).congr'
    (Eventually.of_forall fun u => ?_)
  have fin : B.C.primes.through (Real.exp u) = (d.finite u).toFinset := by
    ext
    rw [B.C.primes.mem_through, ← B.C.primes.exp_L, Real.exp_le_exp,
      Set.Finite.mem_toFinset]
    rfl
  simp only [PNT.Size.theta,fin,test_mean,e]
  rfl

lemma mean_one : d.input.Mean d.finite (fun _ => 1) 1 :=
  mean d a (fun _ => 1) continuous_const (by
    unfold testFn
    rw [integral_indicator (clopen_paint _ _).isClosed.measurableSet,
      setIntegral_const,prob_paint,smul_eq_mul,mul_one]
    rfl) (by simp)

private lemma large (u : ℝ) : ∃ p, u ≤ d.input.len p := by
  by_contra! hu
  let c := ∑ p ∈ (d.finite u).toFinset, d.input.len p
  have t : Tendsto (fun v => Real.exp (-v) * c) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const c
  have pos := one_div_pos.mpr d.J
  refine pos.ne' (tendsto_nhds_unique (mean_one d a) (t.congr' ?_))
  filter_upwards [eventually_ge_atTop u] with v hv
  have : (d.finite v).toFinset = (d.finite u).toFinset := by
    ext p
    simp [(hu p).le,(hu p).le.trans hv]
  simp [this,c]

variable [NeZero n]

lemma zero (hz : d.input.w = 0) : d.input.ZeroWeight d.finite where
  d_range p := Tinting.demand_range a.tint.toArch p
  all_mean := mean_one d a
  d_mean := mean d a _ (show Continuous (fun F : Cub n => tr (crowd F) / n) by
    unfold crowd; fun_prop) (demand_mass a (d.weight_eq.mp hz)) (fun _ => rfl)
  near := by
    have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    refine ⟨_,one_div_pos.mpr (mul_pos d.J np),?_⟩
    intro η hp
    let f (F : Cub n) := max 0 (min 1 (wobble F - (4 - η^2)))
    have cf := show Continuous f by unfold f; fun_prop
    let m := ∫ x, testFn B f x ∂haarProb B.C.base.G
    have mp : 0 < m := by
      obtain ⟨x,hx,w⟩ := wobbly a (d.weight_eq.mp hz)
      have c := continuous_test a cf
      refine integral_pos_of_integrable_nonneg_nonzero (x:=x⁻¹) c (integrable_compact c)
        (Set.indicator_nonneg (fun _ _ => le_max_left ..)) ?_
      have : 0 < f (B.τ.T x) := lt_max_of_lt_right (lt_min zero_lt_one (by nlinarith))
      have xmem : x⁻¹ ∈ {z | B.C.paint z = 1} := by simp [hx]
      unfold testFn
      rw [Set.indicator_of_mem xmem, inv_inv]
      exact this.ne'
    let C := (1 / d.input.J) / m
    have cp := show 0 < C from div_pos (one_div_pos.mpr d.J) mp
    let g := fun F => C * f F
    have cg : Continuous g := continuous_const.mul cf
    let r (p : B.C.split) := ∫ x, g (wheel B p x) ∂haarProb B.C.base.G
    refine ⟨r,C,?_,mean d a g cg ?_ (fun _ => rfl),?_⟩
    · intro p
      refine ⟨integral_nonneg fun _ => mul_nonneg cp.le (le_max_left ..),?_⟩
      rw [← show (∫ _x, C ∂haarProb B.C.base.G) = C by simp]
      exact integral_mono
        (integrable_compact (cg.comp (Tinting.continuous_wheel a.tint.toArch p)))
        (integrable_const _)
        (fun _ => mul_le_of_le_one_right cp.le (max_le zero_le_one (min_le_left ..)))
    · have : testFn B g = fun x => C * testFn B f x := by
        ext x
        by_cases hx : B.C.paint x = 1 <;> simp [testFn,hx,g]
      rw [this, integral_const_mul]
      exact div_mul_cancel₀ _ mp.ne'
    · intro p hr
      have : ∃ x, 4 - η^2 ≤ wobble (wheel B p x) := by
        by_contra! hx
        apply hr.not_ge
        exact integral_nonpos fun x => mul_nonpos_of_nonneg_of_nonpos cp.le
          (max_le le_rfl (min_le_of_right_le (sub_nonpos.mpr (hx x).le)))
      obtain ⟨x,hx⟩ := this
      exact Tinting.angles a.tint.toArch p hx

lemma good (c : 1 ≤ d.C) (k : ∀ x y, 1 ≤ d.kernel x y) : d.input.Good where
  w_nneg := neg_nonneg.mpr (by exact_mod_cast a.weight)
  two_lt := (lt_div_iff₀ (block_pos n)).mpr (by
    have : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    unfold block bulk; linarith)
  J_pos := d.J
  len_bound p := length_lb p
  locallyFinite := d.finite
  unbounded := large d a
  zeroWeight := zero d a
  c_ge := c
  stretch_ge x := Real.one_le_exp (by positivity)
  stretch_lim := by
    rw [← show stretch B 0 = 1 by simp [stretch]]
    exact ((show Continuous (stretch B) from by unfold stretch; fun_prop).tendsto 0).mono_left
      nhdsWithin_le_nhds
  kernel_ge := k

end Knobs

end OAI.NumberTheory.Langlands.BlochKato.SW
