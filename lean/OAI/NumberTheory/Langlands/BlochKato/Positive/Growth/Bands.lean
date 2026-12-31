module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Primitives
public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Test

/-!
# Taking samples in small bands

Consequences of approximation estimates on a window of intermediate size.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter Topology Real
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {S : Finset (FinPlace ℚ)} {δ γ ρ : ℝ}
  {g : FinPlace ℚ → QpBar p} (W : Windows) (A : Approximation S δ γ ρ g)

def Approximation.big : Scale :=
  ⟨_, A.large.mono_left Nat.hyperfilter_le_atTop⟩

def Approximation.cost (j : ℕ) := max 1 (max (A.lo j) (A.H j))

theorem Approximation.low_cost : A.big.Low A.cost :=
  fun ε he => (A.small ε he).filter_mono Nat.hyperfilter_le_atTop

theorem Approximation.H_le (j : ℕ) : A.H j ≤ A.cost j :=
  (le_max_right ..).trans (le_max_right ..)

structure Bands (W : Windows) where
  D : Scale
  far : A.big.Low D
  cheap : D.Low A.cost

namespace Bands

variable {W A} (R : Bands A W)

def s (j : ℕ) := ⌈R.D j⌉₊

theorem low_s : A.big.Low (fun j => (R.s j : ℝ)) := by
  apply (R.far.add (A.big.low_const 1)).mono
  filter_upwards [R.D.top.eventually (eventually_ge_atTop 0)] with j hj
  exact (Nat.ceil_lt_add_one hj).le

theorem top_s : Tendsto (fun j => (R.s j : ℝ)) U atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) R.D.top

theorem top_s_nat : Tendsto R.s U atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [R.top_s.eventually (eventually_ge_atTop (n : ℝ))] with j hj
  exact Nat.cast_le.mp hj

def retained (j : ℕ) := W.win (R.s j) \ A.exclude j (R.s j)

theorem ge {j} {v} (hv : v ∈ W.win (R.s j)) : R.D j ≤ ell v :=
  (Nat.le_ceil _).trans (W.mem _ _ hv).1

theorem good {P : FinPlace ℚ → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ j in U, ∀ v ∈ W.win (R.s j), P v := by
  obtain ⟨c, hc⟩ := exists_ell_threshold h
  filter_upwards [R.D.top.eventually (eventually_ge_atTop c)] with j hj
  exact fun v hv => hc v (hj.trans (R.ge hv))

theorem mass_bound : ∀ᶠ j in U, ∑ v ∈ R.retained j, mass v ≤ 2 := by
  filter_upwards [(W.mass_limit.comp R.top_s_nat).eventually
    (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with j hj
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun _ _ _ => mass_nn _)) hj

theorem moment (hγ : 0 < γ) {f : FinPlace ℚ → ℂ} {z}
    (b : Bound f 0) (h : W.Mean f z) :
    Tendsto (fun j => ∑ v ∈ R.retained j, (mass v : ℂ) * f v) U (𝓝 z) := by
  obtain ⟨c, hc⟩ := b
  let s' (j) := W.win (R.s j) ∩ A.exclude j (R.s j)
  have zero : Tendsto (fun j => ∑ v ∈ s' j, (mass v : ℂ) * f v) U (𝓝 0) := by
    have hz : Tendsto (fun j => A.M * exp (-(γ * R.s j)) * exp c) U (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (R.top_s.const_mul_atTop hγ)).const_mul A.M).mul_const (exp c)
    refine squeeze_zero_norm' ?_ hz
    simp only [zero_mul, add_zero] at hc
    filter_upwards [R.good hc] with j hj
    apply (norm_weighted_sum _ mass_nn _
      (fun v hv => hj v (Finset.mem_inter.mp hv).1)).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine le_trans ?_ (A.negligible j _)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => mass_nn _)
  unfold Windows.Mean at h
  have t := (h.comp R.top_s_nat).sub zero
  rw [sub_zero] at t
  refine t.congr fun j => ?_
  symm
  rw [eq_sub_iff_add_eq, add_comm]
  exact Finset.sum_inter_add_sum_sdiff ..

/-! ### Sample sequences -/

def coeff (i : A.P) (j : ℕ) (v : FinPlace ℚ) : QpBar p :=
  (A.num j (R.s j) v i : QpBar p) / A.den j (R.s j)

def Sample (x : ℕ → FinPlace ℚ) : Prop :=
  ∀ᶠ j in U, x j ∈ R.retained j

namespace Sample

variable {R} {x : ℕ → FinPlace ℚ} (h : R.Sample x)

include h

theorem ge : ∀ᶠ j in U, R.D j ≤ ell (x j) :=
  h.mono fun _ hj => R.ge (Finset.mem_sdiff.mp hj).1

theorem pull {P : FinPlace ℚ → Prop} (hp : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ j in U, P (x j) := by
  filter_upwards [h, R.good hp] with j hj gj
  exact gj _ (Finset.mem_sdiff.mp hj).1

theorem low : A.big.Low (fun j => ell (x j)) := by
  apply (R.low_s.add (A.big.low_const 1)).mono
  exact h.mono fun _ hj => (W.mem _ _ (Finset.mem_sdiff.mp hj).1).2.le

theorem estimates : ∀ᶠ j in U,
    ‖algebraMap (QpBar p) (Cp p) (g (x j)) -
      ∑ i, algebraMap _ _ (R.coeff i j (x j)) * A.θ j i‖ ≤ exp (-(δ * A.precision j)) ∧
    ∀ i, |(A.num j (R.s j) (x j) i : ℝ) / A.den j (R.s j)| ≤
      exp (A.H j + (ρ + A.eta j) * ell (x j)) := by
  have outside : ∀ᶠ v in cofinite, v ∉ S := by
    rw [Filter.eventually_cofinite]
    simp
  filter_upwards [h, h.pull outside, h.ge, R.cheap 1 one_pos, h.low 1 one_pos] with j hj no gj lo hi
  rw [one_mul] at lo hi
  obtain ⟨win, not⟩ := Finset.mem_sdiff.mp hj
  have low : A.lo j ≤ A.cost j := (le_max_left ..).trans (le_max_right ..)
  simp only [coeff, map_div₀, map_intCast, map_natCast]
  exact A.estimates j _ _ no (W.mem _ _ win)
    ⟨low.trans (lo.trans gj), hi.trans (min_le_left ..)⟩ not

theorem error (hδ : 0 < δ) :
    A.big.Tiny (fun j => algebraMap (QpBar p) (Cp p) (g (x j)) -
      ∑ i, algebraMap _ _ (R.coeff i j (x j)) * A.θ j i) :=
  ⟨δ, hδ, h.estimates.mono fun _ hj => hj.1.trans (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right ..) hδ.le)))⟩

/-! ### Lightness -/

theorem poly_exp (a : ℝ) :
    A.big.Low (fun j => a * ell (x j)) :=
  (h.low.mul (abs_nonneg a)).mono (Eventually.of_forall fun _ =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (ell_pos _).le)

theorem q_light : A.big.Light (fun j => ((x j).q : QpBar p)) := by
  have sq : A.big.Slow (fun j => ((x j).q : ℤ)) := by
    apply h.low.slow.mono
    apply Eventually.of_forall
    intro j
    simp [exp_ell]
  simpa only [Int.cast_natCast] using Scale.Light.intCast (p := p) sq

theorem twist_light {f : FinPlace ℚ → QpBar p} {a : ℝ} (hf : Arithmetic f a)
    (w : ℤ) :
    A.big.Light (fun j => twist w f (x j)) := by
  obtain ⟨n, ⟨T⟩⟩ := hf.exists
  have lt : A.big.Light (fun j => twist n f (x j)) := by
    have he := h.pull T.estimates
    have m (i) : A.big.Slow (fun j => T.m (x j) i) := by
      apply ((A.big.low_const T.c).add (h.poly_exp (n + a))).slow.mono
      filter_upwards [he] with j hj
      exact (hj.2 i).trans (le_abs_self _)
    refine (Scale.light_sum Finset.univ _ (fun i =>
      (Scale.Light.intCast (m i)).mul (.integral _ (T.integral i)))).congr ?_
    exact he.mono fun _ hj => hj.1.symm
  refine ((h.q_light.zpow (w - n)).mul lt).congr (Eventually.of_forall fun j => ?_)
  have ne := Nat.cast_ne_zero (R := QpBar p) |>.mpr (x j).q_pos.ne'
  dsimp only [twist]
  rw [← mul_assoc, ← zpow_add₀ ne, sub_add_cancel]

theorem size_coeff (i : A.P) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in U,
      |(A.num j (R.s j) (x j) i : ℝ) / A.den j (R.s j)| ≤ exp ((ρ + ε) * ell (x j)) := by
  have et := A.eta_lim.mono_left Nat.hyperfilter_le_atTop
  filter_upwards [h.estimates, et.eventually (ge_mem_nhds (half_pos he)),
    R.cheap _ (half_pos he), h.ge] with j ej eta cj gj
  have hh := (A.H_le j).trans (cj.trans (mul_le_mul_of_nonneg_left gj (half_pos he).le))
  have se : A.eta j * ell (x j) ≤ ε / 2 * ell (x j) :=
    mul_le_mul_of_nonneg_right eta (ell_pos _).le
  refine (ej.2 i).trans (exp_le_exp.mpr ?_)
  linarith

theorem coeff_light (i : A.P) :
    A.big.Light (fun j => R.coeff i j (x j)) := by
  have sd : A.big.Slow (fun j => (A.den j (R.s j) : ℝ)) := by
    apply (A.low_cost.add ((R.low_s.add (A.big.low_const 1)).mul A.C_nn)).slow.mono
    apply Eventually.of_forall
    intro j
    have d : 0 < (A.den j (R.s j) : ℝ) := Nat.cast_pos.mpr (A.den_pos ..)
    rw [norm_of_nonneg d.le, norm_of_nonneg (exp_pos _).le, ← log_le_iff_le_exp d]
    exact (A.den_bound ..).trans (add_le_add_left (A.H_le j) _)
  have sd' : A.big.Slow (fun j => (A.den j (R.s j) : ℤ)) :=
    sd.mono (Eventually.of_forall fun _ => by simp)
  have sm : A.big.Slow (fun j => A.num j (R.s j) (x j) i) := by
    apply ((h.poly_exp (ρ + 1)).slow.mul sd).mono
    filter_upwards [h.size_coeff i 1 one_pos] with j hj
    have d : 0 < (A.den j (R.s j) : ℝ) := Nat.cast_pos.mpr (A.den_pos ..)
    rw [abs_div, abs_of_pos d, div_le_iff₀ d] at hj
    rw [Int.norm_eq_abs]
    exact hj.trans (le_abs_self _)
  simpa only [Int.cast_natCast, coeff] using
    (Scale.Light.intCast (p := p) sm).div (Scale.Light.intCast sd')

/-! ### Tiny lower terms -/

theorem tiny {y : ℕ → ℂ} {a c : ℝ} (ha : a < 0)
    (hy : ∀ᶠ j in U, ‖y j‖ ≤ exp (c + a * ell (x j))) :
    R.D.Tiny y := by
  have he := half_pos (neg_pos.mpr ha)
  refine ⟨_, he, ?_⟩
  filter_upwards [hy, R.D.low_const c _ he, h.ge] with j hj cj gj
  have := mul_le_mul_of_nonpos_left gj ha.le
  exact hj.trans (exp_le_exp.mpr (by linarith))

theorem tiny_bound {f : FinPlace ℚ → ℂ} {a : ℝ} (hf : Bound f a) (ha : a < 0) :
    R.D.Tiny (fun j => f (x j)) := by
  obtain ⟨c, hc⟩ := hf
  exact h.tiny ha (h.pull hc)

theorem tiny_coeff (ι : QpBar p ≃+* ℂ) (i : A.P) {f : FinPlace ℚ → ℂ} {a : ℝ}
    (hf : Bound f a) (ha : ρ + a < 0) :
    R.D.Tiny (fun j => ι (R.coeff i j (x j)) * f (x j)) := by
  obtain ⟨c, hc⟩ := hf
  let ε := -(ρ + a) / 2
  apply h.tiny (a := ρ + ε + a) (c := c) (by dsimp [ε]; linarith)
  filter_upwards [h.size_coeff i ε (half_pos (neg_pos.mpr ha)), h.pull hc] with j hj fj
  have hq : ‖ι (R.coeff i j (x j))‖ ≤ exp ((ρ + ε) * ell (x j)) := by
    simpa [coeff, norm_div, abs_div] using hj
  rw [norm_mul]
  refine (mul_le_mul hq fj (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

end Sample
end Bands
end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
