module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.PlanarKernelsInAnisotropicFrame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.TuningDepth
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quads.Sparse
import OAI.Analysis.AsymptoticField.Symbol.Basic
import OAI.Analysis.VectorCalculus.PlanarTurns

/-! # Quadrature for the quadratic sweep

## Rotation average of the planar kernel

Rotate the two measuring axes together, i.e., rotate the row
pair of the frame. At a fixed separation, the kernel averages
to the round kernel. This follows from log differentiation of
the quadratic form in the denominator.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.Quadrature OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped ContDiff

namespace VorticityPreparation.Quadratic
open Real
open scoped FastVector

/-! ### Rows rotated counterclockwise -/

abbrev tau := 2 * π
def cs (t : ℝ) := cos (tau * t)
def sn (t : ℝ) := sin (tau * t)

lemma sn_cs (t) : sn t ^ 2 + cs t ^ 2 = 1 := sin_sq_add_cos_sq _

namespace Pair

variable (p : Pair)

def turn (t : ℝ) : Pair :=
  (cs t • p.1 - sn t • p.2, sn t • p.1 + cs t • p.2)

lemma turn_per : Function.Periodic p.turn 1 :=
  fun t => by simp [turn, cs, sn, tau, mul_add]

lemma D_turn (t) : (p.turn t).D = p.D := by
  rw [D_eq, D_eq]
  simp [turn, cross_sub_left, cross_add_right, cross_smul_left, cross_smul_right,
    cross_skew p.2 p.1, smul_smul, ← add_smul, ← pow_two, sn_cs]

lemma strength_turn (t) : (p.turn t).strength = p.strength := by simp [strength, D_turn]

lemma smooth_turn : ContDiff ℝ ∞ p.turn := by
  unfold turn cs sn
  fun_prop

private def scan (w : R2) := w 0 • p.2 - w 1 • p.1

private lemma dot_scan (w v) : dot (p.scan w) (p.scan v) = dot w (p.C v) := by
  simp only [scan, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
    dot_comm p.2 p.1]
  change _ = ∑ i, w i * p.C v i
  simp [C, Fin.sum_univ_two, a, b, c]
  ring

private lemma scan_deriv (w t) :
    HasDerivAt (fun r => (p.turn r).scan w) (-tau • (p.turn t).scan (perp w)) t := by
  have dc : HasDerivAt cs (-(sn t) * tau) t :=
    (hasDerivAt_cos _).comp t (hasDerivAt_const_mul _)
  have ds : HasDerivAt sn (cs t * tau) t :=
    (hasDerivAt_sin _).comp t (hasDerivAt_const_mul _)
  refine ((((ds.smul_const p.1).add (dc.smul_const p.2)).const_smul (w 0)).sub
    (((dc.smul_const p.1).sub (ds.smul_const p.2)).const_smul (w 1))).congr_deriv ?_
  simp only [scan, turn, perp_zero, perp_one]
  module

private lemma S_turn_deriv (w t) :
    HasDerivAt (fun r => (p.turn r).S w) (-(2 * tau) * dot (perp w) ((p.turn t).C w)) t := by
  simp only [S, ← dot_scan]
  refine (ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotCLM ℝ)
    (fun _ => p.scan_deriv w t) (fun _ => p.scan_deriv w t)).congr_deriv ?_
  change dot _ _ + dot _ _ = _
  rw [dot_smul_right, dot_smul_left, dot_comm]
  ring

private lemma decomp (w v : R2) :
    ‖w‖ ^ 2 • perp v = dot w v • perp w - dot (perp w) v • w := by
  rw [← dot_self]
  ext i
  fin_cases i <;> simp [dot, Fin.sum_univ_two] <;> ring

lemma kernel_turn_average (hp : 0 < p.D) {w} (hw : 1 / 2 ≤ ‖w‖) :
    ∫ t in (0 : ℝ)..1, (p.turn t).kernel w = K w := by
  have wn : 0 < ‖w‖ := by linarith
  have tp : 0 < tau := by unfold tau; positivity
  have dp (t) : 0 < (p.turn t).D := by rwa [D_turn]
  let f t := t • K w + (log ((p.turn t).S w) / (2 * tau * ‖w‖ ^ 2)) • up w
  have hd (t) : HasDerivAt f ((p.turn t).kernel w) t := by
    have hs := (p.turn t).S_pos (dp t) (norm_pos_iff.mp wn)
    refine (((hasDerivAt_id' t).smul_const (K w)).add ((((p.S_turn_deriv w t).log hs.ne').div_const
      (2 * tau * ‖w‖ ^ 2)).smul_const (up w))).congr_deriv ?_
    rw [one_smul, K_eq hw, kernel_eq _ hw,
      ← inv_smul_smul₀ (pow_ne_zero 2 wn.ne') (perp ((p.turn t).C w)), decomp, ← S,
      map_smul, map_sub, map_smul, map_smul, smul_smul, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2 <;> field_simp
  have hc : Continuous (fun t => (p.turn t).kernel w) :=
    continuous_iff_continuousAt.mpr fun t =>
      (smooth_kernel (dp t) w).continuousAt.comp (f := fun s => (p.turn s, w))
        (p.smooth_turn.continuous.continuousAt.prodMk_nhds continuousAt_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp [f, p.turn_per.eq]

end Pair

/-! ### Three-dimensional rotation -/

/-- Keep the rotation implementation private, since we calculate
with large expressions involving it in the scheduling proof. -/
@[no_expose] def yaw : ℝ → (R3 ≃ₗᵢ[ℝ] R3) := Coil.spinZ

lemma yaw_apply (t x) :
    yaw t x = !₂[cs t * x 0 - sn t * x 1, sn t * x 0 + cs t * x 1, x 2] := Coil.spinZ_apply ..

lemma det_yaw (t) : (yaw t).toLinearMap.det = 1 := Coil.det_spinZ t

lemma yaw_vertical (t) : yaw t (unitVec 2) = unitVec 2 := by
  ext i; fin_cases i <;> simp [yaw_apply]

lemma rows_yaw {M N : Mat 3 3} {t} (h : ∀ x, N x = yaw t (M x)) :
    rows N = (rows M).turn t := by
  have e (L : Mat 3 3) i j : transp L (unitVec i) j = L (unitVec j) i := by
    rw [← dot_unitVec_right, dot_transp, dot_unitVec_left]
  ext i <;> simp [rows_eq, Pair.turn, e, h, yaw_apply]

end VorticityPreparation.Quadratic

/-! ## Sparse angle set

Discretize the rotation average via the ordinary trapezoid rule
on symbols. The grid samples the *rotation angle*, not to be
confused with the grid sampling phase shifts of a winding.
-/

namespace VorticityPreparation.LocalizedVorticity.Quad
open Set Filter Metric
open Quadratic
open Symbol hiding Depth
open Quads hiding Exact
open scoped FastVector

/-- Error for angular grid size m; S budgets the measuring pair. -/
def Angles (S : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ (r : Pair), r.Fit S → ∀ w, 3 / 4 ≤ ‖w‖ → ‖w‖ ≤ 2 →
    ‖Trapezoidal.avg m (fun t => (r.turn t).kernel w) - K w‖ ≤ ε

private lemma trig_bound {f : ℝ → ℝ}
    (hp : Function.Periodic f 1) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∀ᶠ S in atTop, ∀ t, JetBoundAt k 1 1 f t S := by
  have hd : ContDiff ℝ k f := contDiff_infty.mp hf k
  have hp' : Function.Periodic (jetNorm k 1 1 f) 1 := by
    intro t
    rw [add_comm, ← jetNorm_shift,
      show (fun y => f (1 + y)) = f from funext fun y => by rw [add_comm, hp]]
  have hc : Continuous (jetNorm k 1 1 f) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_jetNorm_of_contDiffAt hd.contDiffAt
  obtain ⟨M, hM⟩ := (hp'.compact_of_continuous one_ne_zero hc).bddAbove
  filter_upwards [eventually_ge_atTop M] with S hs t
  exact ⟨hd.contDiffAt, (hM (mem_range_self t)).trans hs⟩

private lemma kernel_jet (k : ℕ) :
    ∀ᶠ S in atTop, ∀ r : Pair, r.Fit S → ∀ w, 3 / 4 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ t,
      JetBoundAt k 1 (S ^ (-36 : ℝ)) (fun u => (r.turn u).kernel w) t (S ^ (30 : ℝ)) := by
  have hc : Function.Periodic cs 1 := fun t => by simp [cs, tau, mul_add]
  have hs : Function.Periodic sn 1 := fun t => by simp [sn, tau, mul_add]
  filter_upwards [trig_bound hc (by unfold cs; fun_prop) k,
    trig_bound hs (by unfold sn; fun_prop) k, eventually_ge_atTop 100]
    with S jc js hS r hr w hw hw' t
  have jr : JetBoundAt k 1 1 r.turn t (S ^ 3) :=
    ((((jc t).smul (.const r.1)).sub ((js t).smul (.const r.2))).prodMk
      (((js t).smul (.const r.1)).add ((jc t).smul (.const r.2)))).weaken
      (by pay [hS, hr.size, norm_fst_le r, norm_snd_le r])
  have hf : (r.turn t).Fit (S ^ 3) :=
    ⟨by pay, jr.norm_le, by rw [Pair.D_turn]; pay [hS, hr.det]⟩
  exact (Pair.jet_kernel hf jr (by constructor <;> pay) (by pay)
    ((JetBoundAt.const w).weaken hw') hw).weaken (by pay)

lemma angles_eventually [Scale]
    {s : ℝ} (hs : 0 < s) (m : RepresentativeSequence ℕ)
    (hm : scalePower (36 * s) ≺ fun i => (m i : ℝ)) (a : ℝ) :
    Ev i, Angles (scalePower s i) (m i) (scalePower a i) := by
  unfold Angles
  nonstandard
  intro r hr w hw hw'
  let g i t := ((r i).turn t).kernel (w i)
  have hp : Ev i, Function.Periodic (g i) 1 :=
    holds_of_all fun i t => by dsimp [g]; rw [Pair.turn_per]
  have sym z : SymbolAt (scalePower (-(36 * s))) g z (scalePower (30 * s)) := by
    apply GJetAt.of_jetNorm
    rintro k ⟨n, hn⟩
    refine ⟨_, _, Growth.refl _, Growth.refl _, ?_⟩
    filter_upwards [(scalePower_tendsto hs).eventually (kernel_jet n), hr, hw, hw', hn]
      with i h hi low high hk
    rw [abs_of_pos (scalePower_pos _ _), ← neg_mul,
      Asymptotic.Npow_mul_left_apply, Asymptotic.Npow_mul_left_apply]
    exact (h _ hi _ low high _).order hk
  have he := rapid_iff_le_scalePower.mp ((trapezoid (by positivity) hm hp sym).error 0) a
  filter_upwards [hr, hw, he] with i hi low h
  simpa only [g, Pi.zero_apply, zero_add, Pair.kernel_turn_average _ hi.D_pos
    ((by norm_num : (1 : ℝ) / 2 ≤ 3 / 4).trans low)] using h

/-! ## Phase-insensitive tests

Collect the finite estimates needed of a quadratic loop.
The longitudinal averages of tests are essentially independent
of height. This is for tests on the reference mark, i.e., the
mark in the identity axes. We also have the angular quadrature.
-/

open Lens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Test (S : ℝ) (H : Mark → E) :=
  ∀ m, ‖m‖ ≤ S ^ 2 → (rows m.1).Fit (S ^ 2) →
    ∀ k, JetBoundAt k 1 (S ^ (-10000 : ℝ)) H m (S ^ (100 : ℝ))

abbrev home : Axes := .refl ℝ _

lemma proper_home : Proper home := LinearMap.det_id

def mark (L : Loop) := L.mark home

def Stable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Loop) (S R : ℝ) (n : ℕ) (ε : ℝ) :=
  ∀ t ∈ Loop.middle, ∀ z : ℝ, |z| ≤ R → ∀ H : Mark → E, Test S H →
    ‖Trapezoidal.avg n (fun σ => H (mark L σ t z)) -
      Trapezoidal.avg n (fun σ => H (mark L σ t 0))‖ ≤ ε

section Neighborhood
variable {S : ℝ}

lemma marker_size {q : Depth} {F : Motion} {t z : ℝ} {A : Set R3}
    (hb : q.Basic S A F t) (ho : q.Ordered) (hS : 0 < S)
    (hz : q.axes (z • unitVec 2) ∈ A) :
    ‖q.marker F t z‖ ≤ S ∧ (rows (q.marker F t z).1).Fit S := by
  let u (s : ℝ) := q.axes (s • unitVec 2)
  have hu : HasDerivAt u (q.axes (unitVec 2)) z := by
    have hd : HasDerivAt (fun s : ℝ => s • (unitVec 2 : R3)) (unitVec 2) z := by
      simpa using (hasDerivAt_id' z).smul_const (unitVec 2 : R3)
    exact q.axes.hasFDerivAt.comp_hasDerivAt z hd
  have he : (q.marker F t z).2 =
      ((fderiv ℝ (q.ninv F t) (u z)).comp q.stretch) (unitVec 2) := by
    have hh := ((((q.smooth_ninv F t).differentiable (by simp)) (u z)).hasFDerivAt.comp_hasDerivAt
      z hu).deriv
    change q.m⁻¹ • deriv (q.ninv F t ∘ u) z = _
    rw [hh, ContinuousLinearMap.comp_apply, q.stretch_unitVec, map_smul]
    rfl
  refine ⟨max_le (hb.ni _ hz) ?_, Pair.fit_rows (ho.ninv_mul_njac ..) hS (hb.ni _ hz) (hb.nj _ hz)⟩
  rw [he]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (hb.dni (u z) hz) _).trans (by simp)

private lemma normPair (x : Mark) : ‖rows x.1‖ ≤ ‖x‖ :=
  (rows.le_of_opNorm_le norm_rows _).trans (by simpa using norm_fst_le x)

private lemma fit_near (hS : 100 ≤ S) {x y : Mark}
    (hy : ‖y‖ ≤ S) (hf : (rows y.1).Fit S) (hd : ‖x - y‖ ≤ S ^ (-10000 : ℝ)) :
    ‖x‖ ≤ S ^ 2 ∧ (rows x.1).Fit (S ^ 2) := by
  let p := rows y.1
  let q := rows x.1
  have hx : ‖x‖ ≤ S ^ 2 := by pay [hy, hd, hS, norm_le_norm_sub_add x y]
  have hp : ‖p‖ ≤ S := hf.size
  have hq : ‖q‖ ≤ S ^ 2 := (normPair x).trans hx
  refine ⟨hx, by pay, hq, ?_⟩
  have he : ‖q - p‖ ≤ ‖x - y‖ := by
    simpa only [Prod.fst_sub, map_sub] using normPair (x - y)
  let u := cross p.1 p.2
  let v := cross q.1 q.2
  have de : v - u = cross (q - p).1 q.2 + cross p.1 (q - p).2 := by
    rw [Prod.fst_sub, Prod.snd_sub, cross_sub_left, cross_sub_right, sub_add_sub_cancel]
  have ds : ‖v - u‖ ≤ S ^ (-10 : ℝ) := by
    rw [de]
    pay [hp, hq, norm_cross_le (q - p).1 q.2, norm_cross_le p.1 (q - p).2,
      norm_fst_le p, norm_snd_le q, norm_fst_le (q - p), norm_snd_le (q - p), he, hd, hS]
  have dl : (S ^ 4)⁻¹ ≤ ‖u‖ ^ 2 := p.D_eq ▸ hf.det
  rw [norm_sub_rev] at ds
  have ho : S ^ (-3 : ℝ) ≤ ‖v‖ := by
    exact le_of_add_le_add_left ((by pay [hS, dl, ds] : ‖u - v‖ + _ ≤ ‖u‖).trans
      (norm_le_norm_sub_add u v))
  rw [Pair.D_eq]
  change _ ≤ ‖v‖ ^ 2
  pay [hS, ho]

end Neighborhood

section Estimate
variable [CompleteSpace E] [Scale]

private lemma stability {L : RepresentativeSequence Loop} {R n s}
    (hs : 0 < s) (hm : Marked L R s n)
    (hb : Ev i, ∀ t σ, ‖mark (L i) σ t 0‖ ≤ scalePower s i ∧
      (rows (mark (L i) σ t 0).1).Fit (scalePower s i)) (a : ℝ) :
    Ev i, Stable E (L i) (scalePower s i) (R i) (n i) (scalePower a i) := by
  unfold Stable
  nonstandard
  intro t ht z hz H hH
  apply rapid_iff_le_scalePower.mp _ a
  apply hm.test (b := 100 * s)
  · filter_upwards [ht, hz] with i h h'
    exact ⟨proper_home, h, h'⟩
  intro σ x hx
  apply GJetAt.of_jetNorm
  intro k _
  refine ⟨_, _, Growth.refl _, Growth.refl _, ?_⟩
  filter_upwards [hx.lt, hb, hH, holds_le_scalePower hs 100] with i hi hb' hh hS
  rw [abs_of_pos (scalePower_pos _ _), ← neg_mul, Asymptotic.Npow_mul_left_apply,
    show (10 : ℝ) ^ 4 = 10000 by norm_num] at hi ⊢
  obtain ⟨bm, bf⟩ := hb' (t i) (σ i)
  obtain ⟨hy, hf⟩ := fit_near hS bm bf hi.le
  rw [Asymptotic.Npow_mul_left_apply]
  exact hh _ hy hf _

end Estimate

/-- A loop and sample grids with sufficient quadrature accuracy. -/
structure Fair (p : Cell) (r : Rig) (L : Loop) (S R ε : ℝ) (m n : ℕ) : Prop
    extends L.Sound p r .quad R S (S ^ (1000 : ℝ)) where
  large : 100 ≤ S
  paid : Pair.paid S
  yaw_count : 0 < m ∧ (m : ℝ) ≤ S ^ (10 ^ 9 : ℝ)
  count : 0 < n ∧ (n : ℝ) ≤ S ^ (10 ^ 9 : ℝ)
  tiny : 0 < ε ∧ ε ≤ p.E ^ (-100 : ℝ)
  angles : Angles S m ε
  scalar : Stable ℝ L S R n ε
  vector : Stable R3 L S R n ε

lemma fair_eventually [Scale] {p r g s b}
    (h : RigScale p r g s b) :
    Ev i, ∃ L ε m n, Fair (p i) (r i) L (scalePower s i) (r i).aperture ε m n := by
  have hs : 0 < s := by linarith only [h.pos, h.opt]
  obtain ⟨L, n, hl, hm⟩ := RigScale.loop h .quad
  have hb : Ev i, ∀ t σ, ‖mark (L i) σ t 0‖ ≤ scalePower s i ∧
      (rows (mark (L i) σ t 0).1).Fit (scalePower s i) := by
    filter_upwards [hl, h.seat] with i hi hr t σ
    apply marker_size (hi.basics _ proper_home σ t)
      (hi.view _ proper_home σ t).safe.toOrdered (scalePower_pos ..)
    simp [show 0 ≤ (r i).aperture by pay]
  let m i := ⌈scalePower (100 * s) i⌉₊
  have hm' : scalePower (36 * s) ≺ fun i => (m i : ℝ) := by
    refine (smaller_scalePower (b := 100 * s) (by linarith)).trans_growth
      (Growth.of_le (holds_of_all fun i => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (scalePower_pos _ _)]
    exact (Nat.le_ceil _).trans (le_abs_self _)
  obtain ⟨v, hv⟩ := polyGrowth_iff_le_scalePower.mp h.poly
  filter_upwards [hl, holds_le_scalePower hs 100,
    (scalePower_tendsto hs).eventually Pair.paid_large, hm.pos, hm.small, hv, h.size,
    angles_eventually hs m hm' (-v),
    stability (E := ℝ) hs hm hb (-v), stability (E := R3) hs hm hb (-v)]
    with i hi hS paid np nn hv' size ang scl vec
  rw [Asymptotic.Npow_mul_left_apply] at hi nn
  refine ⟨_, _, _, _, hi, hS, paid, ?_, ⟨np, nn⟩, ⟨scalePower_pos .., ?_⟩, ang, scl, vec⟩
  · refine ⟨Nat.ceil_pos.mpr (scalePower_pos ..),
      (Nat.ceil_lt_add_one (scalePower_pos _ _).le).le.trans ?_⟩
    rw [Asymptotic.Npow_mul_left_apply]
    pay [hS]
  · rw [scalePower_neg, Pi.inv_apply]
    pay [size.E_one, size.V_min, (Real.le_norm_self _).trans hv']

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
