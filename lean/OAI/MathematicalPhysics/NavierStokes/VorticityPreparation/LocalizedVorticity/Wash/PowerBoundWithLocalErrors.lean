module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Design
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.TruncatedKernel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.VectorCalculus.Identities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Power bound with local errors

The cycle target becomes transport plus a rank-one term on each cube,
at tiny cost in the sup norm on the predecessor set.

Track a multiple of the template on the patch, controlling the
remainder by the product barrier. This gives local stability.
Global stability then follows from a patch cover and (in the physical
case) the near-contraction outside.

For component `i`, take a product of one-dimensional density bounds
in the two *other* coordinates. In coordinate `i` itself the slope
permits the constant bound. An additive unit increment in density
allows us to absorb errors while the total mass on our patch interval
grows only linearly.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Wash

open _root_.MeasureTheory Set
open scoped FastNormed FastVector ContDiff

/-- Compact template. -/
def T (N : ℝ) : VF := fun x => ofRealVec ℂ (Cycle.J N x)

/-- Rank-one coefficient for a patch, including kick taper. -/
def out (N s : ℝ) (v : R3) (W : VF) : ℂ :=
  s • taps N v W

variable (N : ℝ) [Big N]

theorem kernel : Cycle.KernelOK N := ⟨by pay [big N]⟩

theorem radius_le : Cycle.radius N ≤ D N / 4 := by
  unfold Cycle.radius
  pay [big N]

omit [Big N] in
theorem T_curl : T N = curl (fun x => Cycle.K N x • unitVec 0) := by
  funext x
  rw [T, Cycle.J, ← curl_ofRealVec]
  simp

omit [Big N] in
theorem sol_T : Sol (T N) := by
  have hf : ContDiff ℝ ∞ (fun x => Cycle.K N x • (unitVec 0 : C3)) :=
    (Cycle.K_smooth N).smul contDiff_const
  rw [T_curl]
  exact ⟨contDiff_curl hf
    (by simp), funext fun x => coordDivergence_curl ((hf.of_le (by decide)).contDiffAt)⟩

theorem isPacket_T : IsPacket (D N / 4) (T N) :=
  ⟨sol_T N, fun _ hx => by rw [T, (kernel N).J_supp ((radius_le N).trans_lt hx), map_zero]⟩

theorem T_support {x} (h : T N x ≠ 0) : ‖x‖ ≤ D N / 4 :=
  le_of_not_gt fun hx => h ((isPacket_T N).supp hx)

theorem T_lip (x y) : ‖T N x - T N y‖ ≤ N ^ (0.01 : ℝ) * ‖x - y‖ := by
  rw [T, T, ← map_sub, norm_ofRealVec]
  exact (kernel N).J_lip x y

omit [Big N] in
theorem T_real (x) : conjVec (T N x) = T N x :=
  conjVec_ofRealVec _

theorem negligible_small : Cycle.negligible N ≤ N ^ (-900 : ℝ) := by
  refine le_trans ?_ ((leak_small N).trans (by pay [big N]))
  rw [Cycle.negligible, Real.exp_le_exp]
  exact neg_le_neg (by pay [big N])

theorem T_close (x) : ‖T N x - template x‖ ≤ N ^ (-900 : ℝ) := by
  rw [T, template, ← map_sub, norm_ofRealVec]
  exact ((kernel N).J_approx x).trans (negligible_small N)

theorem T_sup : SupLe (T N) 4 := fun x =>
  (norm_le_norm_sub_add _ (template x)).trans (by pay [T_close N x, norm_template x, big N])

theorem read_T : readChi (T N) = 1 := by
  refine (readChi_congr (fun x hx => ?_)).trans readChi_template
  have h := (norm_lt_one_of_chi hx).le.trans one_le_two
  rw [T, template, (kernel N).J_eq h]

theorem taps_T {v} (hv : WashSink N v) : taps N v (shift v (T N)) = 1 := by
  have hs := (isPacket_T N).mono (show D N / 4 ≤ N / 16 by pay [big N])
  have e := taps_dock hv (d := .center) (by decide) (fun _ hx => hs.supp hx)
  rw [Dock.offset, add_zero] at e
  exact e.trans (read_T N)

theorem taps_T_le (v) : ‖taps N v (shift v (T N))‖ ≤ 1 := by
  by_cases h : WashSink N v
  · rw [taps_T N h, norm_one]
  · rw [taps_inactive h, norm_zero]
    exact zero_le_one

omit [Big N] in
theorem K_le_one (x) : Cycle.K N x ≤ 1 :=
  Cycle.K_le N x |>.trans <| (gauss_one_le x).trans <|
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by pay))

/-! ## Simplifying the target -/

/-- Transport kernel (componentwise). -/
abbrev weight (N : ℝ) := Cycle.obs N (design N)

def transport (N r : ℝ) (W : VF) (y : R3) (i : Fin 3) : ℂ :=
  ∫ x, weight N r y i x • W x i

variable {r : ℝ} {W X : VF} {y x : R3} {i : Fin 3}

omit [Big N] in
theorem weight_eq : weight N r y i x = slope N r (x i) * Cycle.K N (y - path N r x) := rfl

theorem weight_cont : Continuous (weight N r y i) :=
  ((cont_slope N r).comp (PiLp.continuous_apply _ _ i)).mul
    ((Cycle.K_smooth N).continuous.comp ((continuous_const (y := y)).sub (cont_path N r)))

theorem weight_zero (h : x ∉ pre N r y) : weight N r y i x = 0 := by
  have hx : D N < ‖y - path N r x‖ := lt_of_not_ge h
  rw [weight_eq, (kernel N).supp (by pay [radius_le N, big N, hx]), mul_zero]

theorem weight_nonneg (hr : r ∈ Icc 0 1) : 0 ≤ weight N r y i x :=
  mul_nonneg (slope_pos N hr _).le (Cycle.K_nonneg N _)

theorem compact_of_pre {E : Type*} [Zero E] {f : R3 → E}
    (hr : r ∈ Icc 0 1) (h : ∀ x ∉ pre N r y, f x = 0) : HasCompactSupport f :=
  .of_support_subset_isCompact (isCompact_closedBall y (4 * N)) fun x hx =>
    Metric.mem_closedBall.mpr ((dist_eq_norm_sub ..).trans_le
      (pre_disp hr (not_not.mp fun hn => hx (h x hn))))

theorem weight_compact (hr : r ∈ Icc 0 1) : HasCompactSupport (weight N r y i) :=
  compact_of_pre N hr (fun _ => weight_zero N)

theorem transport_integrable (hr : r ∈ Icc 0 1) (h : Continuous W) (y i) :
    Integrable (fun x => weight N r y i x • W x i) :=
  ((weight_cont N).smul ((PiLp.continuous_apply _ _ i).comp h)).integrable_of_hasCompactSupport
    (weight_compact N hr).smul_right

theorem transport_sub (hr : r ∈ Icc 0 1) (h : Continuous W) (g : Continuous X) (y i) :
    transport N r (W - X) y i = transport N r W y i - transport N r X y i := by
  simp only [transport, Pi.sub_apply, PiLp.sub_apply, smul_sub]
  exact integral_sub (transport_integrable N hr h y i) (transport_integrable N hr g y i)

variable {s : ℝ} {v : R3}

private theorem rewrite_kick (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ y ∈ Cube N v)
    (x : R3) (i : Fin 3) (z : ℂ) :
    Cycle.sense N (design N) r s y i x • z =
    (s • (rho N v x • z)) * T N (y - path N r x) i := by
  change (slope N r (x 1) * slope N r (x 2) * (s * _) *
    Cycle.J N (y - path N r x) i) • z = _
  by_cases hs : s = 0
  · rw [hs, zero_mul, mul_zero, zero_mul, zero_smul, zero_smul, zero_mul]
  obtain ⟨rfl, hv, hy⟩ := hpatch hs
  change _ = _ * (Cycle.J N _ i : ℂ)
  by_cases hx : x ∈ pre N 1 y
  · rw [mul_left_comm _ s, kick_local hv hy hx, mul_comm (s * _), mul_smul, mul_smul,
      Complex.real_smul, mul_comm]
  · have h : D N < ‖y - path N 1 x‖ := lt_of_not_ge hx
    rw [(kernel N).J_supp (by pay [radius_le N, h, big N]), PiLp.zero_apply,
      Complex.ofReal_zero, mul_zero, mul_zero, zero_smul]

private theorem target_err
    (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ y ∈ Cube N v)
    (h : Continuous W) (i) :
    Cycle.target N (design N) r s W y i - transport N r W y i -
      out N s v W * T N (y - v) i =
    ∫ x, (s • (rho N v x • W x 1)) * (T N (y - path N r x) i - T N (y - v) i) := by
  let g x := s • (rho N v x • W x 1)
  let t x := T N (y - path N r x) i
  have gc : Continuous g :=
    ((cont_rho N v).smul ((PiLp.continuous_apply _ _ 1).comp h)).const_smul s
  have hk : HasCompactSupport (fun x => rho N v x • W x 1) :=
    (rho_compact N v).smul_right
  have gk : HasCompactSupport g := (hk.comp_left (g := fun z => s • z) (smul_zero _))
  have tc : Continuous t :=
    (PiLp.continuous_apply _ _ i).comp ((sol_T N).cont.comp
      ((continuous_const (y := y)).sub (cont_path N r)))
  have it : Integrable (fun x => g x * t x) :=
    (gc.mul tc).integrable_of_hasCompactSupport gk.mul_right
  change transport N r W y i + _ - _ - _ = _
  simp only [rewrite_kick N hpatch, add_sub_cancel_left]
  rw [out, taps, ← integral_smul, ← integral_mul_const,
    ← integral_sub it ((gc.integrable_of_hasCompactSupport gk).mul_const _)]
  simp only [mul_sub]
  rfl

private theorem delta_zero (hv : LatticePoint N v) (hx : x ∈ Basin N v)
    (hn : x ∉ pre N 1 y) :
    T N (y - path N 1 x) - T N (y - v) = 0 := by
  have h : D N < ‖y - path N 1 x‖ := lt_of_not_ge hn
  have h' : D N / 4 < ‖y - v‖ := lt_of_not_ge fun h => hn (pre_basin hv hx h)
  rw [(isPacket_T N).supp h', (isPacket_T N).supp (by pay [h, big N]), sub_zero]

private theorem delta_le (hv : LatticePoint N v) (hx : x ∈ Basin N v) (y i) :
    ‖T N (y - path N 1 x) i - T N (y - v) i‖ ≤ N ^ (-997 : ℝ) := by
  refine (PiLp.norm_apply_le (T N (y - path N 1 x) - T N (y - v)) i).trans
    ((T_lip N _ _).trans ?_)
  rw [norm_sub_rev, sub_sub_sub_cancel_left]
  pay [path_near hv hx, big N]

variable {H : ℝ}

/-- Rank-one simplification of the kick with small local error. -/
theorem target_est (hs : s ∈ Icc 0 1)
    (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ y ∈ Cube N v)
    (h : Continuous W) (hH : 0 ≤ H) (hb : ∀ x ∈ pre N r y, ‖W x‖ ≤ H) (i) :
    ‖Cycle.target N (design N) r s W y i - transport N r W y i -
      out N s v W * T N (y - v) i‖ ≤ N ^ (-900 : ℝ) * H := by
  rw [target_err N hpatch h]
  refine (integral_ball N v (N ^ (-950 : ℝ) * H) (by pay [big N, hH]) ?_).trans
    (by pay [big N, hH])
  intro x hx
  obtain ⟨hk, hδ⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨rfl, hv, -⟩ := hpatch (left_ne_zero_of_smul hk)
  have hx' := rho_basin (left_ne_zero_of_smul (right_ne_zero_of_smul hk))
  refine ⟨(cube_norm (basin_cube hx')).trans (by pay [big N]), ?_⟩
  have hp : x ∈ pre N 1 y := by
    by_contra hn
    apply hδ
    rw [← PiLp.sub_apply, delta_zero N hv hx' hn, PiLp.zero_apply]
  have hw := (PiLp.norm_apply_le (W x) 1).trans (hb x hp)
  pay [delta_le N hv hx' y i, hw, rho_bound N v x, hs.1, hs.2, big N, hH]

/-- One-step hypothesis including a source allowance `B`. -/
def Near (N r s : ℝ) (W W' : VF) (y : R3) (B : ℝ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → (∀ x ∈ pre N r y, ‖W x‖ ≤ H) →
    ‖W' y - Cycle.target N (design N) r s W y‖ ≤ N ^ (-900 : ℝ) * H + B

variable {N} {B M : ℝ} {W' : VF}

theorem near (h : Cycle.ApproxAt N (design N) r s W W' y)
    (hb : SupLe W M) (hB : dust N ^ 100 * M ≤ B) :
    Near N r s W W' y B :=
  fun _ hH hi => (h hH hb hi).trans (add_le_add (by pay [big N, hH])
    ((mul_le_mul_of_nonneg_right (leak_small N) hb.nonneg).trans hB))

omit [Big N] in
theorem Near.move (hn : Near N r s W X y M) (h : ‖W' y - X y‖ + M ≤ B) :
    Near N r s W W' y B := by
  intro H hH hi
  refine err_via (X y) ?_
  tiny_linarith only [h, hn _ hH hi]

theorem Near.estimate (hn : Near N r s W W' y B)
    (hs : s ∈ Icc 0 1)
    (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ y ∈ Cube N v)
    (h : Continuous W) (hH : 0 ≤ H) (hb : ∀ x ∈ pre N r y, ‖W x‖ ≤ H) (i) :
    ‖(W' - out N s v W • shift v (T N)) y i - transport N r W y i‖ ≤
      N ^ (-800 : ℝ) * H + B := by
  let t := Cycle.target N (design N) r s W y
  change ‖W' y i - out N s v W * T N (y - v) i - _‖ ≤ _
  rw [sub_right_comm, ← sub_add_sub_cancel (W' y i) (t i) (transport N r W y i),
    add_sub_assoc]
  refine (norm_add_le ..).trans ((add_le_add
    ((PiLp.norm_apply_le (W' y - t) i).trans (hn _ hH hb))
    (target_est N hs hpatch h hH hb i)).trans ?_)
  rw [add_right_comm]
  exact add_le_add_left (by pay [big N, hH]) _

/-- Back-reaction by transporting the compact template is negligible. -/
theorem transport_T (hv : LatticePoint N v) (c : ℂ) (y i) :
    ‖transport N 1 (c • shift v (T N)) y i‖ ≤ N ^ (-900 : ℝ) * ‖c‖ := by
  refine (integral_ball N v (N ^ (-950 : ℝ) * ‖c‖) (by pay [big N]) ?_).trans
    (by pay [big N])
  intro x hx
  change weight N 1 y i x • (c * T N (x - v) i) ≠ 0 at hx
  change _ ∧ ‖weight N 1 y i x • (c * T N (x - v) i)‖ ≤ _
  have ht : T N (x - v) ≠ 0 := fun he => hx (by rw [he, PiLp.zero_apply, mul_zero, smul_zero])
  have hd := T_support N ht
  refine ⟨hd.trans (by pay [big N]), ?_⟩
  have hb : x ∈ Basin N v := basin_of_norm (hd.trans (by pay [big N]))
  rw [weight_eq, slope_core (hv.grid i) (hb i)]
  have hti := (PiLp.norm_apply_le _ i).trans (T_sup N (x - v))
  pay [big N, hti, Cycle.K_nonneg N (y - path N 1 x), K_le_one N (y - path N 1 x)]

end VorticityPreparation.LocalizedVorticity.Wash

end

public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Wash

open _root_.MeasureTheory Set
open scoped FastNormed FastVector Real

section Barrier

/-! ## Gaussian facts -/

private def g (x : ℝ) : ℝ := (√(4 * π))⁻¹ * Real.exp (-x ^ 2 / 4)

private theorem g_nonneg (x) : 0 ≤ g x := by
  unfold g; positivity

private theorem g_le (x) : g x ≤ 1 := by
  unfold g
  have h : 1 ≤ √(4 * π) := Real.one_le_sqrt.mpr (by tiny_linarith only [Real.two_le_pi])
  pay [h, Real.exp_le_one_iff.mpr
    (show -x ^ 2 / 4 ≤ 0 by tiny_linarith only [sq_nonneg x])]

private theorem g_cont : Continuous g := by unfold g; fun_prop

private theorem integral_product (f : Fin 3 → ℝ → ℝ) :
    (∫ x : R3, ∏ i, f i (x i)) = ∏ i, ∫ t, f i t :=
  ((PiLp.volume_preserving_ofLp _).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun x => ∏ i, f i (x i))).trans (integral_fin_nat_prod_volume_eq_prod f)

private theorem integrable_product {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Integrable (f i)) :
    Integrable (fun x : R3 => ∏ i, f i (x i)) :=
  ((PiLp.volume_preserving_ofLp _).integrable_comp
    (Integrable.fintype_prod h).1).mpr (Integrable.fintype_prod h)

private theorem gauss_eq (x : R3) :
    gaussianKernel (1 : ℝ) x = ∏ i, g (x i) := by
  rw [gaussianKernel_real, mul_one, mul_one, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  simp [g, Finset.prod_mul_distrib]

private theorem integral_g : (∫ x, g x) = 1 := by
  have h : (∫ x : R3, gaussianKernel (1 : ℝ) x) = 1 := integral_gaussianKernel (by simp)
  simp only [gauss_eq] at h
  rw [integral_product (fun _ => g), Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact (Odd.strictMono_pow (n := 3) ⟨1, rfl⟩).injective (h.trans (one_pow _).symm)

private theorem g_int : Integrable g := by
  by_contra hn
  exact one_ne_zero (integral_g.symm.trans (integral_undef hn))

private theorem g_mass (z : ℝ) (s : Set ℝ) : (∫ x in s, g (x - z)) ≤ 1 :=
  (setIntegral_le_integral (g_int.comp_sub_right z) (.of_forall fun _ => g_nonneg _)).trans_eq
    ((integral_sub_right_eq_self g z).trans integral_g)

private theorem slope_mass {N : ℝ} [Big N] {r : ℝ} (hr : r ∈ Icc 0 1)
    {a b : ℝ} (hab : a ≤ b) (y) :
    (∫ u in Icc a b, slope N r u * g (y - ramp N r u)) ≤ 1 := by
  have hg : Continuous (fun z => g (y - z)) := g_cont.comp (continuous_const.sub continuous_id')
  have e := intervalIntegral.integral_deriv_smul_comp (a := a) (b := b)
    (fun x _ => has_deriv N r x) (cont_slope N r).continuousOn hg
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le ((strict_mono N hr).monotone hab)] at e
  rw [integral_Icc_eq_integral_Ioc]
  refine e.trans_le ?_
  have ge (x : ℝ) : g (y - x) = g (x - y) := by rw [← neg_sub x y, g, g, neg_sq]
  simp only [ge]
  exact g_mass y _

/-! ## One-dimensional density -/

private abbrev window (N a : ℝ) := Icc (a - N ^ 5) (a + N ^ 5)

private noncomputable def density (N r a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | t + 1, y => 1 + ∫ u in window N a, g (y - ramp N r u) * density N r a t u

section
variable (N r a : ℝ)

private theorem density_one (t : ℕ) (y) : 1 ≤ density N r a t y := by
  induction t generalizing y with
  | zero => rw [density]
  | succ t ih =>
    rw [density]
    exact le_add_of_nonneg_right (integral_nonneg fun u =>
      mul_nonneg (g_nonneg _) (zero_le_one.trans (ih u)))

variable [Big N]

private theorem density_cont (t) : Continuous (density N r a t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    exact continuous_const.add
      (continuous_parametric_integral_of_continuous
        (f := fun y u => g (y - ramp N r u) * density N r a t u)
        ((g_cont.comp (continuous_fst.sub ((cont_ramp N r).comp continuous_snd))).mul
          (ih.comp continuous_snd)) isCompact_Icc)

private theorem window_le : a - N ^ 5 ≤ a + N ^ 5 := by
  tiny_linarith only [show 0 ≤ N ^ 5 by pay [big N]]

private theorem len : (∫ _ in window N a, (1 : ℝ)) = 2 * N ^ 5 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (window_le N a)]
  tiny_linarith only

private theorem density_mass (t : ℕ) :
    (∫ y in window N a, density N r a t y) ≤ (t + 1 : ℝ) * (2 * N ^ 5) := by
  induction t with
  | zero =>
    simp only [density, len, Nat.cast_zero, zero_add, one_mul]
    exact le_rfl
  | succ t ih =>
    let f (y u) := g (y - ramp N r u) * density N r a t u
    let μ := volume.restrict (window N a)
    have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
      have hc : Continuous (Function.uncurry f) :=
        (g_cont.comp (continuous_fst.sub ((cont_ramp N r).comp continuous_snd))).mul
          ((density_cont N r a t).comp continuous_snd)
      unfold μ
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    change (∫ y, 1 + ∫ u, f y u ∂μ ∂μ) ≤ _
    have h1 : Integrable (fun _ => (1 : ℝ)) μ := continuous_const.integrableOn_Icc
    have hl : Integrable (fun y => ∫ u, f y u ∂μ) μ := hi.integral_prod_left
    rw [integral_add h1 hl,
      integral_integral_swap hi, len, Nat.cast_succ]
    rw [add_comm ((t : ℝ) + 1) 1, add_mul, one_mul]
    refine add_le_add le_rfl ((integral_mono hi.integral_prod_right
      (density_cont N r a t).integrableOn_Icc (fun u => ?_)).trans ih)
    change (∫ y, f y u ∂μ) ≤ _
    unfold f
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (zero_le_one.trans (density_one ..)) (g_mass _ _)

private theorem density_le {t : ℕ} (ht : t ≤ steps N) (y) :
    density N r a t y ≤ N ^ 7 := by
  cases t with
  | zero => rw [density]; pay [big N]
  | succ t =>
    have hc : Continuous (fun u => g (y - ramp N r u) * density N r a t u) :=
      (g_cont.comp (continuous_const.sub (cont_ramp N r))).mul (density_cont N r a t)
    have h : (t : ℝ) + 1 ≤ steps N := by exact_mod_cast ht
    rw [density]
    refine (add_le_add le_rfl ((integral_mono hc.integrableOn_Icc
      (density_cont N r a t).integrableOn_Icc (fun _ =>
        mul_le_of_le_one_left (zero_le_one.trans (density_one ..)) (g_le _))).trans
          (density_mass N r a t))).trans ?_
    pay [big N, h]

end

/-! ## The barrier -/

private def factor (N r a : ℝ) (t : ℕ) (i j : Fin 3) (u : ℝ) : ℝ :=
  if j = i then 1 else density N r a t u

/-- Product barrier (center of patch `v`, step `t`, component `i`). -/
private def barrier (N r : ℝ) (v : R3) (t : ℕ) (i : Fin 3) (x : R3) : ℝ :=
  ∏ j, factor N r (v j) t i j (x j)

private def major (N r a : ℝ) (t : ℕ) (i j : Fin 3) (z : ℝ) : ℝ → ℝ :=
  (window N a).indicator fun u =>
    (if j = i then slope N r u else 1) * g (z - ramp N r u) * factor N r a t i j u

variable (N : ℝ) {r a : ℝ} {t : ℕ} {i j : Fin 3}

private theorem factor_one (u) : 1 ≤ factor N r a t i j u := by
  unfold factor
  split
  · exact le_rfl
  · exact density_one ..

private theorem barrier_one (r v t i x) : 1 ≤ barrier N r v t i x :=
  Finset.one_le_prod₀ (fun _ _ => factor_one ..)

section
variable [Big N]

private theorem barrier_le (ht : t ≤ steps N) (r v i x) :
    barrier N r v t i x ≤ N ^ 21 := by
  have hj (j) : factor N r (v j) t i j (x j) ≤ N ^ 7 := by
    unfold factor
    split
    · pay [big N]
    · exact density_le _ _ _ ht _
  refine (Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (factor_one ..))
    (fun j _ => hj j)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  pay [big N]

private theorem major_nonneg (hr : r ∈ Icc 0 1) (z u) : 0 ≤ major N r a t i j z u := by
  refine indicator_nonneg (fun x _ => mul_nonneg (mul_nonneg ?_ (g_nonneg _))
    (zero_le_one.trans (factor_one ..))) u
  split
  · exact (slope_pos N hr _).le
  · exact zero_le_one

private theorem major_int (z) : Integrable (major N r a t i j z) := by
  have hs : Continuous fun u => if j = i then slope N r u else 1 := by
    split
    · exact cont_slope N r
    · exact continuous_const
  have hf : Continuous (factor N r a t i j) := by
    unfold factor
    split
    · exact continuous_const
    · exact density_cont ..
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (((hs.mul (g_cont.comp (continuous_const.sub (cont_ramp N r)))).mul hf).integrableOn_Icc)

omit [Big N] in
private theorem major_sum (h : j ≠ i) (z) :
    1 + (∫ u, major N r a t i j z u) = factor N r a (t + 1) i j z := by
  unfold major
  rw [integral_indicator measurableSet_Icc]
  simp only [factor, ite_eq_right h, one_mul]
  rw [density]

private theorem major_le (hr : r ∈ Icc 0 1) (z) :
    (∫ u, major N r a t i j z u) ≤ factor N r a (t + 1) i j z := by
  by_cases h : j = i
  · unfold major
    rw [integral_indicator measurableSet_Icc]
    simp only [factor, ite_eq_left h, mul_one]
    exact slope_mass hr (window_le N a) z
  · rw [← major_sum N h]
    exact le_add_of_nonneg_left zero_le_one

private theorem major_prod (hr : r ∈ Icc 0 1) (v : R3) (t i) (y : R3) :
    1 + (∫ x : R3, ∏ j, major N r (v j) t i j (y j) (x j)) ≤
      barrier N r v (t + 1) i y := by
  rw [integral_product (fun j => major N r (v j) t i j (y j))]
  obtain ⟨k, hk⟩ := exists_ne i
  have h := Finset.prod_add_prod_le (g := fun _ => 1)
    (h := fun j => ∫ u, major N r (v j) t i j (y j) u)
    (f := fun j => factor N r (v j) (t + 1) i j (y j))
    (Finset.mem_univ k) (major_sum N hk _).le
    (fun _ _ _ => factor_one ..) (fun _ _ _ => major_le N hr _)
    (fun _ _ => zero_le_one) (fun _ _ => integral_nonneg (major_nonneg N hr _))
  rw [Finset.prod_const_one] at h
  exact h

end

variable [Big N] {v : R3}

private theorem weight_barrier (hr : r ∈ Icc 0 1) {x : R3} (hx : ‖x - v‖ ≤ N ^ 5) (y : R3) :
    weight N r y i x * barrier N r v t i x ≤
      ∏ j, major N r (v j) t i j (y j) (x j) := by
  have hw (j) : x j ∈ window N (v j) := by
    have h := abs_le.mp ((coord x v j).trans hx)
    constructor <;> tiny_linarith only [h]
  simp only [major, indicator_of_mem (hw _), Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  rw [weight_eq]
  have hg := Cycle.K_le N (y - path N r x)
  rw [gauss_eq] at hg
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (slope_pos N hr _).le)
    (zero_le_one.trans (barrier_one ..))

/-- Transport maps the barrier into the next barrier, leaving a gap.
Only need the hypothesis on predecessors; assume all fit in the patch. -/
private theorem transport_barrier (hr : r ∈ Icc 0 1) {B : ℝ} (hB : 0 ≤ B)
    {W : VF} {y : R3}
    (h : ∀ x ∈ pre N r y, ‖x - v‖ ≤ N ^ 5 ∧ ‖W x i‖ ≤ barrier N r v t i x * B) :
    B + ‖transport N r W y i‖ ≤ barrier N r v (t + 1) i y * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (major_prod N hr v t i y) hB)
  rw [add_mul, one_mul, ← integral_mul_const]
  refine add_le_add le_rfl (norm_integral_le_of_norm_le
    ((integrable_product (f := fun j => major N r (v j) t i j (y j))
      (fun _ => major_int N _)).mul_const B) (.of_forall fun x => ?_))
  beta_reduce
  by_cases hx : x ∈ pre N r y
  · have hn : 0 ≤ weight N r y i x := weight_nonneg N hr
    rw [norm_smul, Real.norm_of_nonneg hn]
    refine (mul_le_mul_of_nonneg_left (h x hx).2 hn).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_barrier N hr (h x hx).1 y) hB
  · rw [weight_zero N hx, zero_smul, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => major_nonneg N hr _ _)) hB

end Barrier

variable {N : ℝ} [Big N]
variable {v : R3} {r s B : ℝ}

/-! ## Template plus remainder -/

private structure Bound (N r s B : ℝ) (v : R3) (t : ℕ)
    (Ω : Set R3) (W : VF) (c : ℂ) : Prop where
  coeff : ‖c‖ ≤ t * (N ^ 40 * B)
  off : s = 0 → c = 0
  rem : ∀ x ∈ Ω, ∀ i, ‖(W - c • shift v (T N)) x i‖ ≤ barrier N r v t i x * (4 * B)

namespace Bound
variable {c : ℂ} {W X : VF} {x : R3} {t : ℕ} {Ω Ω' : Set R3}

private theorem rem_le (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) (hx : x ∈ Ω) :
    ‖(W - c • shift v (T N)) x‖ ≤ N ^ 22 * B := by
  refine (norm_le_three_mul (N ^ 21 * (4 * B)) (fun i =>
    (h.rem x hx i).trans (mul_le_mul_of_nonneg_right
      (barrier_le N ht r v i x) (by pay [hB])))).trans (by pay [big N, hB])

private theorem coeff_le (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) : ‖c‖ ≤ N ^ 41 * B := by
  have ht' : (t : ℝ) ≤ steps N := by exact_mod_cast ht
  pay [h.coeff, big N, hB, ht']

private theorem le (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) (hx : x ∈ Ω) : ‖W x‖ ≤ N ^ 50 * B := by
  have he : ‖W x - c • T N (x - v)‖ ≤ N ^ 22 * B := h.rem_le hB ht hx
  refine (norm_le_norm_sub_add (W x) (c • T N (x - v))).trans ?_
  pay [he, h.coeff_le hB ht, T_sup N (x - v), big N, hB]

private theorem new_coeff (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) (hs : s ∈ Icc 0 1)
    (hΩ : s ≠ 0 → Ω = Cube N v) (hc : Continuous W) :
    ‖out N s v W‖ ≤ ((t : ℝ) + 1) * (N ^ 40 * B) := by
  by_cases hz : s = 0
  · rw [out, hz, zero_smul, norm_zero]
    pay [big N, hB]
  have he : ‖taps N v W - c * taps N v (shift v (T N))‖ ≤ N ^ 40 * B := by
    rw [← taps_smul, ← taps_sub N v hc (((sol_T N).shift v).cont.const_smul c)]
    refine (taps_le N v (B := N ^ 22 * B) (by pay [big N, hB]) ?_).trans
      (by pay [big N, hB])
    rw [← hΩ hz]
    exact fun _ hx => h.rem_le hB ht hx
  rw [out, norm_smul, Real.norm_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
    ((norm_le_norm_sub_add _ (c * taps N v (shift v (T N)))).trans ?_)
  rw [add_mul, one_mul]
  exact (add_le_add he (by pay [h.coeff, taps_T_le N v])).trans_eq (add_comm ..)

private theorem transport_small (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v)
    (y i) :
    ‖transport N r (c • shift v (T N)) y i‖ ≤ B := by
  by_cases hz : s = 0
  · rw [h.off hz, zero_smul]
    simpa [transport] using hB
  obtain ⟨rfl, hv⟩ := hpatch hz
  exact (transport_T hv c y i).trans (by pay [big N, hB, h.coeff_le hB ht])

private theorem step (h : Bound N r s B v t Ω W c)
    (hB : 0 ≤ B) (ht : t ≤ steps N) (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ Ω = Cube N v ∧ Ω' = Cube N v)
    (hsize : ∀ x ∈ Ω, ‖x - v‖ ≤ N ^ 5)
    (hinv : ∀ y ∈ Ω', pre N r y ⊆ Ω)
    (hc : Continuous W)
    (hn : ∀ y ∈ Ω', Near N r s W X y B) :
    Bound N r s B v (t + 1) Ω' X (out N s v W) := by
  refine ⟨?_, fun hz => by rw [out, hz, zero_smul], ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact h.new_coeff hB ht hs (fun hz => (hpatch hz).2.2.1) hc
  intro y hy i
  have hp : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ y ∈ Cube N v :=
    fun hz => ⟨(hpatch hz).1, (hpatch hz).2.1, (hpatch hz).2.2.2 ▸ hy⟩
  have he := Near.estimate (hn y hy) hs hp hc (H := N ^ 50 * B) (by pay [big N, hB])
    (fun _ hx => h.le hB ht (hinv _ hy hx)) i
  have hsml := h.transport_small hB ht (fun hz => ⟨(hp hz).1, (hp hz).2.1⟩) y i
  have hg : 4 * B + ‖transport N r (W - c • shift v (T N)) y i‖ ≤
      barrier N r v (t + 1) i y * (4 * B) :=
    transport_barrier N hr (by pay [hB]) (fun x hx =>
      ⟨hsize x (hinv _ hy hx), h.rem x (hinv _ hy hx) i⟩)
  rw [transport_sub N hr hc (((sol_T N).shift v).cont.const_smul c)] at hg
  have htri := norm_le_norm_sub_add (transport N r W y i)
    (transport N r (c • shift v (T N)) y i)
  refine norm_via (transport N r W y i) ?_
  have hm : N ^ (-800 : ℝ) * (N ^ 50 * B) ≤ B := by pay [big N, hB]
  tiny_linarith only [he, hsml, hg, htri, hm, hB]

end Bound

/-! ## Local stability -/

variable {W : ℕ → VF} {m : ℕ}

private theorem patch_stable (Ω : ℕ → Set R3)
    (hm : m ≤ steps N) (hB : 0 ≤ B) (hc : ∀ t < m, Continuous (W t))
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hpatch : s ≠ 0 → r = 1 ∧ LatticePoint N v ∧ ∀ t, Ω t = Cube N v)
    (hsize : ∀ t < m, ∀ x ∈ Ω t, ‖x - v‖ ≤ N ^ 5)
    (hinv : ∀ t < m, ∀ y ∈ Ω (t + 1), pre N r y ⊆ Ω t)
    (h0 : ∀ x ∈ Ω 0, ‖W 0 x‖ ≤ B)
    (hn : ∀ t < m, ∀ y ∈ Ω (t + 1), Near N r s (W t) (W (t + 1)) y B) :
    ∀ x ∈ Ω m, ‖W m x‖ ≤ N ^ 50 * B := by
  have hb (t : ℕ) (ht : t ≤ m) : ∃ c, Bound N r s B v t (Ω t) (W t) c := by
    induction t with
    | zero =>
      refine ⟨0, by simp, fun _ => rfl, fun x hx i => ?_⟩
      rw [zero_smul, sub_zero]
      exact ((PiLp.norm_apply_le _ _).trans (h0 x hx)).trans
        (by pay [hB, barrier_one N r v 0 i x])
    | succ t ih =>
      have ht' : t < m := ht
      obtain ⟨_, h⟩ := ih ht'.le
      exact ⟨_, h.step hB (ht'.le.trans hm) hr hs
        (fun hz => ⟨(hpatch hz).1, (hpatch hz).2.1, (hpatch hz).2.2 _, (hpatch hz).2.2 _⟩)
        (hsize t ht') (hinv t ht') (hc t ht') (hn t ht')⟩
  obtain ⟨_, h⟩ := hb m le_rfl
  exact fun _ hx => h.le hB hm hx

theorem cube_stable (hm : m ≤ steps N) (hB : 0 ≤ B)
    (hc : ∀ t < m, Continuous (W t)) (hs : s ∈ Icc 0 1)
    (hv : LatticePoint N v)
    (h0 : ∀ x ∈ Cube N v, ‖W 0 x‖ ≤ B)
    (hn : ∀ t < m, ∀ y ∈ Cube N v, Near N 1 s (W t) (W (t + 1)) y B) :
    ∀ x ∈ Cube N v, ‖W m x‖ ≤ N ^ 50 * B :=
  patch_stable (fun _ => Cube N v) hm hB hc ⟨zero_le_one, le_rfl⟩ hs
    (fun _ => ⟨rfl, hv, fun _ => rfl⟩)
    (fun _ _ _ hx => (cube_norm hx).trans (by pay [big N]))
    (fun _ _ _ hy _ hx => pre_cube hv hy hx) h0 hn

theorem point_stable (x : R3) (hm : m ≤ steps N) (hB : 0 ≤ B)
    (hc : ∀ t < m, Continuous (W t))
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hrs : r = 1 ∨ s = 0)
    (h0 : ∀ y, ‖y - x‖ ≤ N ^ 5 → ‖W 0 y‖ ≤ B)
    (hn : ∀ t < m, ∀ y, ‖y - x‖ ≤ N ^ 5 → Near N r s (W t) (W (t + 1)) y B) :
    ‖W m x‖ ≤ N ^ 50 * B := by
  rcases hrs with rfl | rfl
  · obtain ⟨v, hv, hx⟩ := cube_cover N x
    have h {y} (hy : y ∈ Cube N v) : ‖y - x‖ ≤ N ^ 5 := by
      refine err_via v ?_
      rw [norm_sub_rev v]
      pay [cube_norm hy, cube_norm hx, big N]
    exact cube_stable hm hB hc hs hv (fun y hy => h0 y (h hy))
      (fun t ht y hy => hn t ht y (h hy)) x hx
  · let Ω (t : ℕ) := {y | ‖y - x‖ + t * (4 * N) ≤ N ^ 5}
    have h {t y} (hy : y ∈ Ω t) : ‖y - x‖ ≤ N ^ 5 :=
      le_trans (le_add_of_nonneg_right (by pay [big N])) hy
    refine patch_stable (v := x) Ω hm hB hc hr hs (fun hz => (hz rfl).elim)
      (fun _ _ _ hy => h hy) ?_ (fun y hy => h0 y (h hy))
      (fun t ht y hy => hn t ht y (h hy)) x ?_
    · intro t _ y hy z hz
      change ‖z - x‖ + _ ≤ _
      change ‖y - x‖ + _ ≤ _ at hy
      rw [Nat.cast_add, Nat.cast_one, add_mul] at hy
      tiny_linarith only [hy, pre_disp hr hz, norm_sub_le_norm_sub_add_norm_sub z y x]
    · change ‖x - x‖ + _ ≤ _
      rw [sub_self, norm_zero, zero_add]
      have : (m : ℝ) ≤ steps N := by exact_mod_cast hm
      pay [this, big N]

/-! ## Global stability -/

/-- Up to a representative, every point either has a patch with
step estimates around it, or enjoys pointwise near-contraction. -/
@[expose] def Cover (N : ℝ) (m : ℕ) (W : ℕ → VF) : Prop :=
  ∀ y, ∃ x, (∀ t ≤ m, W t y = W t x) ∧
    ((∃ r ∈ Icc 0 1, ∃ s ∈ Icc 0 1, (r = 1 ∨ s = 0) ∧
      ∀ t < m, ∀ z, ‖z - x‖ ≤ N ^ 5 → Cycle.ApproxAt N (design N) r s (W t) (W (t + 1)) z) ∨
     (∀ t < m, ∀ M, SupLe (W t) M → ‖W (t + 1) x‖ ≤ (1 + N ^ (-10 : ℝ)) * M))

theorem stable (hm : m ≤ steps N) (hc : ∀ t < m, Continuous (W t))
    (hcov : Cover N m W) (h0 : SupLe (W 0) B) :
    ∀ t ≤ m, SupLe (W t) (N ^ 60 * B) := by
  have hB := h0.nonneg
  have ht' {t} (ht : t ≤ m) : (t : ℝ) + 1 ≤ N ^ 2 := by
    have : (t : ℝ) ≤ steps N := by exact_mod_cast ht.trans hm
    pay [this, big N]
  have hb (t : ℕ) (ht : t ≤ m) : SupLe (W t) ((t + 1 : ℝ) * (N ^ 50 * B)) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => exact h0.mono (by pay [big N, hB])
      | succ t =>
        intro y
        obtain ⟨x, he, h⟩ := hcov y
        rw [he _ ht]
        rcases h with ⟨r, hr, s, hs, hrs, hn⟩ | hn
        · refine le_trans (point_stable (W := W) x (ht.trans hm) hB
            (fun i hi => hc i (hi.trans_le ht)) hr hs hrs (fun z _ => h0 z) ?_)
            (by pay [big N, hB])
          intro i hi z hz
          have him := hi.trans_le ht
          exact near (hn i him z hz) (ih i hi him.le)
            (by pay [big N, hB, ht' him.le])
        · have htm : t < m := ht
          refine (hn t htm _ (ih t (Nat.lt_succ_self _) htm.le)).trans ?_
          rw [add_mul, one_mul, Nat.cast_succ, add_mul ((t : ℝ) + 1)]
          exact add_le_add le_rfl (by pay [big N, hB, ht' htm.le])
  exact fun t ht => (hb t ht).mono (by pay [big N, hB, ht' ht])

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
