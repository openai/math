module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.PowerBoundWithLocalErrors
import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JetBounds.Mollify

/-!
# Flux cancellation and rank-one contraction

Consider the cube at a lattice point `v`. We already have a rank-one
approximation to the kick. Now we want to neglect the rest of the
cycle result — the transport contribution.

To that end, suppose that, transverse to the 0-axis, the field is
concentrated on a tube around `v`. On that tube the map sends the
transverse coordinates extremely close to those of `v`. Thus the
zeroth transport component looks like a weighted axial flux.
We cancel that flux using a closing duct with clean walls and
clean right end. This gives contraction **even across** an axial
saddle.

Thus many cycles give exponential accuracy. We use it in two ways:
suppression outside the sink core, and suppression throughout the
cube if we know the final readout is zero.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Wash

open Filter _root_.MeasureTheory Metric Set
open scoped FastNormed FastVector ContDiff Topology

variable {N L : ℝ} {v x y : R3}

@[expose] public section

theorem one_in : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩

/-! ## A duct extending in the axial direction -/

def Tube (N : ℝ) (v : R3) : Set R3 :=
  {x | ∀ i, i ≠ 0 → |x i - v i| ≤ N / 3}

structure Duct (N L : ℝ) (v x : R3) : Prop where
  lo : v 0 - 2 * N ≤ x 0
  hi : x 0 ≤ v 0 + L
  tr (i) : i ≠ 0 → |x i - v i| ≤ N

/-- Walls and right end, where we will need the field small. -/
def Vent (N L : ℝ) (v : R3) : Set R3 :=
  {x | Duct N L v x ∧ (x ∉ Tube N v ∨ v 0 + L - N ≤ x 0)}

variable [Big N]

theorem vent_cube (hx : x ∈ Vent N L v) :
    ∃ w, LatticePoint N w ∧ x ∈ Cube N w ∧
      ((∃ i, i ≠ 0 ∧ w i ≠ v i) ∨ v 0 + L - N ≤ x 0) := by
  rcases hx.2 with ho | he
  · change ¬ ∀ i, _ at ho
    push Not at ho
    obtain ⟨i, hi, hd⟩ := ho
    obtain ⟨w, hw, hx, hn⟩ := cube_other i hd.le
    exact ⟨w, hw, hx, .inl ⟨i, hi, hn⟩⟩
  · obtain ⟨w, hw, hx⟩ := cube_cover N x
    exact ⟨w, hw, hx, .inr he⟩

private theorem short (hl : 4 * N ≤ L) (hx : Duct N L v x) : ‖x - v‖ ≤ 3 * L := by
  refine norm_le_three_mul L fun i => ?_
  by_cases hi : i = 0
  · subst i
    rw [PiLp.sub_apply]
    exact abs_le.mpr (by constructor <;> tiny_linarith only [hl, pos N, hx.lo, hx.hi])
  · exact (hx.tr i hi).trans (by tiny_linarith only [hl, pos N])

end

section

/-! ## Smooth cutoff -/

def glaze (s : Set R3) : R3 → ℂ :=
  mollify 1 ((thickening 3 s).indicator (fun _ => (1 : ℂ)))

variable {s : Set R3}

theorem glaze_one (hx : x ∈ s) : glaze s =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [ball_mem_nhds x one_pos] with z hz
  refine (mollify_congr zero_le_one (fun y hy => indicator_of_mem ?_ _)).trans
    (congrFun (mollify_const _ _) z)
  exact mem_thickening_iff.mpr ⟨x, hx, (dist_triangle y z x).trans_lt
    (by tiny_linarith only [mem_ball.mp hz, mem_closedBall.mp hy])⟩

theorem glaze_zero (hx : x ∉ thickening 5 s) : glaze s =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [ball_mem_nhds x one_pos] with z hz
  refine (mollify_congr zero_le_one (fun y hy => indicator_of_notMem ?_ _)).trans
    (congrFun (mollify_const _ _) z)
  intro h
  obtain ⟨u, hu, h'⟩ := mem_thickening_iff.mp h
  apply hx
  refine mem_thickening_iff.mpr ⟨u, hu, (dist_triangle _ y _).trans_lt ?_⟩
  rw [dist_comm x]
  tiny_linarith only [mem_ball.mp hz, mem_closedBall.mp hy, h', dist_triangle y z x]

theorem glaze_int (s : Set R3) :
    LocallyIntegrable ((thickening 3 s).indicator (fun _ => (1 : ℂ))) volume :=
  continuous_const.locallyIntegrable.indicator isOpen_thickening.measurableSet

theorem indicator_le (u : Set R3) (x : R3) :
    ‖u.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  classical
  rw [indicator_apply]
  split <;> simp

theorem glaze_smooth : ContDiff ℝ ∞ (glaze s) :=
  contDiff_mollify one_pos (glaze_int s)

theorem glaze_le (s : Set R3) (x : R3) : ‖glaze s x‖ ≤ 1 :=
  norm_mollify_le zero_le_one (fun _ _ => indicator_le ..)

theorem glaze_grad (s : Set R3) (x : R3) : ‖grad (glaze s) x‖ ≤ 1e12 := by
  have h := jetAt_mollify_bounded (x := x) (k := 1) one_pos
    ((glaze_int s).integrableOn_isCompact (isCompact_closedBall ..)) (fun _ _ => indicator_le ..)
  rw [finrank_euclideanSpace_fin] at h
  exact (norm_le_three_mul _ (fun i =>
    (norm_partialDeriv_le i).trans (h.fderiv_le (by pay) le_rfl))).trans (by norm_num)

theorem grad_zero_of {c : ℂ} (h : glaze s =ᶠ[𝓝 x] fun _ => c) :
    grad (glaze s) x = 0 := by
  rw [grad_op.congr h, grad_op.const]

/-- Uncut core. -/
def pipe (N L : ℝ) (v : R3) : Set R3 :=
  {x | v 0 - N ≤ x 0 ∧ x 0 ≤ v 0 + L - N ∧ ∀ i, i ≠ 0 → |x i - v i| ≤ 3 * N / 4}

variable [Big N]

theorem through (hl : 4 * N ≤ L) (hx : x ∈ Cube N v) : x ∈ pipe N L v := by
  refine ⟨?_, ?_, fun i _ => hx i⟩ <;>
    tiny_linarith only [hl, pos N, abs_le.mp (hx 0)]

theorem sleeve (hx : x ∈ thickening 5 (pipe N L v)) :
    Duct N L v x := by
  obtain ⟨z, ⟨hlo, hhi, htr⟩, hz⟩ := mem_thickening_iff.mp hx
  rw [dist_eq_norm] at hz
  constructor
  · tiny_linarith only [large N, hlo, hz, abs_le.mp (coord x z 0)]
  · tiny_linarith only [large N, hhi, hz, abs_le.mp (coord x z 0)]
  · intro i hi
    exact (abs_sub_le _ (z i) _).trans
      (by tiny_linarith only [large N, hz, coord x z i, htr i hi])

end

/-! ## Freezing the transverse coordinates -/

def spine (v : R3) (s : ℝ) : R3 :=
  WithLp.toLp 2 fun i => if i = 0 then s else v i

def frozen (N : ℝ) (v y : R3) (i : Fin 3) (s : ℝ) : ℝ :=
  if i = 0 then weight N 1 y i (spine v s) else 0

section
variable [Big N]

theorem frozen_cont (i) : Continuous (frozen N v y i) := by
  unfold frozen
  split
  · apply (weight_cont N).comp
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    split
    · exact continuous_id
    · exact continuous_const
  · exact continuous_const

theorem frozen_ax (hv : LatticePoint N v) (hy : y ∈ Cube N v)
    {i s} (h : frozen N v y i s ≠ 0) :
    i = 0 ∧ |s - v 0| ≤ 3 * N / 4 := by
  rw [frozen] at h
  split at h
  · next hi =>
      have hx : spine v s ∈ pre N 1 y := not_not.mp fun hn => h (weight_zero N hn)
      exact ⟨hi, pre_cube hv hy hx 0⟩
  · exact (h rfl).elim

theorem K_abs (N : ℝ) [Big N] (z) : ‖Cycle.K N z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Cycle.K_nonneg N z)]
  exact K_le_one N z

theorem slope_abs (s) : ‖slope N 1 s‖ ≤ N ^ 5 := by
  rw [Real.norm_of_nonneg (slope_pos N one_in s).le]
  exact slope_le N one_in _

theorem weight_bound (i) : ‖weight N 1 y i x‖ ≤ N ^ 5 := by
  rw [weight_eq]
  pay [slope_abs (N := N) (x i), K_abs N (y - path N 1 x)]

theorem frozen_bound (i s) : ‖frozen N v y i s‖ ≤ N ^ 5 := by
  rw [frozen]
  split
  · exact weight_bound i
  · rw [norm_zero]
    pay [big N]

theorem tube_tr (hx : x ∈ Tube N v) {i : Fin 3} (hi : i ≠ 0) :
    |x i - v i| ≤ N / 2 - 1 / 4 := by
  tiny_linarith only [hx i hi, large N]

/-- On the tube the difference is tiny, and supported on the predecessor set. -/
theorem frozen_diff (hv : LatticePoint N v) (hx : x ∈ Tube N v)
    {i} (hd : weight N 1 y i x - frozen N v y i (x i) ≠ 0) :
    ‖weight N 1 y i x - frozen N v y i (x i)‖ ≤ N ^ (-990 : ℝ) ∧ x ∈ pre N 1 y := by
  rw [frozen] at hd ⊢
  by_cases he : i = 0
  · subst i
    let z := spine v (x 0)
    have hp : ‖path N 1 x - path N 1 z‖ ≤ N ^ (-998 : ℝ) := by
      refine (norm_le_three_mul (2 * N ^ (-999 : ℝ)) (fun i => ?_)).trans (by pay [big N])
      change |ramp N 1 (x i) - ramp N 1 (if i = 0 then x 0 else v i)| ≤ _
      split
      · subst i; rw [sub_self, abs_zero]; pay [big N]
      · refine (abs_sub_le _ (v i) _).trans ?_
        rw [abs_sub_comm (v i), two_mul]
        exact add_le_add (ramp_near (hv.grid i) (tube_tr hx ‹_›))
          (ramp_near (hv.grid i) (by rw [sub_self, abs_zero]; tiny_linarith only [large N]))
    rw [ite_eq_left rfl] at hd ⊢
    constructor
    · have h := (kernel N).lip (y - path N 1 x) (y - path N 1 z)
      rw [norm_sub_rev (y - path ..), sub_sub_sub_cancel_left] at h
      rw [weight_eq, weight_eq, show spine v (x 0) 0 = x 0 from rfl, ← mul_sub]
      pay [h, big N, slope_abs (N := N) (x 0), hp]
    · by_contra hn
      have h : D N < ‖y - path N 1 x‖ := lt_of_not_ge hn
      apply hd
      rw [weight_zero N hn, weight_eq, (kernel N).supp, mul_zero, sub_zero]
      rw [norm_sub_rev] at hp
      pay [h, radius_le N, big N, hp,
        norm_sub_le_norm_sub_add_norm_sub y (path N 1 z) (path N 1 x)]
  · rw [ite_eq_right he, sub_zero] at hd ⊢
    refine ⟨?_, not_not.mp fun hn => hd (weight_zero N hn)⟩
    rw [weight_eq, slope_core (hv.grid i) (tube_tr hx he)]
    pay [big N, K_abs N (y - path N 1 x)]

end

/-! ## Flux cancellation -/

def prim (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℂ :=
  ∫ t in a..s, (f t : ℂ)

theorem flux_div {W : VF} (hw : ContDiff ℝ 1 W) (hc : HasCompactSupport W)
    (i : Fin 3) {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    (∫ x : R3, f (x i) • W x i) = -∫ x, coordDivergence W x * prim a f (x i) := by
  let g := prim a f
  have hfc : Continuous (fun t => (f t : ℂ)) := Complex.continuous_ofReal.comp hf
  have hd (s) : HasDerivAt g (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have hg : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt,
      hfc.congr fun s => (hd s).deriv.symm⟩
  have hG : ContDiff ℝ 1 (g ∘ p) := hg.comp p.contDiff
  have he (x : R3) (j) : grad (g ∘ p) x j = if i = j then (f (x i) : ℂ) else 0 := by
    change fderiv ℝ (g ∘ p) x (unitVec j) = _
    rw [((hd _).hasFDerivAt.comp x p.hasFDerivAt).fderiv]
    change (unitVec j i : ℝ) • (f (x i) : ℂ) = _
    rw [unitVec_apply]
    split <;> simp
  have hb (x : R3) : dot (W x) (grad (g ∘ p) x) = f (x i) • W x i := by
    simp only [dot, he, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Complex.real_smul, mul_comm]
  have h := integral_coordDivergence_mul hw hc (fun _ _ => hG.contDiffAt)
  simp only [hb] at h
  exact neg_eq_iff_eq_neg.mp h.symm

section
variable [Big N]

theorem flux_transport {U : VF} (v) (hu : ContDiff ℝ 1 U)
    (hc : HasCompactSupport U) (i a) :
    transport N 1 U y i =
      (∫ x, (weight N 1 y i x - frozen N v y i (x i)) • U x i) -
        ∫ x, coordDivergence U x * prim a (frozen N v y i) (x i) := by
  have h : Integrable (fun x : R3 => frozen N v y i (x i) • U x i) := by
    have hk : HasCompactSupport (fun x => U x i) := hc.comp_left
      (g := fun w : C3 => w i) rfl
    exact (((frozen_cont i).comp (PiLp.continuous_apply _ _ i)).smul
      ((PiLp.continuous_apply _ _ i).comp hu.continuous)).integrable_of_hasCompactSupport
        hk.smul_left
  simp only [sub_smul]
  rw [integral_sub (transport_integrable N one_in hu.continuous y i) h,
    flux_div hu hc i (frozen_cont i) a, sub_neg_eq_add, add_sub_cancel_right]
  rfl

theorem enters (hv : LatticePoint N v) (hy : y ∈ Cube N v) (i)
    (hn : prim (v i - N) (frozen N v y i) (x i) ≠ 0) : v 0 - N ≤ x 0 := by
  by_contra! ha
  apply hn
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
  intro t ht
  have he : frozen N v y i t = 0 := by
    by_contra hne
    obtain ⟨rfl, hd⟩ := frozen_ax hv hy hne
    rw [uIcc_of_ge ha.le] at ht
    tiny_linarith (α := ℝ) only [ht.2, abs_le.mp hd, pos N]
  exact Complex.ofReal_eq_zero.mpr he

theorem prim_bound (hl : 4 * N ≤ L) (hx : Duct N L v x) (y i) :
    ‖prim (v i - N) (frozen N v y i) (x i)‖ ≤ L ^ 6 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := N ^ 5) ?_).trans ?_
  · intro t _
    rw [Complex.norm_real]
    exact frozen_bound ..
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    pay [coord x v i, short hl hx, big N, hl]

theorem vent (hg : grad (glaze (pipe N L v)) x ≠ 0) (ha : v 0 - N ≤ x 0) :
    x ∈ Vent N L v := by
  constructor
  · exact sleeve (not_not.mp fun hx => hg (grad_zero_of (glaze_zero hx)))
  refine or_iff_not_imp_right.mpr (fun hh ht => hg (grad_zero_of (glaze_one
    ⟨ha, (lt_of_not_ge hh).le, fun i hi => (ht i hi).trans ?_⟩)))
  tiny_linarith only [pos N]

/-- The field along the walls and at the right end is tiny, even paying
polynomially in the length. Then transport on the cube contracts.
The estimate is relative to a *local* input bound, down to a threshold
set by the walls/end. -/
theorem duct_flux (hl : 4 * N ≤ L) (hv : LatticePoint N v) (hy : y ∈ Cube N v)
    {W : VF} (hw : Sol W) {H : ℝ} (h0 : 0 ≤ H)
    (hr : ∀ x ∈ Vent N L v, L ^ 12 * ‖W x‖ ≤ N ^ (-999 : ℝ) * H)
    (hp : ∀ x ∈ pre N 1 y, ‖W x‖ ≤ H) (i) :
    ‖transport N 1 W y i‖ ≤ N ^ (-900 : ℝ) * H := by
  -- Trim the field to the duct.
  let d := pipe N L v
  let U x := glaze d x • W x
  have hu : ContDiff ℝ 1 U := (glaze_smooth.smul hw.smooth).of_le (by simp)
  have hd (x) (hn : U x ≠ 0) : Duct N L v x :=
    sleeve (not_not.mp fun hx => left_ne_zero_of_smul hn (glaze_zero hx).self_of_nhds)
  have hc : HasCompactSupport U := .of_support_subset_isCompact
    (isCompact_closedBall v (3 * L)) fun x hx =>
      mem_closedBall.mpr ((dist_eq_norm ..).trans_le (short hl (hd x hx)))
  have eq (x) (hx : x ∈ pre N 1 y) : U x = W x := by
    unfold U d
    rw [(glaze_one (through hl (pre_cube hv hy hx))).self_of_nhds, one_smul]
  have et : transport N 1 W y i = transport N 1 U y i := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ pre N 1 y
    · rw [eq x hx]
    · rw [weight_zero N hx, zero_smul, zero_smul]
  rw [et, flux_transport v hu hc i (v i - N)]
  refine (norm_sub_le ..).trans ((add_le_add
    (integral_ball N v (N ^ (-950 : ℝ) * H) (by pay [big N, h0]) ?_)
    (integral_bound v (by pay [big N, hl] : 0 ≤ 3 * L)
      (N ^ (-950 : ℝ) * H / L ^ 3) (by pay [big N, h0, hl]) ?_)).trans (by pay [big N, h0, hl]))
  · -- Error from freezing the transport weight.
    intro x hn
    have xd := hd x (fun e => hn (by rw [e, PiLp.zero_apply, smul_zero]))
    have hδ := left_ne_zero_of_smul hn
    constructor
    · by_cases hx : x ∈ pre N 1 y
      · pay [cube_norm (pre_cube hv hy hx), big N]
      rw [weight_zero N hx, zero_sub] at hδ
      obtain ⟨rfl, ha⟩ := frozen_ax hv hy (neg_ne_zero.mp hδ)
      refine (norm_le_three_mul N (fun j => ?_)).trans (by pay [big N])
      by_cases hj : j = 0
      · subst j; exact ha.trans (by tiny_linarith only [pos N])
      · exact xd.tr j hj
    by_cases hx : x ∈ Tube N v
    · obtain ⟨hb, hx'⟩ := frozen_diff hv hx hδ
      rw [eq x hx']
      pay [big N, hb, (PiLp.norm_apply_le _ i).trans (hp x hx')]
    · have hvx := hr x ⟨xd, .inl hx⟩
      unfold U
      rw [PiLp.smul_apply]
      pay [big N, hl, h0, hvx, glaze_le d x, PiLp.norm_apply_le (W x) i,
        weight_bound (N := N) (y := y) (x := x) i,
        frozen_bound (N := N) (v := v) (y := y) i (x i)]
  · -- Flux through the walls and right end. The primitive
    -- vanishes on the (possibly dirty) left cap.
    intro x hn
    have e : coordDivergence U x = dot (W x) (grad (glaze d) x) := by
      rw [coordDivergence_smul (glaze_smooth.differentiable (by simp) x)
        (hw.smooth.differentiable (by simp) x), hw.div, Pi.zero_apply, mul_zero,
        add_zero, advect_eq_dot]
    rw [e] at hn ⊢
    have hg : grad (glaze d) x ≠ 0 := fun he => hn (by rw [he, dot_zero_right, zero_mul])
    have hx := vent hg (enters hv hy i (right_ne_zero_of_mul hn))
    refine ⟨short hl hx.1, ?_⟩
    pay [hr x hx, norm_dot_le (W x) (grad (glaze d) x),
      glaze_grad d x, prim_bound hl hx.1 y i, big N, hl, h0]

end

@[expose] public section

/-! ## Trajectories -/

structure Slab (N : ℝ) (W : ℕ → VF) (M : ℝ) : Prop where
  sol : ∀ t ≤ steps N, Sol (W t)
  bound : ∀ t ≤ steps N, SupLe (W t) M

/-- Full drift, gain `s`, on a set of interest throughout. -/
def Drift (N : ℝ) (W : ℕ → VF) (s : ℝ) (A : Set R3) : Prop :=
  ∀ t < steps N, ∀ y ∈ A,
    Cycle.ApproxAt N (design N) 1 s (W t) (W (t + 1)) y

/-- A focused run at a lattice point (effective down to `ε`). -/
structure Focus (N : ℝ) (W : ℕ → VF) (M : ℝ) (v : R3) (s ε : ℝ) : Prop
    extends Slab N W M where
  lattice : LatticePoint N v
  step : Drift N W s (Cube N v)
  gain : s ∈ Icc 0 1
  floor : dust N ^ 80 * M ≤ ε
  vent : ∃ L, 4 * N ≤ L ∧ ∀ t ≤ steps N, ∀ x ∈ Vent N L v,
    L ^ 12 * ‖W t x‖ ≤ N ^ (-999 : ℝ) * ε

variable {W : ℕ → VF} {t : ℕ} {s ε M H : ℝ}

theorem Slab.nonneg (h : Slab N W M) : 0 ≤ M :=
  (h.bound 0 (Nat.zero_le _)).nonneg

variable [Big N]

theorem Slab.empty (h : Slab N W M) (ht : t ≤ steps N)
    (hv : LatticePoint N v) (hs : s ∈ Icc 0 1) (hd : Drift N W s (Cube N v))
    (hb : dust N ^ 100 * M ≤ H)
    (h0 : ∀ y ∈ Cube N v, ‖W 0 y‖ ≤ H) :
    ∀ x ∈ Cube N v, ‖W t x‖ ≤ N ^ 50 * H :=
  cube_stable ht (by pay [hb, h.nonneg]) (fun i hi => (h.sol i (hi.le.trans ht)).cont)
    hs hv h0 (fun _ hi _ hy =>
      near (hd _ (hi.trans_le ht) _ hy) (h.bound _ (hi.le.trans ht)) hb)

/-- Full drift in a patch around v, sufficient for the short duct. -/
abbrev patch (N : ℝ) (v : R3) : Set R3 := {x | ‖x - v‖ ≤ N ^ 4}

abbrev Sharp (N : ℝ) (W : ℕ → VF) (M : ℝ) (v : R3) : Prop :=
  Focus N W M v 1 (dust N ^ 80 * M)

theorem in_patch (hx : x ∈ Cube N v) : ‖x - v‖ ≤ N ^ 4 := by
  pay [cube_norm hx, big N]

def Initial (N : ℝ) (v : R3) : Set R3 :=
  {x | ‖x - v‖ ≤ N ∧ ∀ i, i ≠ 0 → |x i - v i| ≤ N / 8}

theorem initial_dock {d : Dock} (hd : d ≠ .erase)
    (hx : ‖x - (v + d.offset N)‖ ≤ N / 8) : x ∈ Initial N v := by
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub x (v + d.offset N) v).trans ?_
    rw [add_sub_cancel_left]
    tiny_linarith only [hx, pos N, offset_le N hd]
  · intro i hi
    have h := (coord _ _ i).trans hx
    rwa [PiLp.add_apply, offset_tr N hd hi, add_zero] at h

/-- Short-duct case for a single packet. -/
theorem Slab.focus (h : Slab N W M)
    (hv : LatticePoint N v)
    (hd : Drift N W 1 (patch N v))
    (init : ∀ x ∈ patch N v, W 0 x ≠ 0 → x ∈ Initial N v) :
    Sharp N W M v := by
  refine ⟨h, hv, fun t ht y hy => hd t ht y (in_patch hy), one_in, le_rfl,
    4 * N, le_rfl, fun t ht x hx => ?_⟩
  obtain ⟨w, hw, hc, ho⟩ := vent_cube hx
  have inside {y} (hy : y ∈ Cube N w) : ‖y - v‖ ≤ N ^ 4 := by
    have hs := short le_rfl hx.1
    refine (norm_sub_le_norm_sub_add_norm_sub y x v).trans ?_
    have hz := norm_sub_le_norm_sub_add_norm_sub y w x
    rw [norm_sub_rev w] at hz
    pay [hs, big N, cube_norm hc, cube_norm hy, hz]
  have hb : ‖W t x‖ ≤ N ^ 50 * (dust N ^ 100 * M) := by
    refine h.empty ht hw one_in (fun t ht y hy => hd t ht y (inside hy)) le_rfl ?_ x hc
    intro y hy
    suffices W 0 y = 0 by rw [this, norm_zero]; pay [h.nonneg]
    by_contra hn
    obtain ⟨hyv, hy'⟩ := init y (inside hy) hn
    rcases ho with ⟨i, hi, hne⟩ | ho
    · apply hne
      refine (hw.grid i).eq (hv.grid i) ((abs_sub_le _ (y i) _).trans_lt ?_)
      rw [abs_sub_comm (w i)]
      tiny_linarith only [hy' i hi, hy i, pos N]
    · tiny_linarith (α := ℝ) only [ho, abs_le.mp (hy 0), abs_le.mp (hc 0),
        abs_le.mp ((coord y v 0).trans hyv), pos N]
  pay [hb, h.nonneg, big N]

/-- Rank-one plus small local error. -/
theorem Focus.estimate (h : Focus N W M v s ε) (ht : t < steps N)
    (hy : y ∈ Cube N v) (hH : ε ≤ H)
    (hb : ∀ x ∈ pre N 1 y, ‖W t x‖ ≤ H) :
    ‖W (t + 1) y - out N s v (W t) • T N (y - v)‖ ≤ N ^ (-700 : ℝ) * H := by
  have hmin := h.floor.trans hH
  have h0 : 0 ≤ H := by pay [hmin, h.nonneg]
  obtain ⟨L, hl, hr⟩ := h.vent
  refine (norm_le_three_mul (N ^ (-750 : ℝ) * H) (fun i => ?_)).trans (by pay [big N, h0])
  have he := (near (h.step t ht y hy) (h.bound t ht.le) le_rfl).estimate h.gain
    (fun _ => ⟨rfl, h.lattice, hy⟩) (h.sol _ ht.le).cont h0 hb i
  have hf := duct_flux hl h.lattice hy (h.sol t ht.le) h0 (fun x hx =>
    (hr t ht.le x hx).trans (mul_le_mul_of_nonneg_left hH (by pay [big N]))) hb i
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hf).trans
    (by pay [big N, hmin, h.nonneg]))

/-! ## Contraction on suffixes -/

def Tail (N : ℝ) (W : ℕ → VF) (Ω : Set R3) (k : ℕ) (H : ℝ) : Prop :=
  ∀ t, k ≤ t → t ≤ steps N → ∀ x ∈ Ω, ‖W t x‖ ≤ H

private theorem Focus.contract (h : Focus N W M v s ε) (Ω : Set R3)
    (halve : ∀ k < steps N, ∀ B, ε ≤ B →
      Tail N W Ω k B → Tail N W Ω (k + 1) (B / 2)) :
    ∀ x ∈ Ω, ‖W (steps N) x‖ ≤ ε := by
  have hb (k) (hk : k ≤ steps N) :
      Tail N W Ω k (max ((1 / 2) ^ k * M) ε) := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact fun _ _ ht _ _ => (h.bound _ ht _).trans (le_max_left ..)
    | succ k ih =>
      have hk' : k < steps N := hk
      intro t hkt ht x hx
      refine (halve k hk' _ (le_max_right ..) (ih hk'.le) t hkt ht x hx).trans ?_
      rw [pow_succ _ k]
      pay [h.floor, h.nonneg, show 0 ≤ (1 / 2 : ℝ) ^ k by positivity]
  intro x hx
  refine (hb _ le_rfl _ le_rfl le_rfl x hx).trans ?_
  pay [half_small N, h.floor, h.nonneg, big N]

/-- Suppression away from the core (or everywhere at an inactive
cube), to the chosen error level (e.g., exponentially small in
the case of `Sharp`). -/
theorem Focus.outer (h : Focus N W M v s ε) (hx : x ∈ Cube N v)
    (ho : s ≠ 0 → WashSink N v → 4 * D N ≤ ‖x - v‖) :
    ‖W (steps N) x‖ ≤ ε := by
  let Ω := {x ∈ Cube N v | s ≠ 0 → WashSink N v → 4 * D N ≤ ‖x - v‖}
  refine h.contract Ω ?_ x ⟨hx, ho⟩
  intro k _ B hB hb u hku hu y hy
  cases u with
  | zero => exact (Nat.not_succ_le_zero _ hku).elim
  | succ t =>
    have ht : t < steps N := hu
    have he := h.estimate ht hy.1 hB (fun _ hp => hb t (Nat.le_of_succ_le_succ hku) ht.le _
      ⟨pre_cube h.lattice hy.1 hp, fun g s => pre_outer h.lattice (hy.2 g s) hp⟩)
    have hout : out N s v (W t) • T N (y - v) = 0 := by
      by_cases hg : s = 0
      · rw [out, hg, zero_smul, zero_smul]
      by_cases hs : WashSink N v
      · rw [(isPacket_T N).supp (by pay [hy.2 hg hs, big N]), smul_zero]
      · rw [out, taps_inactive hs, smul_zero, zero_smul]
    rw [hout, sub_zero] at he
    pay [he, hB, h.floor, h.nonneg, big N]

/-! In a full-gain run, on the whole central cube, the tap changes slowly.
So the later fields are close to the tapped template; and for
zero terminal readout, the suffix bound improves. -/

omit [Big N] in
theorem shift_zero (U : VF) : shift 0 U = U :=
  funext fun _ => congrArg U (sub_zero _)

theorem taps_zero_T (N : ℝ) [Big N] : taps N 0 (T N) = 1 := by
  simpa only [shift_zero] using taps_T N (sink_zero N)

theorem Sharp.cube (h : Sharp N W M 0) (ht : t < steps N)
    (hH : dust N ^ 80 * M ≤ H) (hb : ∀ y ∈ Cube N 0, ‖W t y‖ ≤ H)
    (hx : x ∈ Cube N 0) :
    ‖W (t + 1) x - taps N 0 (W t) • T N x‖ ≤ N ^ (-700 : ℝ) * H := by
  simpa only [sub_zero, out, one_smul] using
    h.estimate ht hx hH (fun _ hp => hb _ (pre_cube h.lattice hx hp))

theorem Sharp.change (h : Sharp N W M 0) (ht : t < steps N)
    (hH : dust N ^ 80 * M ≤ H) (hb : ∀ y ∈ Cube N 0, ‖W t y‖ ≤ H) :
    dist (taps N 0 (W t)) (taps N 0 (W (t + 1))) ≤ N ^ (-680 : ℝ) * H := by
  have h0 : 0 ≤ H := by pay [hH, h.nonneg]
  let c := taps N 0 (W t)
  have he : ‖taps N 0 (W (t + 1) - c • T N)‖ ≤ N ^ (-680 : ℝ) * H := by
    refine (taps_le N 0 (B := N ^ (-700 : ℝ) * H) (by pay [h0, big N])
      (fun _ hx => h.cube ht hH hb hx)).trans ?_
    pay [h0, big N]
  rw [taps_sub N 0 (h.sol _ ht).cont ((sol_T N).cont.const_smul c), taps_smul,
    taps_zero_T, mul_one] at he
  rw [dist_comm, dist_eq_norm_sub]
  exact he

variable {k : ℕ}

theorem Sharp.change_many (h : Sharp N W M 0)
    (hH : dust N ^ 80 * M ≤ H) (hb : Tail N W (Cube N 0) k H)
    (hkt : k ≤ t) (ht : t ≤ steps N) :
    ‖taps N 0 (W t) - taps N 0 (W k)‖ ≤ N ^ (-670 : ℝ) * H := by
  rw [← dist_eq_norm_sub, dist_comm]
  refine (dist_le_Ico_sum_dist (fun j => taps N 0 (W j)) hkt).trans
    ((Finset.sum_le_sum (g := fun _ => N ^ (-680 : ℝ) * H) (fun j hj => ?_)).trans ?_)
  · obtain ⟨hkj, hjt⟩ := Finset.mem_Ico.mp hj
    have hj' := hjt.trans_le ht
    exact h.change hj' hH (hb j hkj hj'.le)
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hlen : ((t - k : ℕ) : ℝ) ≤ steps N := by exact_mod_cast (Nat.sub_le t k).trans ht
    pay [hlen, hH, h.nonneg, big N]

theorem Sharp.track (h : Sharp N W M 0)
    (hH : dust N ^ 80 * M ≤ H) (hb : Tail N W (Cube N 0) k H)
    (hkt : k < t) (ht : t ≤ steps N) (hx : x ∈ Cube N 0) :
    ‖W t x - taps N 0 (W k) • T N x‖ ≤ N ^ (-650 : ℝ) * H := by
  cases t with
  | zero => exact (Nat.not_lt_zero _ hkt).elim
  | succ t =>
    have hk := Nat.le_of_lt_succ hkt
    have ht' : t < steps N := ht
    refine err_via (taps N 0 (W t) • T N x) ?_
    rw [← sub_smul]
    pay [h.cube ht' hH (hb t hk ht'.le) hx, h.change_many hH hb hk ht'.le,
      T_sup N x, big N, hH, h.nonneg]

theorem Sharp.read (h : Sharp N W M 0)
    (hH : dust N ^ 80 * M ≤ H) (hb : Tail N W (Cube N 0) k H) (hk : k < steps N) :
    ‖readChi (W (steps N)) - taps N 0 (W k)‖ ≤ N ^ (-640 : ℝ) * H := by
  have hχ : (∫ x, |chi x|) ≤ N := chi_fee.trans Big.read
  let c := taps N 0 (W k)
  have he : ‖readChi (W (steps N) - c • T N)‖ ≤ N ^ (-640 : ℝ) * H := by
    refine (norm_readChi_le _ (A := N ^ (-650 : ℝ) * H) (fun y hy => ?_)).trans
      (by pay [big N, hχ, hH, h.nonneg])
    refine h.track hH hb hk le_rfl (cube_of_norm ?_)
    rw [sub_zero]
    pay [big N, norm_lt_one_of_chi hy]
  rw [readChi_sub (h.sol _ le_rfl).cont ((sol_T N).cont.const_smul c),
    readChi_smul, read_T, mul_one] at he
  exact he

/-- Exponential suppression from zero terminal readout. -/
theorem Sharp.kill (h : Sharp N W M 0) (hr : readChi (W (steps N)) = 0) :
    ∀ x ∈ Cube N 0, ‖W (steps N) x‖ ≤ dust N ^ 80 * M := by
  refine h.contract _ (fun k hk B hB hb => ?_)
  have he := h.read hB hb hk
  rw [hr, zero_sub, norm_neg] at he
  intro t hkt ht x hx
  refine norm_via (taps N 0 (W k) • T N x) ?_
  pay [h.track hB hb hkt ht hx, he, T_sup N x, big N, hB, h.nonneg]

theorem Sharp.last (h : Sharp N W M 0) (hx : x ∈ Cube N 0) :
    ‖W (steps N) x - taps N 0 (W 0) • T N x‖ ≤ N ^ (-650 : ℝ) * M :=
  h.track (by pay [h.nonneg, big N]) (fun _ _ ht _ _ => h.bound _ ht _)
    (steps_pos N) le_rfl hx

theorem Sharp.last_read (h : Sharp N W M 0) :
    ‖readChi (W (steps N)) - taps N 0 (W 0)‖ ≤ N ^ (-640 : ℝ) * M :=
  h.read (by pay [h.nonneg, big N]) (fun _ _ ht _ _ => h.bound _ ht _) (steps_pos N)

end

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
