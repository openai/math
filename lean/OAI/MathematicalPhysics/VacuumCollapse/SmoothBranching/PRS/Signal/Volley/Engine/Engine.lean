module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Smooth wave engine

Long and short smooth solves/estimates for PRS III.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.Engine

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Micro Shard

section Support
/-!
## Periodization and support properties

Part of the retarded-wave results for PRS III.D. We will solve smooth
equations with periodic coefficients and periodized right hand sides.
Sometimes a ball of radius `0.12` has strictly inward light cones at its
rim. We use propagation rules (inner ball, periodized exterior, and
short steps near the center) on such solutions.

We use the same wave operator notation as in the optical test estimates
(`Shard`).
-/

variable {K : Type} [RCLike K]

abbrev Op (K : Type) := V 4 → LC (Fin 10) K
abbrev Field (K : Type) := V 4 → Ten K

def zg (i : Λ 3) : V 4 := tx 0 (grid i)

def Per {F : Type} (f : V 4 → F) : Prop :=
  ∀ (x : V 4) (i : Λ 3), f (x + zg i) = f x

structure Weather (p : Op K) : Prop where
  good : ∀ x, (p x).good
  smooth : ContDiff ℝ ∞ p
  per : Per p

structure Sol (p : Op K) (f u : Field K) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : Per u
  eqn : act p u = f

section
variable {F : Type} {f : V 4 → F}

@[simp] theorem zg_time (i : Λ 3) : zg i 0 = 0 := rfl
@[simp] theorem zg_space (i : Λ 3) : sp (zg i) = grid i := sp_tx ..
@[simp] theorem zg_zero : zg 0 = 0 := by rw [zg, grid_zero]; exact (txCLE 3).map_zero

theorem per_iff : Per f ↔ ∀ t, TPer (fun x => f (tx t x)) := by
  have E (t : ℝ) (x : V 3) (i) : tx t x + zg i = tx t (x + grid i) := by
    rw [zg, ← tx_add, add_zero]
  constructor
  · intro h t x i
    exact congrArg f (E t x i).symm |>.trans (h _ i)
  · intro h x i
    rw [← tx_sp x, E]
    exact h _ _ _

theorem Per.translate (h : Per f) (b : V 4) : Per (fun x => f (x+b)) := by
  intro x i
  exact congrArg f (add_right_comm x (zg i) b) |>.trans (h _ i)

theorem weather_iff {p : Forecast} : Weather p ↔ Windy p :=
  ⟨fun h => ⟨h.good, h.smooth, per_iff.mp h.per⟩, fun h => ⟨h.good, h.smooth, per_iff.mpr h.per⟩⟩

end

variable {p : Op K} {u f : Field K}

theorem Weather.translate (h : Weather p) (b : V 4) : Weather (fun x => p (x+b)) :=
  ⟨fun _ => h.good _, h.smooth.comp (contDiff_id.add contDiff_const), h.per.translate b⟩

theorem Sol.translate (h : Sol p f u) (b : V 4) :
    Sol (fun x => p (x+b)) (fun x => f (x+b)) (fun x => u (x+b)) :=
  ⟨h.smooth.comp (contDiff_id.add contDiff_const), h.per.translate b,
    funext fun x => (act_translate p u b x).trans (congrFun h.eqn _)⟩

/-! ## Rolling a supported function onto the torus -/

def mark (x : V 4) : Λ 3 := fun i => -⌊sp x i + 0.5⌋

def rep (x : V 4) : V 4 := x + zg (mark x)

theorem rep_per : Per rep := by
  intro x i
  have e : mark (x + zg i) = mark x - i := by
    funext j
    simp only [mark, sp_add, zg_space, Pi.add_apply, Pi.sub_apply, grid]
    rw [add_right_comm, Int.floor_add_intCast, neg_add, sub_eq_add_neg]
  have g : zg (mark x - i) = zg (mark x) - zg i := by
    rw [zg, zg, zg, grid_sub, ← tx_sub, sub_self]
  rw [rep, e, g, rep]
  abel

@[simp] theorem rep_time (x : V 4) : rep x 0 = x 0 := by simp [rep]

theorem rep_le (x : V 4) : ‖sp (rep x)‖ ≤ 0.5 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num), rep, sp_add, zg_space]
  intro i
  simp only [Pi.add_apply, grid, mark, Int.cast_neg, Real.norm_eq_abs, abs_le]
  have := Int.sub_one_lt_floor (sp x i + 0.5)
  have := Int.floor_le (sp x i + 0.5)
  constructor <;> linarith

private theorem close_rep {x : V 4} (h : ‖sp x‖ + ‖sp (rep x)‖ < 1) : rep x = x := by
  have hz : mark x = 0 := by
    by_contra hn
    have a : sp (rep x) - sp x = grid (mark x) := by rw [rep, sp_add, zg_space]; abel
    apply (one_le_norm_grid hn).not_gt
    rw [← a]
    exact (norm_sub_le ..).trans_lt ((add_comm ..).trans_lt h)
  rw [rep, hz, zg_zero, add_zero]

theorem rep_eq {x : V 4} (h : rad (sp x) < 0.5) : rep x = x := by
  apply close_rep
  linarith [norm_le_rad (sp x), rep_le x]

section
variable {F : Type}

def roll (g : V 4 → F) (x : V 4) : F := g (rep x)

theorem roll_per (g : V 4 → F) : Per (roll g) :=
  fun _ _ => congrArg g (rep_per ..)

theorem roll_eq (g : V 4 → F) {x : V 4} (h : rad (sp x) < 0.5) : roll g x = g x :=
  congrArg g (rep_eq h)

theorem roll_time (g : V 4 → F) (τ : ℝ) (x : V 4) :
    roll (fun y => g (tx τ 0 + y)) x = roll g (tx τ 0 + x) := by
  unfold roll rep mark
  rw [sp_add, sp_tx, zero_add, add_assoc]

variable [Zero F]

def Supported (g : V 4 → F) : Prop :=
  ∀ x, 0.3 < rad (sp x) → g x = 0

/-- Fixed translate near a point for every supported function, including at tile seams. -/
theorem roll_near (x : V 4) :
    ∀ᶠ z in 𝓝 x, ∀ g : V 4 → F, Supported g → roll g z = g (z + zg (mark x)) := by
  have h : Continuous (fun z => ‖sp (z + zg (mark x))‖) :=
    (continuous_sp.comp (continuous_id.add continuous_const)).norm
  filter_upwards [(h.continuousAt (x := x)).eventually
    (gt_mem_nhds ((rep_le x).trans_lt (show (0.5 : ℝ) < 0.6 by norm_num)))] with z hz g hg
  rw [roll, ← rep_per z (mark x)]
  set y := z + zg (mark x)
  change ‖sp y‖ < 0.6 at hz
  by_cases e : ‖sp y‖ + ‖sp (rep y)‖ < 1
  · rw [close_rep e]
  · have h₁ : 0.3 < ‖sp y‖ := by linarith [rep_le y]
    have h₂ : 0.3 < ‖sp (rep y)‖ := by linarith
    rw [hg _ (h₂.trans_le (norm_le_rad _)), hg _ (h₁.trans_le (norm_le_rad _))]

theorem Supported.near {g : V 4 → F} (h : Supported g) (x : V 4) :
    roll g =ᶠ[𝓝 x] (fun z => g (z + zg (mark x))) :=
  (roll_near x).mono fun _ hz => hz g h

end

theorem Supported.cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} (h : Supported g) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (roll g) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (hg.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq (h.near x)

theorem Supported.jn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} (h : Supported g) (k : ℕ) (x : V 4) :
    jnorm k (roll g) x = jnorm k g (rep x) := by
  rw [jnorm_congr (h.near x)]
  exact jnorm_comp_add_right ..

theorem Supported.act (h : Supported u) (hp : Per p) :
    act p (roll u) = roll (act p u) := by
  funext x
  rw [act_congr (q := fun y => p (y + zg (mark x))) (hp ..).symm (h.near x),
    act_translate]
  rfl

/-! ## Cone speed constants -/

open _root_.Matrix

def cone (M : ℝ) : Set (Mat 4 4) :=
  {a | GoodA a ∧ ‖a‖ ≤ M ∧ M⁻¹ ≤ |a.det|}

local notation "e₀" => (Pi.single 0 1 : V 4)

private theorem good_of_cauchy {a : Mat 4 4} (hs : a.IsSymm) (ht : bil a e₀ e₀ = -1)
    (hd : IsUnit a.det) (hc : ∀ w, -(bil a w w) ≤ bil a e₀ w ^ 2) : GoodA a := by
  refine ⟨Lorentz.of_perp_pos hs (ht.trans_lt (by norm_num)) ?_, by rwa [bil_single] at ht⟩
  intro w hw hn
  apply lt_of_not_ge
  intro h
  have hz := hc w
  rw [hw, zero_pow two_ne_zero] at hz
  have e := le_antisymm h (neg_nonpos.mp hz)
  have r (v : V 4) (t : ℝ) : -(bil a v v + 2 * t * bil a w v) ≤ bil a e₀ v ^ 2 := by
    have b := hc (v + t • w)
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hw,
      bil_comm hs v w, e] at b
    linarith only [b]
  have z (v) : bil a w v = 0 := affine (r v)
  specialize z (a⁻¹ *ᵥ w)
  rw [bil, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec] at z
  exact hn (dotProduct_self_eq_zero.mp z)
where
  affine {a b c : ℝ} (h : ∀ t, -(a + 2 * t * b) ≤ c) : b = 0 := by
    by_contra hb
    have : -(a + 2 * ((-c-a-1)/(2*b)) * b) = c+1 := by field_simp; ring
    linarith only [(this.symm.trans_le (h _))]

theorem compact_cone {M : ℝ} (hm : 0 < M) : IsCompact (cone M) := by
  refine (isCompact_closedBall 0 M).of_isClosed_subset ?_
    (fun _ h => mem_closedBall_zero_iff.mpr h.2.1)
  refine isClosed_iff_frequently.mpr fun a ha => ?_
  have test {s} (hc : IsClosed s) (h : cone M ⊆ s) : a ∈ s :=
    isClosed_iff_frequently.mp hc a (ha.mono fun _ hb => h hb)
  have hd : M⁻¹ ≤ |a.det| :=
    test (isClosed_le continuous_const continuous_id'.matrix_det.abs) fun _ h => h.2.2
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp ((inv_pos.mpr hm).trans_le hd))
  have ht (b : Mat 4 4) (h : b ∈ cone M) : bil b e₀ e₀ = -1 :=
    (bil_single ..).trans h.1.2
  have cb (v w : V 4) : Continuous (fun b => bil b v w) :=
    continuous_id'.bil continuous_const continuous_const
  refine ⟨good_of_cauchy (test (s := {g | g.IsSymm}) isClosed_isSymm
    fun _ h => h.1.1.isSymm)
    (test (isClosed_eq (cb e₀ e₀) continuous_const) fun b => ht b) hu ?_,
    test (isClosed_le continuous_id'.norm continuous_const) (fun _ h => h.2.1), hd⟩
  intro w
  refine test (isClosed_le (cb w w).neg ((cb e₀ w).pow 2)) (fun b hb => ?_)
  have c := hb.1.1.cauchy ((ht b hb).trans_le (by norm_num)) w
  rw [ht b hb, neg_one_mul] at c
  exact c

private theorem sliced_inv {a} (h : GoodA a) : Sliced a⁻¹ :=
  ⟨h.1.inv, by rw [h.1.inv_inv, h.2]; norm_num⟩

def Speed (C : ℝ) (a : Mat 4 4) : Prop :=
  ∀ v : V 4, 0 < v 0 → bil a⁻¹ v v < 0 → ‖v‖ ≤ C * v 0

theorem uniform_speed {M : ℝ} (hm : 0 < M) :
    ∃ C, 0 < C ∧ ∀ a ∈ cone M, Speed C a := by
  have hc := (compact_cone hm).image_of_continuousOn
    (continuousOn_id.matrix_inv fun _ h => h.1.1.det_ne)
  obtain ⟨C,hC,h⟩ := exists_uniform_speed hc (by
    rintro _ ⟨a,ha,rfl⟩; exact sliced_inv ha.1)
  refine ⟨C,hC,fun a ha v hv hb => ?_⟩
  have b := eventually_principal.mp (h.filter_mono principal_le_nhdsSet) (a⁻¹) ⟨a,ha,rfl⟩ v hb.le
  rwa [abs_of_pos hv] at b

/-! ## Finite propagation -/

open PDE

def metric (p : Op K) (x : V 4) : Mat 4 4 := (p x).a⁻¹

variable {x : V 4}

variable {a : ℝ}

/-- Either pre-zero (retarded) or post-zero (advanced). -/
def OneSide (a : ℝ) (u : Field K) : Prop :=
  (∀ x : V 4, x 0 < a → u x = 0) ∨ (∀ x : V 4, a < x 0 → u x = 0)

theorem OneSide.jn (h : OneSide a u) (hu : ContDiff ℝ ∞ u) (hx : x 0 = a) (k : ℕ) :
    jnorm k u x = 0 := by
  have hc := isClosed_eq ((contDiff_infty.mp hu) k).continuous_jnorm (continuous_const (y := 0))
  have go (s : Set ℝ) (ho : IsOpen s) (ha : a ∈ closure s)
      (hs : ∀ x : V 4, x 0 ∈ s → u x = 0) : jnorm k u x = 0 := by
    have xm : x ∈ closure ((Function.eval 0) ⁻¹' s) := by
      rw [← (isOpenMap_eval 0).preimage_closure_eq_closure_preimage (continuous_apply _)]
      change x 0 ∈ closure s
      exact hx.symm ▸ ha
    refine hc.closure_subset_iff.mpr ?_ xm
    intro y hy
    have e : u =ᶠ[𝓝 y] 0 := by
      filter_upwards [(ho.preimage (continuous_apply _)).mem_nhds hy] with z hz
      exact hs z hz
    exact (jnorm_congr e).trans jnorm_zero_fun
  exact h.elim (go (Iio a) isOpen_Iio (by rw [closure_Iio]; exact le_refl a))
    (go (Ioi a) isOpen_Ioi (by rw [closure_Ioi]; exact le_refl a))

theorem OneSide.flat (h : OneSide a u) (hu : ContDiff ℝ ∞ u) (hx : x 0 = a) :
    u x = 0 ∧ grad u x = 0 := by
  have b := h.jn hu hx 1
  have e := norm_le_zero_iff.mp ((fderiv_le_jnorm le_rfl).trans_eq b)
  refine ⟨norm_le_zero_iff.mp ((norm_le_jnorm ..).trans_eq b), ?_⟩
  funext i; rw [grad, pd, e]; rfl

private theorem Weather.metric_cd (hp : Weather p) :
    ContDiff ℝ 1 (metric p) :=
  (hp.smooth.fst.of_le (by decide)).matrix_inv fun _ => (hp.good _).1.det_ne

open scoped FastInstances.Normed in
private theorem vanish [FinitePropagation] {D : Set (V 4)}
    (hp : Weather p) (hd : Depends (metric p) D {x | x 0 = a})
    (hu : ContDiff ℝ ∞ u) (hz : OneSide a u)
    (he : ∀ y ∈ D, act p u y = 0) (hx : x ∈ D) : u x = 0 := by
  let L : LC (Fin 10) K →L[ℝ] Jet1 (Ten K) →L[ℝ] Ten K :=
    bundle₂ LC.lower LC.add_lower LC.smul_lower LC.lower_add LC.lower_smul
  refine (FinitePropagation.zero hd (fun _ _ => hp.metric_cd.contDiffAt)
    (fun _ _ => sliced_inv (hp.good _)) (fun _ _ => (hu.of_le (by decide)).contDiffAt)
    ((L.continuous.comp hp.smooth.continuous).norm.continuousOn)
    ?_ (fun _ h => hz.flat hu h.2) x hx).1
  intro y hy
  have e : wavePrincipal (p y).a u y = -L (p y) (u y, grad u y) :=
    eq_neg_of_add_eq_zero_left (neg_eq_zero.mp (he y hy))
  rw [metric, (hp.good _).1.inv_inv, e, norm_neg]
  exact ContinuousLinearMap.le_opNorm ..

theorem zero_slab [FinitePropagation] (hp : Weather p)
    (hu : ContDiff ℝ ∞ u) (hz : OneSide a u)
    {I : Set ℝ} (hc : I.OrdConnected) (ha : a ∈ I)
    (he : ∀ y : V 4, y 0 ∈ I → act p u y = 0) (hx : x 0 ∈ I) : u x = 0 := by
  have h : Per (metric p) := fun x i => by rw [metric, hp.per]; rfl
  exact vanish hp (Depends.slab hc ha hp.metric_cd.continuous.continuousOn
    (fun _ _ => sliced_inv (hp.good _)) (fun t _ => per_iff.mp h t)) hu hz he hx

theorem sub_eqn {v : Field K} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : act p u x = act p v x) : act p (u-v) x = 0 := by
  rw [← sub_add_cancel u v, act_add (u := u-v) p
    (((hu.sub hv).of_le (by decide)).contDiffAt)
    ((hv.of_le (by decide)).contDiffAt)] at he
  exact add_eq_right.mp he

theorem unique [FinitePropagation] (hp : Weather p) {v : Field K}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hz : OneSide a (u-v)) (he : act p u = act p v) : u = v :=
  funext fun x => sub_eq_zero.mp
    (zero_slab hp (hu.sub hv) hz ordConnected_univ trivial
      (fun y _ => sub_eqn hu hv (congrFun he y)) (mem_univ (x 0)))

private def fringe (o : V 4) (clock : V 4 → ℝ) (C b : ℝ) : Set (V 4) :=
  {y | clock y ≤ b ∧ dist y o ≤ C * (clock y - clock o)}

private theorem fringe_compact {clock : V 4 → ℝ} (h : Continuous clock)
    {C b : ℝ} (hc : 0 < C) : IsCompact (fringe x clock C b) :=
  (isCompact_closedBall x (C * (b - clock x))).of_isClosed_subset
    ((isClosed_le h continuous_const).inter
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_const.mul (h.sub continuous_const))))
    (fun _ hx => hx.2.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 _) hc.le))

private theorem fringe_step {clock : V 4 → ℝ} (h : Continuous clock)
    {o y v : V 4} {b C : ℝ}
    (hy : y ∈ fringe o clock C b) (hb : clock y ≠ b)
    (hstep : ∀ t, 0 < t → t * ‖v‖ ≤ C * (clock (y + t • v) - clock y)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • v ∈ fringe o clock C b := by
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => y + t • v)).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, (h.continuousAt.tendsto.comp ht).eventually
    (ge_mem_nhds (lt_of_le_of_ne hy.1 hb))] with t ht hbt
  refine ⟨hbt, (dist_triangle _ y _).trans ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (le_of_lt ht)]
  linarith only [hstep t ht, hy.2]

/-- Advanced comparison near center in a future cone. -/
theorem zero_future [FinitePropagation] (hp : Weather p)
    (hu : ContDiff ℝ ∞ u) (hz : OneSide a u)
    {C : ℝ} (hc : 0 < C) (hs : ∀ y, Speed C (p y).a)
    (hx : x 0 ≤ a) (he : ∀ y : V 4, y 0 ∈ Icc (x 0) a →
      dist y x ≤ C * (a - x 0) → act p u y = 0) : u x = 0 := by
  have h : Continuous (fun y : V 4 => y 0) := continuous_apply 0
  refine vanish (D := fringe x (fun y => y 0) C a) hp
    (Depends.backward (fringe_compact h hc) ?_) hu hz ?_ ⟨hx, by simp⟩
  · intro y hy
    by_cases hb : y 0 = a
    · exact .inr hb
    refine .inl fun v hv ht => fringe_step h hy hb fun t hp => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (hs y v hv ht) hp.le).trans_eq (mul_left_comm ..)
  · intro y hy
    have hb : 0 ≤ y 0 - x 0 := nonneg_of_mul_nonneg_right (dist_nonneg.trans hy.2) hc
    exact he y ⟨sub_nonneg.mp hb, hy.1⟩ (hy.2.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.1 _) hc.le))

/-- Inwardness at the rim. -/
def Rim (p : Op K) : Prop :=
  ∀ x : V 4, rad (sp x) = 0.12 → ∀ v : V 4, bil ((p x).a)⁻¹ v v ≤ 0 →
    0 < v 0 → sp x ⬝ᵥ sp v < 0

private theorem rad_sq_step (x v : V 3) (t : ℝ) :
    rad (x + t • v)^2 = rad x^2 + t * (2 * (x ⬝ᵥ v) + t * rad v^2) := by
  simp only [rad_sq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v x]
  ring

private theorem rim_step {x v : V 3} (hx : x ⬝ᵥ v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), rad (x + t • v) < rad x ∧ rad x < rad (x - t • v) := by
  have h : Continuous (fun t => 2 * (x ⬝ᵥ v) + t * rad v^2) := by fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((h.continuousAt (x := 0)).eventually (gt_mem_nhds (show _ < 0 by dsimp; linarith)))] with t ht hv
  change 0 < t at ht
  constructor
  · refine (sq_lt_sq₀ (rad_nonneg _) (rad_nonneg _)).mp ?_
    rw [rad_sq_step]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hv)
  · refine (sq_lt_sq₀ (rad_nonneg _) (rad_nonneg _)).mp ?_
    rw [sub_eq_add_neg, ← neg_smul, rad_sq_step]
    have h₁ : -t * rad v^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (sq_nonneg _)
    exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) (by linarith))

theorem compact_cylinder (r a b : ℝ) :
    IsCompact {y : V 4 | rad (sp y) ≤ r ∧ y 0 ∈ Icc a b} := by
  have h := (isCompact_Icc (a := a) (b := b) |>.prod (isCompact_rad_le (n := 3) r)).image
    (txCLE 3).continuous
  convert h using 1
  ext y
  constructor
  · intro hy
    exact ⟨(y 0, sp y), ⟨hy.2, hy.1⟩, tx_sp y⟩
  · rintro ⟨⟨t,z⟩, h, rfl⟩
    change rad (sp (tx t z)) ≤ _ ∧ _
    rw [sp_tx]
    exact ⟨h.2,h.1⟩

theorem zero_interior [FinitePropagation] (hp : Weather p) (hr : Rim p)
    (hu : ContDiff ℝ ∞ u) (hz : OneSide a u)
    (he : ∀ y, rad (sp y) ≤ 0.12 → act p u y = 0)
    (hx : x 0 ≤ a) (hx' : rad (sp x) ≤ 0.12) : u x = 0 := by
  refine vanish hp (Depends.backward (compact_cylinder 0.12 (x 0) a) ?_) hu hz
    (fun y hy => he _ hy.1) ⟨hx', le_rfl, hx⟩
  intro y hy
  obtain h|h := hy.2.2.eq_or_lt
  · exact .inr h
  refine .inl fun v hv ht => ?_
  have e : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    simpa using! (tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.smul tendsto_const_nhds) :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (y + (0 : ℝ) • v)))
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), rad (sp (y + t • v)) ≤ 0.12 := by
    obtain hh|hh := hy.1.eq_or_lt
    · filter_upwards [rim_step (hr y hh v ht.le hv)] with t he
      rw [sp_add, sp_smul]
      exact he.1.le.trans hh.le
    · exact ((continuous_rad.comp continuous_sp).continuousAt.tendsto.comp e).eventually
        (ge_mem_nhds hh)
  filter_upwards [self_mem_nhdsWithin, hi,
    ((continuous_apply _).continuousAt.tendsto.comp e).eventually (ge_mem_nhds h)] with t ht hi he
  change 0 < t at ht
  exact ⟨hi, hy.2.1.trans (le_add_of_nonneg_right (mul_nonneg ht.le hv.le)), he⟩

private def outer : Set (V 4) := ⋂ i, {x | 0.12 ≤ rad (sp (x + zg i))}

private theorem closed_outer : IsClosed outer :=
  isClosed_iInter fun _ => isClosed_le continuous_const
    ((continuous_rad.comp continuous_sp).comp (continuous_id.add continuous_const))

private theorem outer_rep : x ∈ outer ↔ 0.12 ≤ rad (sp (rep x)) := by
  constructor
  · exact fun h => mem_iInter.mp h (mark x)
  · intro hx
    refine mem_iInter.mpr fun i => ?_
    change (0.12 : ℝ) ≤ rad (sp (x + zg i))
    by_contra! h
    rw [← rep_per x i, rep_eq (h.trans (by norm_num))] at hx
    exact h.not_ge hx

private theorem outer_near (x : V 4) :
    ∀ᶠ z in 𝓝 x, 0.12 ≤ rad (sp (z + zg (mark x))) → z ∈ outer := by
  let g (z : V 4) : ℝ := if 0.12 ≤ rad (sp z) then 0 else 1
  have h : Supported g := fun _ hz => ite_eq_left ((show (0.12 : ℝ) < 0.3 by norm_num).trans hz).le
  filter_upwards [h.near x] with z hz h
  rw [outer_rep]
  change g (rep z) = g _ at hz
  simpa [g,h] using hz

private theorem outer_step (hp : Weather p) (hr : Rim p) (hx : x ∈ outer) :
    PastStep (metric p) outer x := by
  intro v hv ht
  have e : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using! (tendsto_const_nhds.sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.smul tendsto_const_nhds) :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (x - (0 : ℝ) • v)))
  obtain h|h := (outer_rep.mp hx).eq_or_lt
  · have ht' : bil ((p (rep x)).a)⁻¹ v v ≤ 0 := by
      rw [rep, hp.per]
      exact ht.le
    filter_upwards [rim_step (hr (rep x) h.symm v ht' hv),
      e.eventually (outer_near x)] with t hh he
    apply he
    rw [sub_add_eq_add_sub, sp_sub, sp_smul]
    exact h.le.trans hh.2.le
  · have hc : Continuous (fun z => rad (sp (z + zg (mark x)))) :=
      (continuous_rad.comp continuous_sp).comp (continuous_id.add continuous_const)
    exact e.eventually ((hc.continuousAt (x := x)).eventually (le_mem_nhds h) |>.mp
      (outer_near x))

theorem zero_exterior [FinitePropagation] (hp : Weather p) (hr : Rim p)
    {C : ℝ} (hc : 0 < C) (hs : ∀ y, Speed C (p y).a)
    (hu : ContDiff ℝ ∞ u) (hz : OneSide a u)
    (he : ∀ y, 0.12 ≤ rad (sp (rep y)) → act p u y = 0)
    (hx : a ≤ x 0) (hx' : 0.12 ≤ rad (sp (rep x))) : u x = 0 := by
  have h : Continuous (fun y : V 4 => -y 0) := (continuous_apply 0).neg
  have hk := (fringe_compact (b := -a) (x := x) h hc).inter_right closed_outer
  refine vanish hp (Depends.forward hk ?_) hu hz
    (fun y hy => he _ (outer_rep.mp hy.2))
    ⟨⟨neg_le_neg hx, by simp⟩, outer_rep.mpr hx'⟩
  intro y hy
  by_cases hb : y 0 = a
  · exact .inr hb
  refine .inl (PastStep.inter ?_ (outer_step hp hr hy.2))
  intro v hv ht
  simp only [sub_eq_add_neg, ← smul_neg]
  refine fringe_step h hy.1 (fun e => hb (neg_inj.mp e)) fun t hp => ?_
  simp only [norm_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hs y v hv ht) hp.le).trans_eq (by ring)

end Support

section Torus
/-!
## Smooth solves with an exponential cost

For PRS III.D. Global smooth solutions by compatibility of slab
solutions. For estimates we iterate on bounded slabs (forward
or backward), propagating the same Sobolev level for the Cauchy data;
the small loss for space-time bounds is taken only on output.

This is a crude estimate: we trade even many orders in the coefficient
and source norms for control through any desired fixed order on output.
-/

open Ground

variable {K : Type} [RCLike K]
variable {p : Op K} {f u : Field K} {T : Set ℝ} {k : ℕ} {t : ℝ}

theorem curry_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : ContDiff ℝ ∞ f) : (Ground.curry f).Class k T := by
  intro t ht x
  rw [uncurry_curry]
  exact ((contDiff_infty.mp hf) k).contDiffAt

theorem Per.curry {E : Type} {f : V 4 → E} (hf : Per f) :
    (Ground.curry f).Per T :=
  fun t _ => per_iff.mp hf t

theorem Weather.nice (hp : Weather p) : NiceLC k T (Ground.curry p) :=
  ⟨curry_class hp.smooth, hp.per.curry, fun _ _ _ => hp.good _⟩

private theorem curry_act (p : Op K) (u : Field K) (t x) :
    (Ground.curry p t x).resid ((Ground.curry u).j2 t x) = act p u (tx t x) := by
  rw [Ground.j2, Ground.j1, uncurry_curry]
  rfl

theorem Sol.tor (h : Sol p f u) : TorSol T (Ground.curry p) (Ground.curry f) (Ground.curry u) :=
  ⟨curry_class h.smooth, h.per.curry, fun t _ x =>
    (curry_act ..).trans (congrFun h.eqn (tx t x))⟩

section
/-! ## Existence -/

private def window (t r : ℝ) := Icc (t-r) (t+r)

private theorem window_center {r : ℝ} (hr : 0 < r) : t ∈ window t r :=
  ⟨by linarith, by linarith⟩

variable [TorAPI]

private theorem local_ex (hp : Weather p) (hc : ContDiff ℝ ∞ f) (hf : Per f)
    (t : ℝ) (r : Set.Ioi (0 : ℝ)) :
    ∃ u : Field K, TorSol (window t r) (Ground.curry p) (Ground.curry f) (Ground.curry u) ∧
      (Ground.curry u).pair t = 0 ∧ ContDiff ℝ ∞ u := by
  have hr : 0 < (r : ℝ) := r.2
  obtain ⟨v,hv,he,-,hs⟩ := TorAPI.solve_top (fun _ => hp.nice) (by linarith)
    (sub_one_lt (t-r)) (lt_add_one (t+r)) (window_center hr)
    (fun _ => ⟨_,Phase.gauge_valid.zero⟩) (fun _ => curry_class hc) hf.curry
  exact ⟨v.uncurry, by rwa [curry_uncurry], by rwa [curry_uncurry], hs⟩

theorem solve (hp : Weather p) (hc : ContDiff ℝ ∞ f) (hf : Per f) (t : ℝ) :
    ∃ u, Sol p f u ∧
      ∀ x : V 4, (∀ y : V 4, y 0 ∈ uIcc t (x 0) → f y = 0) → u x = 0 := by
  choose v hv he hs using local_ex hp hc hf t
  have e {r s : Set.Ioi (0 : ℝ)} (hrs : r ≤ s) :
      EqOn (Ground.curry (v r)) (Ground.curry (v s)) (window t r) := by
    have hr : 0 < (r : ℝ) := r.2
    exact hp.nice.unique (by linarith) le_rfl (window_center hr) (hv r)
      ((hv s).mono (Icc_subset_Icc (by gcongr) (by gcongr))) (by rw [he, he])
  let R (a : ℝ) : Set.Ioi (0 : ℝ) := ⟨|a-t|+1, show 0 < |a-t|+1 by positivity⟩
  have hR (a : ℝ) : a ∈ Ioo (t-R a) (t+R a) := by
    dsimp [R]
    constructor <;> linarith [le_abs_self (a-t), neg_le_abs (a-t)]
  have hx (a) : a ∈ window t (R a) := Ioo_subset_Icc_self (hR a)
  let u : Field K := fun x => v (R (x 0)) x
  have near (x : V 4) : u =ᶠ[𝓝 x] v (R (x 0)) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Icc_mem_nhds (hR (x 0)).1 (hR (x 0)).2)] with y hy
    change v (R (y 0)) y = v (R (x 0)) y
    rw [← tx_sp y]
    rcases le_total (R (y 0)) (R (x 0)) with h|h
    · exact congrFun (e h (hx _)) _
    · exact congrFun (e h hy).symm _
  refine ⟨u,⟨contDiff_iff_contDiffAt.mpr (fun x =>
    (hs _).contDiffAt.congr_of_eventuallyEq (near x)), ?_, ?_⟩, ?_⟩
  · refine per_iff.mpr (fun a => ?_)
    exact (hv _).per a (hx a)
  · funext x
    rw [act_congr rfl (near x), ← tx_sp x, ← curry_act]
    exact (hv _).eqn _ (hx _) _
  intro x hz
  let r := R (x 0)
  change v r x = 0
  rw [← tx_sp x]
  suffices h : Ground.curry (v r) (x 0) = 0 by exact congrFun h _
  by_cases h : t = x 0
  · rw [← h]
    exact congrArg Prod.fst (he r)
  have hi : uIcc t (x 0) ⊆ window t r :=
    ordConnected_Icc.uIcc_subset (window_center r.2) (hx _)
  have hz' : EqOn (Ground.curry f) 0 (uIcc t (x 0)) :=
    fun _ ha => funext fun _ => hz _ ha
  exact hp.nice.collar le_rfl (hv r) (inf_lt_sup.mpr h) hi left_mem_uIcc
    (he r) hz' right_mem_uIcc

end

/-! ## Norms on a slab -/

variable {M N : ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V 4 → F}

def JB (k : ℕ) (T : Set ℝ) (g : V 4 → F) (M : ℝ) : Prop :=
  ∀ x : V 4, x 0 ∈ T → jnorm k g x ≤ M

theorem JB.mono (h : JB k T g M) {j S} (hj : j ≤ k) (hs : S ⊆ T) (hn : M ≤ N) :
    JB j S g N :=
  fun x hx => (jnorm_mono hj).trans ((h x (hs hx)).trans hn)

theorem JB.nn (h : JB k T g M) (ht : t ∈ T) : 0 ≤ M :=
  (jnorm_nonneg ..).trans (h (tx t 0) ht)

theorem JB.clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : JB k T g M) (L : F →L[ℝ] G) (hc : ContDiff ℝ ∞ g) :
    JB k T (L ∘ g) (‖L‖ * M) :=
  fun x hx => (jnorm_clm_comp L ((contDiff_infty.mp hc _).contDiffAt)).trans
    (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))

private theorem iso_iff (ht : Span T) (hg : ContDiff ℝ ∞ g) :
    Iso k T (Ground.curry g) M ↔ 0 ≤ M ∧ JB k T g M := by
  rw [Iso_jnorm_iff ht (curry_class hg), uncurry_curry, JB]

end

structure Climate (k : ℕ) (T : Set ℝ) (p : Op K) (M : ℝ) : Prop where
  weather : Weather p
  jets : JB k T p M
  det (x : V 4) : x 0 ∈ T → M⁻¹ ≤ |(p x).a.det|

theorem Climate.mono (h : Climate k T p M) {j S} (hj : j ≤ k) (hs : S ⊆ T) :
    Climate j S p M :=
  ⟨h.weather, h.jets.mono hj hs le_rfl, fun _ hx => h.det _ (hs hx)⟩

theorem Climate.cone (h : Climate k T p M) {x : V 4} (hx : x 0 ∈ T) : (p x).a ∈ cone M :=
  ⟨h.weather.good x, (norm_fst_le _).trans ((norm_le_jnorm ..).trans (h.jets x hx)),
    h.det x hx⟩

/-- Complexifying operator coefficients. -/
def tint : LC (Fin 10) K →L[ℝ] LC (Fin 10) ℂ :=
  lcEmbed.toContinuousLinearMap

theorem Weather.tinted (h : Weather p) : Weather (tint ∘ p) :=
  ⟨h.good, tint.contDiff.comp h.smooth, fun x i => congrArg tint (h.per x i)⟩

section

private theorem path [RegAPI] {v : Ground (LC (Fin 10) ℂ)} {r : ℝ}
    (ht : Span T) (hc : v.Class 2 T) (hw : WS r 1 T v M)
    (hyp : ∀ t ∈ T, WC.Hyp (v t) M) : WC.PathC1 T r M v v.dt := by
  have h1 := hc.of_le (show 1 ≤ 2 by decide)
  obtain ⟨hl,hr⟩ := (WS_dt_iff h1 ht).mp hw
  refine ⟨⟨hyp, (WS_zero_iff.mp hl).2, fun x _ he =>
    (h1.hasDerivAt he x).continuousAt.continuousWithinAt⟩, (WS_zero_iff.mp hr).2, fun x _ he =>
    ((Class.dt (k := 1) hc).hasDerivAt he x).continuousAt.continuousWithinAt,
    fun x _ he => (h1.hasDerivAt he x).hasDerivWithinAt⟩

variable (K) [RegAPI]

private theorem uniform_reg (hk : 51000 ≤ k) (hm : 0 < M) :
    ∃ D : ℝ, 1 ≤ D ∧ M ≤ D ∧ ∀ {p : Op K} {T}, Span T → Climate (k+2) T p M →
        WC.WaveReg T k D (lcWave (Ground.curry p)) := by
  obtain ⟨P,hP,hyp⟩ := WC.compact_hyp (compact_cone hm) (fun _ hx => hx.1)
  obtain ⟨C,hC,w⟩ := Rg_ws (E := LC (Fin 10) ℂ) k
  let L := ‖tint (K := K)‖ * M
  refine ⟨max P (max M (C*L)), hP.trans (le_max_left ..),
    le_max_of_le_right (le_max_left ..), ?_⟩
  intro p T ht hp
  have hc := hp.weather.tinted.smooth
  have h : Iso (k+2) T (Ground.curry (tint ∘ p)) L :=
    (iso_iff ht hc).mpr ⟨mul_nonneg (norm_nonneg (tint (K := K))) hm.le,
      hp.jets.clm _ hp.weather.smooth⟩
  have ww := w (Iso_rg (j := 1) h le_rfl) hp.weather.tinted.per.curry
  exact (path ht (curry_class hc)
    (WS_valid.mono ww (le_max_of_le_right (le_max_right ..)))
    (fun t hx => (hyp (w := Ground.curry (tint ∘ p) t)
      (fun x => hp.cone (x := tx _ x) hx)).mono (le_max_left ..))).waveReg
      (by exact_mod_cast (show 50000 ≤ k by omega))

end

private def Paid (k : ℕ) (u : Field K) (t A : ℝ) : Prop :=
  Phase.gauge k ((Ground.curry u).pair t) A ∧
    ∀ x : V 4, x 0 = t → jnorm (k-200) u x ≤ A

private theorem Paid.mono (h : Paid k u t N) (hn : N ≤ M) : Paid k u t M :=
  ⟨Phase.gauge_valid.mono h.1 hn, fun _ hx => (h.2 _ hx).trans hn⟩

private theorem Paid.start (h : OneSide t u) (hc : ContDiff ℝ ∞ u) : Paid k u t 0 := by
  have hp : (Ground.curry u).pair t = 0 := by
    apply Prod.ext
    · exact funext fun x => (h.flat hc (x := tx t x) rfl).1
    · funext x
      have e := (curry_class hc).grad (mem_univ t) x 0
      rw [Ground.j1, uncurry_curry, (h.flat hc (x := tx t x) rfl).2] at e
      exact e.symm
  exact ⟨by rw [hp]; exact Phase.gauge_valid.zero, fun x hx => (h.jn hc hx _).le⟩

/-! ## Short steps -/

variable (K) in
private theorem step [TorAPI] [RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
    (hk : 51000 ≤ k) (hm : 0 < M) :
    ∃ C, 1 ≤ C ∧ ∀ {p : Op K} {a b} {f u A}, a < b → b-a ≤ 1 →
      Climate (k+2) (Icc a b) p M → ContDiff ℝ ∞ f → Per f →
      JB (k+2) (Icc a b) f A → Sol p f u →
      ∀ {t}, t ∈ Icc a b → Paid k u t A → ∀ s ∈ Icc a b, Paid k u s (C*A) := by
  obtain ⟨D,hD,hDM,reg⟩ := uniform_reg K hk hm
  obtain ⟨I,hI,iso⟩ := TorAPI.iso_bound (Fin 10) K hk D
  obtain ⟨W,hW,w⟩ := Rg_ws (E := Ten K) k
  have hk' : 50000 ≤ (k : ℝ) := by exact_mod_cast (show 50000 ≤ k by omega)
  obtain ⟨P,hP,pair⟩ := tor_bound (Fin 10) K hk'
    ((show (1:ℝ) ≤ 50000 by norm_num).trans hk') (lt_add_one _).le D 1
  refine ⟨max (max 1 I) (P*(1+W)), le_max_of_le_left (le_max_left ..), ?_⟩
  intro p a b f u A hab hlen hp hc hf hj hu t ht hx s hs
  have ha := hj.nn ht
  have hT := Span.Icc hab
  have hr := reg hT hp
  constructor
  · have ws := w (Iso_rg (j := 0) ((iso_iff hT hc).mpr ⟨ha,hj⟩) (by omega)) hf.curry
    have wave := pair hab hlen hr hu.tor ht hx.1 (WS_of_le ws (sub_one_lt _).le le_rfl)
    refine Phase.gauge_valid.mono (WaveBall.pair wave s hs) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) ha)
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left (mul_nonneg hW.le ha) hlen)) hP.le
  · have iu := iso hab (hlen.trans hD) (curry_class hp.weather.smooth) hp.weather.per.curry
      ((iso_iff hT hp.weather.smooth).mpr
        ⟨zero_le_one.trans hD, hp.jets.mono (by omega) Subset.rfl hDM⟩)
      hr.hyp hu.tor ht hx.1
      ((iso_iff hT hc).mpr ⟨ha, hj.mono (by omega) Subset.rfl le_rfl⟩)
    exact fun x he => (((iso_iff hT hu.smooth).mp iu).2 x (he.symm ▸ hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right ..)) ha)

/-! ## Iteration -/

private theorem penultimate {a b r : ℝ} (hr : 0 ≤ r) (h : |b-a| ≤ r+1) :
    ∃ c ∈ uIcc a b, |c-a| ≤ r ∧ |b-c| ≤ 1 := by
  by_cases h' : |b-a| ≤ 1
  · exact ⟨a, left_mem_uIcc, by simpa, h'⟩
  rw [abs_le] at h h'
  rcases le_total a b with hab|hab
  · rw [uIcc_of_le hab]
    have : 1 < b-a := lt_of_not_ge fun he => h' ⟨by linarith, he⟩
    refine ⟨b-1, ⟨by linarith,by linarith⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  · rw [uIcc_of_ge hab]
    have : b-a < -1 := lt_of_not_ge fun he => h' ⟨he, by linarith⟩
    refine ⟨b+1, ⟨by linarith,by linarith⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

section
variable [TorAPI] [RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
variable (K)

/-- Exponential cost of solving on a long slab.

Assumptions here are smoothness and jet bounds (on the slab itself);
the solution is charged from a slice where it vanishes to one side,
and one can take any upper bound on the time distance to that slice. -/
theorem long (i : ℕ) (hm : 0 < M) :
    ∃ B, 0 ≤ B ∧ ∀ {T : Set ℝ}, T.OrdConnected →
      ∀ {t L}, t ∈ T → (∀ s ∈ T, |s-t| ≤ L) →
      ∀ {p : Op K} {f u N}, Climate (i+60000) T p M → ContDiff ℝ ∞ f → Per f →
      Sol p f u → OneSide t u → JB (i+60000) T f N →
      JB i T u (Real.exp (B * (1+L)) * N) := by
  let k := i+55000
  have hi : k+2 ≤ i+60000 := by unfold k; omega
  obtain ⟨C,hC,pay⟩ := step K (k := k) (by unfold k; omega) hm
  refine ⟨Real.log C, Real.log_nonneg hC, ?_⟩
  intro T hT t L ht hL p f u N hp hc hf hu hz hj
  have hn := hj.nn ht
  have it (n : ℕ) (s) (hs : s ∈ T) (hsn : |s-t| ≤ (n:ℝ)) : Paid k u s (C^n*N) := by
    induction n generalizing s with
    | zero =>
      have : s = t := by simpa [sub_eq_zero] using hsn
      rw [this,pow_zero,one_mul]
      exact (Paid.start hz hu.smooth).mono hn
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      rw [Nat.cast_succ] at hsn
      obtain ⟨a,ha,han,hsa⟩ := penultimate (Nat.cast_nonneg n) hsn
      have ha := hT.uIcc_subset ht hs ha
      have ineq : N ≤ C^n*N := le_mul_of_one_le_left hn (one_le_pow₀ hC)
      by_cases e : a = s
      · rw [← e]; exact (ih a ha han).mono (le_mul_of_one_le_left (hn.trans ineq) hC)
      have sub := hT.uIcc_subset ha hs
      exact pay (inf_lt_sup.mpr e) ((max_sub_min_eq_abs a s).trans_le hsa)
        (hp.mono hi sub) hc hf (hj.mono hi sub ineq) hu left_mem_uIcc
        (ih a ha han) s right_mem_uIcc
  intro x hx
  have h : i ≤ k-200 := by unfold k; omega
  refine (jnorm_mono h).trans (((it _ _ hx ((hL _ hx).trans (Nat.le_ceil _))).2 x rfl).trans
    (mul_le_mul_of_nonneg_right ?_ hn))
  rw [← Real.exp_log (zero_lt_one.trans_le hC), ← Real.exp_nat_mul, Real.log_exp,
    mul_comm _ (Real.log C)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Nat.ceil_lt_add_one
    ((abs_nonneg _).trans (hL _ ht))).le.trans_eq (add_comm ..)) (Real.log_nonneg hC))

end

/-! ## Ordinary retarded volley -/

section
variable {P : Forecast} {g v : Field ℝ}

theorem of_sharp (hp : Windy P) (hk : Sharp k M P) :
    Climate k univ P M :=
  ⟨weather_iff.mpr hp, fun x _ => hk.jets x, fun x _ => hk.det x⟩

private theorem edge_zero (hg : Watch t g) {x : V 4} (hx : 0.12 ≤ rad (sp x)) :
    g x = 0 := by
  by_contra ne
  have hc : Continuous (fun s : ℝ => g (s • x)) :=
    hg.smooth.continuous.comp (continuous_id.smul continuous_const)
  have nz : g ((1 : ℝ) • x) ≠ 0 := by simpa
  have ev : ∀ᶠ s in 𝓝[>] (1:ℝ), 1 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h⟩ := (ev.and ((hc.continuousAt (x := 1)).continuousWithinAt.tendsto.eventually
    (eventually_ne_nhds nz))).exists
  have b := hg.supp _ h
  have hs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
  rw [sp_smul,rad_smul] at b
  exact b.not_gt (hx.trans_lt (lt_mul_of_one_lt_left
    ((by norm_num : (0:ℝ) < 0.12).trans_le hx) hs))

private theorem watching (hg : Watch t g) : Supported g :=
  fun _ hx => edge_zero hg (((by norm_num : (0.12:ℝ) < 0.3).trans hx).le)

private theorem early (hg : Watch t g) (x : V 4) (hx : x 0 ≤ t) : roll g x = 0 :=
  hg.past _ (by simpa)

private theorem works [TorAPI] [PDE.FinitePropagation]
    (hp : Climate k univ P M) (hm : 0 < M) (hr : Rim P) (hg : Watch t g) :
    Watch t (volley P t g) ∧ act P (volley P t g) = g := by
  obtain ⟨C,hC,hs⟩ := uniform_speed hm
  obtain ⟨v,hv,init⟩ := solve hp.weather ((watching hg).cd hg.smooth) (roll_per _) t
  have past (x : V 4) (hx : x 0 ≤ t) : v x = 0 :=
    init x (by rw [uIcc_of_ge hx]; exact fun y hy => early hg y hy.2)
  let u (x : V 4) := if rad (sp x) < 0.2 then v x else 0
  have away (x : V 4) (hx : 0.12 < rad (sp x)) : u x = 0 := by
    dsimp [u]
    split
    next hi =>
      rcases le_total (x 0) t with h|h
      · exact past _ h
      exact zero_exterior hp.weather hr hC (fun _ => hs _ (hp.cone trivial)) hv.smooth
        (.inl (fun _ hy => past _ hy.le)) (by rw [hv.eqn]; exact fun _ => edge_zero hg) h
        (by rw [rep_eq (hi.trans (by norm_num))]; exact hx.le)
    rfl
  have patch (x : V 4) : ContDiffAt ℝ ∞ u x ∧ act P u x = g x := by
    have hc := (continuous_rad.comp continuous_sp).continuousAt (x := x)
    by_cases hi : rad (sp x) < 0.2
    · have e : u =ᶠ[𝓝 x] v :=
        (hc.eventually (gt_mem_nhds hi)).mono fun _ hy => ite_eq_left hy
      refine ⟨hv.smooth.contDiffAt.congr_of_eventuallyEq e, ?_⟩
      rw [act_congr rfl e, hv.eqn, roll_eq _ (hi.trans (by norm_num))]
    have hx : 0.12 < rad (sp x) := by linarith
    have e : u =ᶠ[𝓝 x] 0 := (hc.eventually (lt_mem_nhds hx)).mono away
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, ?_⟩
    rw [act_congr rfl e, act_zero, edge_zero hg hx.le]; rfl
  have hw : Watch t u :=
    ⟨contDiff_iff_contDiffAt.mpr (fun x => (patch x).1),
      fun x hx => by simp [u,past x hx],
      fun _ hx => le_of_not_gt fun hy => hx (away _ hy)⟩
  exact Classical.epsilon_spec (p := fun u => Watch t u ∧ act P u = g)
    ⟨u,hw,funext fun x => (patch x).2⟩

private theorem jn_unroll (hg : Watch t g) (i) (x : V 4) :
    jnorm i g x ≤ jnorm i (roll g) x := by
  by_cases h : rad (sp x) < 0.5
  · rw [(watching hg).jn, rep_eq h]
  have hx : 0.12 < rad (sp x) := by linarith
  have hc := (continuous_rad.comp continuous_sp).continuousAt (x := x)
  have e : g =ᶠ[𝓝 x] 0 := (hc.eventually (le_mem_nhds hx)).mono fun _ => edge_zero hg
  rw [jnorm_congr e, jnorm_zero_fun]
  exact jnorm_nonneg ..

theorem volley_cost [TorAPI] [RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
    [PDE.FinitePropagation] (j M) :
    ∃ C, ∀ {P m speed}, C ≤ speed → Windy P → Sharp (j+60000) M P → Reads m P →
      Volley j speed P := by
  by_cases hm : 0 < M
  swap
  · exact ⟨0,fun _ _ hs => (hm (zero_lt_one.trans_le hs.one_le)).elim⟩
  choose B nn cost using (fun i => long ℝ i hm)
  obtain ⟨C,hC⟩ := ((finite_Iic j).image B).bddAbove
  refine ⟨C,?_⟩
  intro P m speed hs hw hj rd
  have hp := of_sharp hw hj
  have go {t g} (hg : Watch t g) := works hp hm rd.inward hg
  refine ⟨?_, fun h => (go h).1, fun h => (go h).2, ?_⟩
  · intro t
    obtain ⟨ha,he⟩ := go (show Watch t 0 from
      ⟨contDiff_const, fun _ _ => rfl, fun _ h => (h rfl).elim⟩)
    exact funext fun _ => zero_slab hp.weather ha.smooth (.inl (fun _ h => ha.past _ h.le))
      ordConnected_univ trivial (fun x _ => congrFun he x) trivial
  intro i t f x R hi hf hx hR
  obtain ⟨hu,he⟩ := go hf
  have sol : Sol P (roll f) (roll (volley P t f)) :=
    ⟨(watching hu).cd hu.smooth, roll_per _, by rw [(watching hu).act hp.weather.per, he]⟩
  have hb : JB (i+60000) (Icc t (x 0)) (roll f) R := by
    intro y hy
    rw [(watching hf).jn]
    exact hR _ (by simpa)
  have ht := left_mem_Icc.mpr hx
  have hL (s) (h : s ∈ Icc t (x 0)) : |s-t| ≤ x 0-t := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact sub_le_sub_right h.2 _
  have charge := cost i ordConnected_Icc ht hL (hp.mono (by omega) (subset_univ _))
    ((watching hf).cd hf.smooth) (roll_per _) sol
    (.inl (fun _ h => early hu _ h.le)) hb x (right_mem_Icc.mpr hx)
  rw [add_sub_assoc]
  exact (jn_unroll hu i x).trans (charge.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((hC ⟨i,hi,rfl⟩).trans hs) (add_nonneg zero_le_one (sub_nonneg.mpr hx)))) (hb.nn ht)))

end

end Torus

section Cubes
/-!
## Joint parameters via cubes

For PRS III.D. We need a crude, finite-loss, exponential-in-length
bound for derivatives of smooth parametrized solutions of the advanced
equation. On carriers varying over cubes, we write a single equation
for the mixed difference of the solutions and charge with the preceding
field estimate. The forcing involves lower face differences: their
long-time exponential costs are simply folded into the new exponential.

The cubes can vary parameters and space-time simultaneously (by
translating the solutions). Bounds on such differences yield the
desired joint regularity by cube calculus.
-/

open Ultra

variable {K : Type} [RCLike K]
variable {T : Set ℝ} {k : ℕ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem two (k : ℕ) : (k : ℕ∞ω) + 2 ≤ ∞ := by
  exact WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) + 2 ≤ ⊤)

theorem jnorm_j2 {g : V 4 → F} {x : V 4} (hg : ContDiffAt ℝ ∞ g x) :
    jnorm k (j2 g) x ≤ jnorm (k+2) g x := by
  have hc := j2_cd hg (two k)
  have h0 := jnorm_nonneg (f := g) (k := k+2) (x := x)
  have hpd (i) : jnorm (k+1) (pd i g) x ≤ jnorm (k+2) g x :=
    jnorm_pd (hg.of_le (by simp [add_assoc, one_add_one_eq_two])) i
  rw [jnorm_prod hc, jnorm_prod hc.fst]
  refine max_le (max_le (jnorm_mono (by omega))
    ((jnorm_pi_le_iff hc.fst.snd h0).mpr fun i =>
      (jnorm_mono (by omega)).trans (hpd i))) ?_
  exact (jnorm_pi_le_iff hc.snd h0).mpr fun i =>
    (jnorm_pi_le_iff (contDiffAt_pi.mp hc.snd i) h0).mpr fun j =>
      (jnorm_pd (hg.pd j (by simp [add_assoc, one_add_one_eq_two])) i).trans (hpd j)

theorem act_smooth {p : Op K} {u : Field K} (hp : ContDiff ℝ ∞ p)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (act p u) :=
  contDiff_iff_contDiffAt.mpr fun _ => act_cd hp.contDiffAt hu.contDiffAt (by decide)

theorem act_per {p : Op K} {u : Field K} (hp : Per p) (hu : Per u) :
    Per (act p u) :=
  fun x i => (act_translate p u _ x).symm.trans (act_congr (hp x i)
    (.of_forall fun y => hu y i))

open scoped FastInstances.Normed in
private theorem bill (K : Type) [RCLike K] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : Op K} {u : Field K} {T M N},
      ContDiff ℝ ∞ p → ContDiff ℝ ∞ u → JB k T p M → JB (k+2) T u N →
      JB k T (act p u) (C*M*N) := by
  let L := LC.residL (Fin 10) K
  refine ⟨‖L‖ * 2^k, mul_nonneg (norm_nonneg L) (by positivity), ?_⟩
  intro p u T M N hp hu hm hn x hx
  refine (jnorm_bilinear L ((contDiff_infty.mp hp _).contDiffAt)
    (j2_cd hu.contDiffAt (two k))).trans ?_
  rw [mul_assoc ‖L‖ _ M, mul_assoc ‖L‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (hm x hx) (by positivity))
    ((jnorm_j2 hu.contDiffAt).trans (hn x hx)) (jnorm_nonneg ..)
    (by have := hm.nn hx; positivity)) (norm_nonneg L)

/-! ## Differencing the wave equation -/

variable {s : Finset ℕ}

private theorem cdif_lift {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : A → B → Prop) (h : ∀ {a b c d}, P a c → P b d → P (a-b) (c-d))
    {u : Cu A} {v : Cu B} (hu : OnCube s (P u v)) : P (cdif s u) (cdif s v) := by
  induction s using Finset.induction_on generalizing u v with
  | empty => rw [cdif_empty, cdif_empty]; exact hu.vertex Finset.Subset.rfl
  | insert i s hi ih =>
    rw [cdif_insert hi, cdif_insert hi]
    have e := Finset.subset_insert i s
    exact h (ih ((hu.shift (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self i s))).subset e)) (ih (hu.subset e))

private theorem cdif_cd {u : Cu (E → F)} (hu : OnCube s (ContDiff ℝ ∞ u)) :
    ContDiff ℝ ∞ (cdif s u) :=
  cdif_lift (fun a (_ : ℝ) => ContDiff ℝ ∞ a)
    (fun ha hb => ha.sub hb) (v := 0) hu

omit [NormedSpace ℝ F] in
private theorem cdif_per {u : Cu (V 4 → F)} (hu : OnCube s (Per u)) :
    Per (cdif s u) := by
  intro x i
  rw [cdif_apply, cdif_apply]
  exact cdif_congr fun _ h => hu h x i

private theorem cdif_D {u : Cu (E → F)} {x : E} (hu : OnCube s (DifferentiableAt ℝ u x)) :
    fderiv ℝ (cdif s u) x = cdif s (fderiv ℝ u x) :=
  (cdif_lift (fun a b => DifferentiableAt ℝ a x ∧ fderiv ℝ a x = b)
    (fun ha hb => ⟨ha.1.sub hb.1, by rw [fderiv_sub ha.1 hb.1, ha.2, hb.2]⟩)
    (fun _ h => ⟨hu h,rfl⟩)).2

private theorem cdif_j2 {u : Cu (V 4 → F)} (hu : OnCube s (ContDiff ℝ ∞ u)) (x) :
    j2 (cdif s u) x = cdif s (j2 u x) := by
  refine (cdif_lift (fun a b => ContDiffAt ℝ 2 a x ∧ j2 a x = b) ?_
    (fun _ h => ⟨((hu h).of_le (by decide)).contDiffAt,rfl⟩)).2
  intro a b c d ha hb
  exact ⟨ha.1.sub hb.1, by
    rw [← ha.2, ← hb.2, eq_sub_iff_add_eq,
      ← j2_add (f := a-b) (ha.1.sub hb.1) hb.1, sub_add_cancel]⟩

private theorem difference {p : Cu (Op K)} {f u : Cu (Field K)} (h : OnCube s (Sol p f u)) :
    act (vertex s p) (cdif s u) =
      cdif s f - ∑ a ∈ s.powerset.erase s,
        act (cdif (s \ a) (cshift a p)) (cdif a u) := by
  have main : cdif s f = ∑ a ∈ s.powerset,
      act (cdif (s \ a) (cshift a p)) (cdif a u) := by
    funext x
    let op (j : Jet2 (Ten K)) (l : LC (Fin 10) K) := l.resid j
    have ho : Biadditive op := ⟨fun _ _ _ => LC.resid_add .., fun _ _ _ => LC.add_resid ..⟩
    have e : OnCube s (f x = op (j2 u x) (p x)) := fun _ hy => congrFun (h hy).eqn.symm x
    rw [cdif_apply, cdif_congr e, cdif_bilinear ho, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hu : OnCube a (ContDiff ℝ ∞ u) :=
      fun _ hx => (h (hx.trans (Finset.mem_powerset.mp ha))).smooth
    rw [← cdif_j2 hu, act, cdif_apply]
    rfl
  rw [main, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
    add_sub_cancel_right, Finset.sdiff_self, cdif_empty, vertex_cshift, Finset.empty_union]

/-! ## Charging the mixed difference -/

/-- A cube of advanced solutions and costs for the inputs. -/
structure Sheet (box : Ultra.Box) (a b : ℝ) (p : Cu (Op K)) (f u : Cu (Field K))
    (k : ℕ) (M : ℝ) : Prop where
  le : a ≤ b
  weather : box.At (Weather p)
  det : box.At (∀ x : V 4, x 0 ∈ Icc a b → M⁻¹ ≤ |(p x).a.det|)
  sol : box.At (Sol p f u)
  zero : box.At (∀ x : V 4, b < x 0 → u x = 0)
  source {s : Finset ℕ} : s ⊆ box.axes → JB k (Icc a b) (cdif s f) (box.step s)
  coeff {s r : Finset ℕ} : s ⊆ box.axes → r ⊆ box.axes → Disjoint s r →
    JB k (Icc a b) (cdif s (cshift r p)) (M * box.step s)

variable (K) in
private def Ticket (n i : ℕ) (M B : ℝ) : Prop :=
  ∀ {box a b} {p : Cu (Op K)} {f u : Cu (Field K)} {k}, i + 70000*n ≤ k →
    Sheet box a b p f u k M → ∀ {s}, s ⊆ box.axes → s.card < n →
    JB i (Icc a b) (cdif s u) (Real.exp (B * (1 + (b-a))) * box.step s)

private theorem bundle {ι : Type} {r : Finset ι} {g : V 4 → F} {q : ι → V 4 → F} {G H S : ℝ}
    (hc : ContDiff ℝ ∞ g) (hg : JB k T g G)
    (hq : ∀ i ∈ r, ContDiff ℝ ∞ (q i) ∧ JB k T (q i) H)
    (hs : G + (r.card:ℝ)*H ≤ S) : JB k T (g - ∑ i ∈ r, q i) S := by
  intro x hx
  have ca (i) (hi : i ∈ r) : ContDiffAt ℝ k (q i) x :=
    (contDiff_infty.mp (hq i hi).1 k).contDiffAt
  have cs : ContDiffAt ℝ k (∑ i ∈ r, q i) x := by
    rw [show (∑ i ∈ r, q i) = (fun x => ∑ i ∈ r, q i x) from funext fun _ => Finset.sum_apply ..]
    exact ContDiffAt.sum ca
  exact (jnorm_sub (contDiff_infty.mp hc k).contDiffAt cs).trans ((add_le_add (hg x hx)
    ((jnorm_sum ca).trans (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (hq i hi).2 x hx) |>.trans_eq
      (nsmul_eq_mul ..)))).trans hs)

theorem absorb {C B L : ℝ} (hc : 0 ≤ C) (hl : 1 ≤ L) :
    C * Real.exp (B*L) ≤ Real.exp ((C+B)*L) := by
  rw [add_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right hc hl).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))) (Real.exp_pos _).le

section
variable (K) [TorAPI] [Ground.RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]

private theorem ticket {M : ℝ} (hm : 0 < M) (n i : ℕ) : ∃ B, 0 ≤ B ∧ Ticket K n i M B := by
  induction n generalizing i with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨B,hB,subvine⟩ := ih (i+60000+2)
    obtain ⟨W,hW,w⟩ := bill K (i+60000)
    obtain ⟨P,hP,pay⟩ := long K i hm
    let C := 1 + 2^n * W * M
    have hC : 0 ≤ C := by unfold C; positivity
    refine ⟨P + (C+B), by positivity, ?_⟩
    intro box a b p f u k hk h s hs hn
    rw [Nat.mul_succ, Nat.add_comm (70000*n), ← Nat.add_assoc] at hk
    have hi : i+60000 ≤ k :=
      (Nat.add_le_add_left (by decide : 60000 ≤ 70000) i).trans ((Nat.le_add_right ..).trans hk)
    have hi' : i+60000+2+70000*n ≤ k :=
      (Nat.add_le_add_right
        (show i+60000+2 ≤ i+70000 from (Nat.add_assoc ..).trans_le
          (Nat.add_le_add_left (by decide) i)) _).trans hk
    have th : Climate (i+60000) (Icc a b) (vertex s p) M := by
      have j := h.coeff (Finset.empty_subset _) hs (Finset.disjoint_empty_left _)
      rw [cdif_empty, vertex_cshift, Finset.empty_union, Box.step_empty, mul_one] at j
      exact ⟨h.weather.vertex hs, j.mono hi Subset.rfl le_rfl, h.det.vertex hs⟩
    have sm : OnCube box.axes (ContDiff ℝ ∞ u) := fun _ e => (h.sol e).smooth
    have sol : Sol (vertex s p) (act (vertex s p) (cdif s u)) (cdif s u) :=
      ⟨cdif_cd (sm.subset hs), cdif_per (fun _ e => (h.sol (e.trans hs)).per), rfl⟩
    have hz : OneSide b (cdif s u) := by
      refine .inr fun x hx => ?_
      rw [cdif_apply]
      exact (cdif_congr (fun _ e => h.zero (e.trans hs) x hx)).trans (cdif_zero _)
    have hb (t) (ht : t ∈ Icc a b) : |t-b| ≤ b-a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact sub_le_sub_left ht.1 _
    rw [add_mul P, Real.exp_add, mul_assoc]
    refine pay ordConnected_Icc (right_mem_Icc.mpr h.le) hb th
      (act_smooth th.weather.smooth sol.smooth) (act_per th.weather.per sol.per) sol hz ?_
    rw [difference (h.sol.subset hs)]
    let price := Real.exp (B * (1+(b-a)))
    refine bundle (H := W*M*price*box.step s) (cdif_cd ?_)
      ((h.source hs).mono hi Subset.rfl le_rfl) ?_ ?_
    · intro v hv
      rw [← (h.sol (hv.trans hs)).eqn]
      exact act_smooth (h.weather (hv.trans hs)).smooth (sm (hv.trans hs))
    · intro t ht
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
      have ht := Finset.mem_powerset.mp ht
      have ht' := ht.trans hs
      have hr : s \ t ⊆ box.axes := Finset.sdiff_subset.trans hs
      have htn : t.card < n :=
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hne⟩)).trans_le
          (Nat.lt_succ_iff.mp hn)
      have ct := cdif_cd (sm.subset ht')
      have cr := cdif_cd (show OnCube (s \ t) (ContDiff ℝ ∞ (cshift t p)) from
        fun _ e => (h.weather.vertex (Finset.union_subset (e.trans hr) ht')).smooth)
      have d := w cr ct ((h.coeff hr ht' Finset.sdiff_disjoint).mono hi Subset.rfl le_rfl)
        (subvine hi' h ht' htn)
      refine ⟨act_smooth cr ct, d.mono le_rfl Subset.rfl ?_⟩
      rw [← box.step_mul_sdiff ht]
      unfold price
      exact le_of_eq (by ring)
    · have hl : 1 ≤ 1+(b-a) := le_add_of_nonneg_right (sub_nonneg.mpr h.le)
      have hp : 1 ≤ price := Real.one_le_exp (mul_nonneg hB (zero_le_one.trans hl))
      have h0 := box.step_nonneg s
      have he : ((s.powerset.erase s).card:ℝ) ≤ 2^n := by
        exact_mod_cast (Finset.card_erase_le ..).trans ((Finset.card_powerset s).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_succ_iff.mp hn)))
      calc
        _ ≤ price * box.step s + 2^n * (W*M*price*box.step s) :=
          add_le_add (le_mul_of_one_le_left h0 hp)
            (mul_le_mul_of_nonneg_right he (by have := zero_le_one.trans hp; positivity))
        _ = C * price * box.step s := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (absorb hC hl) h0

end

/-! ## Costs for smooth inputs -/

section
variable {box : Ultra.Box} {r : Finset ℕ} {y : Cu E}

omit [NormedSpace ℝ E] in
private theorem affine_face (hy : box.Aff 1 y) (hs : s ⊆ box.axes)
    (hr : r ⊆ box.axes) (hd : Disjoint s r) :
    (box.withAxes s).Aff 1 (cshift r y) := by
  obtain ⟨z,v,hv,he⟩ := hy
  refine ⟨z + ∑ i ∈ r, v i, v, fun _ hi => hv _ (hs hi), fun _ h => ?_⟩
  change vertex (bits ∪ r) y = _
  rw [he.vertex_eq (Finset.union_subset (h.trans hs) hr)]
  simp only [vertex, affCu, Finset.sum_union (hd.mono_left h)]
  abel

variable {S : Set E} {g : E → F} {x : E} {M : ℝ}

private theorem affine_val (ho : IsOpen S) (hv : Convex ℝ S)
    (hc : ContDiffOn ℝ ∞ g S) (hj : ∀ z ∈ S, jnorm box.dim g z ≤ M)
    (hy : box.Aff 1 y) (he : box.At (y + x ∈ S)) :
    ‖cdif box.axes (fun z => g (y+z)) x‖ ≤ M * box.step box.axes := by
  rw [cdif_apply]
  have h := (hy.add_const x).cdif_le he hv ho.uniqueDiffOn
    ((contDiffOn_infty.mp hc) box.dim)
    (fun z hz => by
      rw [iteratedFDerivWithin_of_isOpen _ ho hz]
      exact jnorm_le_iff.mp (hj z hz) _ le_rfl)
  rw [one_pow, mul_one] at h
  exact h

private theorem affine_jet (ho : IsOpen S) (hv : Convex ℝ S)
    (hc : ContDiffOn ℝ ∞ g S) (hj : ∀ z ∈ S, jnorm (box.dim+k) g z ≤ M)
    (hy : box.Aff 1 y) (he : box.At (y + x ∈ S)) :
    jnorm k (cdif box.axes (fun z => g (y+z))) x ≤ M * box.step box.axes := by
  induction k generalizing F with
  | zero =>
    rw [jnorm_zero]
    exact affine_val ho hv hc hj hy he
  | succ k ih =>
    rw [jnorm_succ']
    refine max_le (affine_val ho hv hc (fun z hz =>
      (jnorm_mono (by omega)).trans (hj z hz)) hy he) ?_
    have eq : fderiv ℝ (cdif box.axes (fun z => g (y+z))) =ᶠ[𝓝 x]
        cdif box.axes (fun z => fderiv ℝ g (y+z)) := by
      have ev : box.At (∀ᶠ z in 𝓝 x, y + z ∈ S) := fun _ e =>
        (continuous_const.add continuous_id).continuousAt.eventually (ho.mem_nhds (he e))
      filter_upwards [ev.eventually] with z hz
      rw [cdif_apply, cdif_D]
      · exact cdif_congr fun _ _ => fderiv_comp_add_left _
      · exact fun _ e => ((hc.contDiffAt (ho.mem_nhds (hz e))).comp _
          (contDiffAt_const.add contDiffAt_id)).differentiableAt (by decide)
    rw [jnorm_congr eq]
    exact ih (fun z hz => ((hc.contDiffAt (ho.mem_nhds hz)).fderiv_right
      (by decide)).contDiffWithinAt) (fun z hz => jnorm_fderiv_le.trans (hj z hz))

private theorem affine_part (L : V 4 →L[ℝ] E) (hl : ‖L‖ ≤ 1)
    (ho : IsOpen S) (hv : Convex ℝ S)
    (hc : ContDiffOn ℝ ∞ g S) (hj : ∀ z ∈ S, jnorm (box.dim+k) g z ≤ M)
    (hy : box.Aff 1 y) (he : box.At (∀ z : V 4, z 0 ∈ T → y + L z ∈ S)) :
    JB k T (cdif box.axes (fun z => g (y+L z))) (M * box.step box.axes) := by
  intro z hz
  have e : cdif box.axes (fun z => g (y+L z)) =
      (fun z => cdif box.axes (fun x => g (y+x)) (L z)) := by
    funext q; rw [cdif_apply, cdif_apply]
  have cd : ContDiffAt ℝ k (cdif box.axes (fun x => g (y+x))) (L z) :=
    cdif_lift (fun a (_ : ℝ) => ContDiffAt ℝ k a (L z)) (fun ha hb => ha.sub hb)
      (v := 0) (fun _ h =>
        ((contDiffOn_infty.mp hc k).contDiffAt (ho.mem_nhds (he h z hz))).comp (L z)
          (contDiffAt_const.add contDiffAt_id))
  rw [e]
  refine (jnorm_comp_clm L cd).trans ?_
  rw [max_eq_left hl, one_pow, one_mul]
  exact affine_jet ho hv hc hj hy (fun _ h => he h z hz)

end

/-! ## Joint regularity estimate -/

/-- Advanced solutions and joint smooth inputs on an open parameter set.
We fix the end time and allow a buffer in the input bounds. -/
structure Series (j : ℕ) (A : Set E) (b L : ℝ)
    (p : E → Op K) (f u : E → Field K) (M : ℝ) : Prop where
  open_set : IsOpen A
  len : 0 ≤ L
  weather : ∀ θ ∈ A, Weather (p θ)
  sol : ∀ θ ∈ A, Sol (p θ) (f θ) (u θ)
  zero : ∀ θ ∈ A, ∀ x : V 4, b < x 0 → u θ x = 0
  coeff : ContDiffOn ℝ ∞ (Function.uncurry p) (A ×ˢ univ)
  source : ContDiffOn ℝ ∞ (Function.uncurry f) (A ×ˢ univ)
  costs : ∀ θ ∈ A, ∀ x : V 4, x 0 ∈ Icc (b-L-1) (b+1) →
    jnorm (100000*(j+5)) (Function.uncurry p) (θ,x) ≤ M ∧
    jnorm (100000*(j+5)) (Function.uncurry f) (θ,x) ≤ 1 ∧
    M⁻¹ ≤ |(p θ x).a.det|

section
open Function ContinuousLinearMap

private def move {G : Type} (g : E → V 4 → G) (y : E × V 4) (z : V 4) :=
  uncurry g (y + inr ℝ E (V 4) z)

private theorem move_eq {G : Type} (g : E → V 4 → G) (y : E × V 4) :
    move g y = (fun z => g y.1 (z+y.2)) := by
  funext z
  change g (y.1 + 0) (y.2+z) = _
  rw [add_zero,add_comm]

private theorem fees {s j : ℕ} (h : s ≤ j+1) :
    s + (0 + 70000*(j+2)) ≤ 100000*(j+5) := by
  rw [zero_add, Nat.mul_add, Nat.mul_add]
  omega

variable {j : ℕ} {A U : Set E} {b L M B : ℝ} {p : E → Op K} {f u : E → Field K}

private theorem sheet {box : Ultra.Box} {y : Cu (E × V 4)}
    (h : Series j A b L p f u M) (ho : IsOpen U) (hv : Convex ℝ U) (hs : U ⊆ A)
    (hn : box.dim ≤ j+1) (ha : box.Aff 1 y) (hy : box.At (y.1 ∈ U ∧ |y.2 0| < 0.5)) :
    Sheet box (b-L) (b+0.5) (move p y) (move f y) (move u y)
      (0 + 70000*(j+2)) M := by
  let J := Ioo (b-L-1) (b+1)
  let D := U ×ˢ ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ) ⁻¹' J)
  let L' := inr ℝ E (V 4)
  have od : IsOpen D := ho.prod (isOpen_Ioo.preimage (continuous_apply _))
  have vd : Convex ℝ D := hv.prod ((convex_Ioo _ _).linear_preimage _)
  have sub : D ⊆ A ×ˢ univ := fun _ e => ⟨hs e.1,trivial⟩
  have ok {z} (hz : z ∈ D) := h.costs z.1 (hs hz.1) z.2 (Ioo_subset_Icc_self hz.2)
  have hl : ‖L'‖ ≤ 1 :=
    L'.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; simp [L'])
  have all : box.At (∀ z : V 4, z 0 ∈ Icc (b-L) (b+0.5) → y + L' z ∈ D) := by
    intro i e z hz
    have rng := abs_lt.mp (hy e).2
    exact ⟨show y.1 + 0 ∈ U by rw [add_zero]; exact (hy e).1,
      show y.2 0 + z 0 ∈ J from ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
  refine ⟨by linarith [h.len], ?_, fun _ e z hz => (ok (all e z hz)).2.2, ?_, ?_, ?_, ?_⟩
  · intro i e
    change Weather (move p y)
    rw [move_eq]
    exact (h.weather _ (hs (hy e).1)).translate _
  · intro i e
    change Sol (move p y) (move f y) (move u y)
    rw [move_eq, move_eq, move_eq]
    exact (h.sol _ (hs (hy e).1)).translate _
  · intro i e z hz
    rw [move_eq]
    exact h.zero _ (hs (hy e).1) _ (show b < z 0 + y.2 0 by linarith [(abs_lt.mp (hy e).2).1])
  · intro s es
    have ik : (box.withAxes s).dim ≤ j+1 := (Finset.card_le_card es).trans hn
    have w := affine_part L' hl od vd (h.source.mono sub)
      (fun z hz => (jnorm_mono (fees ik)).trans (ok hz).2.1)
      (ha.withAxes es) (all.subset es)
    rw [one_mul] at w
    exact w
  · intro s r es er ed
    have ik : (box.withAxes s).dim ≤ j+1 := (Finset.card_le_card es).trans hn
    have w := affine_part L' hl od vd (h.coeff.mono sub)
      (fun z hz => (jnorm_mono (fees ik)).trans (ok hz).1)
      (affine_face ha es er ed) ((all.shift er).subset es)
    exact w

private theorem local_ax (pay : Ticket K (j+2) 0 M B) (hB : 0 ≤ B)
    (h : Series j A b L p f u M) (ho : IsOpen U) (hv : Convex ℝ U) (hs : U ⊆ A)
    (x : V 4) (hx : x 0 ∈ Icc (b-L) b) :
    AxBound (j+1) (U ×ˢ {z : V 4 | |z 0 - x 0| < 0.5}) 1 1
      (fun _ => Real.exp (2 * B * (1+L))) (uncurry u) := by
  intro box hn _ y ha hy
  let q := inr ℝ E (V 4) x
  have ey : box.At ((y + -q).1 ∈ U ∧ |(y + -q).2 0| < 0.5) := by
    intro i e
    exact ⟨show y.1 + -0 ∈ U by rw [neg_zero, add_zero]; exact (hy e).1, (hy e).2⟩
  have w := pay le_rfl (sheet h ho hv hs hn (ha.add_const (-q)) ey) Finset.Subset.rfl
    (hn.trans_lt (Nat.lt_succ_self _)) x ⟨hx.1, by linarith [hx.2]⟩
  have g (z) : move u (z + -q) x = uncurry u z := congrArg _ (neg_add_cancel_right z q)
  rw [jnorm_zero, cdif_apply, cdif_congr (fun _ _ => g _)] at w
  refine w.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (box.step_nonneg _))
  rw [mul_comm 2 B,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [h.len]) hB

variable [TorAPI] [Ground.RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]

variable (E K) in
/-- The crude joint estimate on a series of advanced solutions. -/
theorem joint (j : ℕ) (hm : 0 < M) :
    ∃ C, 0 ≤ C ∧ ∀ {A b L} {p : E → Op K} {f u}, Series j A b L p f u M →
      ∀ θ ∈ A, ∀ x : V 4, x 0 ∈ Icc (b-L) b →
      ContDiffAt ℝ j (uncurry u) (θ,x) ∧
        jnorm j (uncurry u) (θ,x) ≤ Real.exp (C * (1+L)) := by
  obtain ⟨B,hB,pay⟩ := ticket K hm (j+2) 0
  refine ⟨2*B, by positivity, ?_⟩
  intro A b L p f u h θ hθ x hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.open_set θ hθ
  have ax := local_ax pay hB h Metric.isOpen_ball (convex_ball ..) hs x hx
  let D := Metric.ball θ r ×ˢ {z : V 4 | |z 0 - x 0| < 0.5}
  have od : IsOpen D :=
    Metric.isOpen_ball.prod
      (isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const)
  have md : (θ,x) ∈ D := ⟨Metric.mem_ball_self hr, by simp; norm_num⟩
  refine ⟨(ax.contDiffOn zero_lt_one zero_lt_one (.inl od)
    (Nat.lt_succ_self _)).contDiffAt (od.mem_nhds md), jnorm_le_iff.mpr (fun i hi => ?_)⟩
  have w := ax.deriv_le zero_lt_one zero_lt_one (.inl od) (Nat.lt_succ_of_le hi) md
  rwa [one_pow, div_one, iteratedFDerivWithin_of_isOpen _ od md] at w

end

end Cubes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.Engine
