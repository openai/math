module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoAfter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Diagonal passage and limits in launch coordinates

For the exterior iteration, recording the comparisons along the
diagonal; extracting the actual limits and jet estimates used for
alignment.

* Tests comparing to the bare lapse model through the wall.
  Need to identify the limit even for arbitrarily slowly expanding
  windows; keeping the lapse model exact allows all-time estimates
  on the model error to absorb losses.
* Separately, sharper finite-time comparisons with the filled
  background plus leading mass, away from the core by a
  mesoscopic margin.
* Exact matching jets on the wall for the canonical twist.
* Clock reversal: above comparisons were future-oriented; convert
  to past for launch.

Main result `Horizon.arrive`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Diagonal passage
-/

section
open scoped Extensions.Matrix

open Ultra Canvas Align
open Align.Map.Delay (massDiag)
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

section
variable [Request] [Design]

namespace Passage

def Jet (k : ℕ) (b : ℝ) (f : V 4 → Mat 4 4) (p : V 4) : Prop :=
  ContDiffAt ℝ k f p ∧ jnorm k f p ≤ b

section
variable [Moment]

/-- Spherical reference with lapse. -/
def model (p : V 4) : Mat 4 4 :=
  let r := rad (sp p)
  let tt := Matrix.vecMulVec Ax.dt Ax.dt
  let rr := Matrix.vecMulVec (Ax.dr p) (Ax.dr p)
  let lapse := 1 - 2 * m / r
  (-lapse) • tt + lapse⁻¹ • rr +
    (Real.sin r / r)^2 • (1 - tt - rr)

def loss (k : ℕ) : ℝ := h⁻¹ ^ (c 170 * (k+1))

def start : ℝ := 2 * h⁻¹ ^ c 180 * m

structure Tests (k : ℕ) (g f : V 4 → Mat 4 4) (μ : ℝ) : Prop where
  compare (p : V 4) : 6*m ≤ rad (sp p) → rad (sp p) ≤ Real.pi/2 →
    Jet k d ((g - model) ∘ win p) 0
  leading (p : V 4) : start ≤ rad (sp p) → rad (sp p) ≤ 0.2 → |p 0| ≤ 0.6 →
    Jet k (loss k * (m + (m / rad (sp p)) ^ 2))
      ((phys 1 g - phys 1 f - massDiag μ) ∘ win p) 0
  far (p : V 4) : 0.1 ≤ rad (sp p) → p ∈ Canvas.tube 0.6 →
    Jet k (loss k * m) (g - f) p

/-- Internal comparisons. Time increases to the future (`g` and comparison fill `f`). -/
structure Record (g f : V 4 → Mat 4 4) (μ rate spin : ℝ) (past : Twist) : Prop where
  mass : |μ-1| ≤ d
  speed : |rate - 1| ≤ M ^ (0.435 : ℝ)
  turn : |spin| ≤ M ^ (0.435 : ℝ)
  solution (p : V 4) : 6*m ≤ rad (sp p) → rad (sp p) ≤ Real.pi/2 → Solution 1 ∞ g p
  aligned : past.Aligned (rev g)
  test (k : ℕ) : k ≤ S 210 → Tests k g f μ

end

end Passage

open Wave (Trace)

class OuterFin [Scene] [Outer] [Trace] : Prop where
  record : Ev (Passage.Record Outer.g (rev Wave.Trace.fill) Outer.mass Outer.rate Outer.spin Outer.twist)

namespace Passage
open scoped DiagGate

variable [Blocks] [∀ [Track], Outer] [∀ [Track], Trace]

attribute [local instance] Outer.diag Wave.Trace.diag

@[diag_gate] theorem pass [∀ [Track], OuterFin] : DiagGate OuterFin :=
  (DiagGate.transfer OuterFin.record).mono fun p => ⟨p⟩

end Passage

end

/-!
# Clock reversal and the rotation plane
-/

sb_fix_matrix

namespace Passage

def flip : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := timeFlip
    map_add' := Matrix.mulVec_add _
    map_smul' := fun _ _ => timeFlip_smul ..
  }

def image : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun a := pull a (eta 4)
    map_add' := by simp [pull, mul_add, add_mul]
    map_smul' := by simp [pull]
  }

lemma rev_sub (f g : V 4 → Mat 4 4) : rev (f-g) = rev f - rev g :=
  funext fun _ => image.map_sub ..

def cost (k : ℕ) : ℝ := ‖image‖ * max 1 ‖flip‖ ^ k

lemma reverse {k a p g} (j : Jet k a g (timeFlip p)) :
    Jet k (cost k * a) (rev g) p := by
  have c : ContDiffAt ℝ k (fun x => g (flip x)) p := j.1.comp p flip.contDiff.contDiffAt
  refine ⟨image.contDiff.contDiffAt.comp p c, le_trans (jnorm_clm_comp image c) ?_⟩
  rw [cost, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((jnorm_comp_clm flip (y := p) j.1).trans
      (mul_le_mul_of_nonneg_left j.2 (by positivity))) (norm_nonneg _)

lemma all_rev {p : Hy (V 4)} {g : Hy (V 4 → Mat 4 4)}
    {a : Hy ℝ} {b : Budget} (j : AllJetAt b a g (timeFlip p)) :
    AllJetAt b a (rev g) p := by
  intro k
  have h : cost k * jnorm k g (timeFlip p) ≲[b] a := by
    simpa only [one_mul] using ((show cost k ≲[b] 1 from .const _).mul (j k).bound)
  exact JetAt.of_bound h ((j k).cd.mono fun c => reverse ⟨c, le_rfl⟩)

/-- Spatial plane rotation used in both wall twists. -/
def turn (z : ℝ) : Mat 3 3 := (Ax.rotM z).submatrix Fin.succ Fin.succ

lemma turn_zero : turn 0 = 1 := by
  rw [turn, Ax.rotM_zero, Matrix.submatrix_one _ (Fin.succ_injective _)]

lemma turn_smooth : ContDiff ℝ ∞ turn := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg
  · exact contDiff_const
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos
  all_goals exact contDiff_const

end Passage

/-!
# Window estimates with base loss
-/

open Passage
open Filter
open scoped Topology

namespace Horizon
open SmoothBranching.Extensions
open scoped KArith

local notation "J" => AllJetAt Budget.base

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth processing of a small input with base losses. -/
lemma fragile {f : Hy (E → F)} {g : F → G} {a : Hy ℝ} {x : Hy E}
    (j : J a f x) (small : a ≺ 1) (t : ContDiffAt ℝ ∞ g 0) :
    J a (fun y => g (f y) - g 0) x := by
  have l : ‖f x‖ ≺ 1 := (Budget.bound_base.mp j.val).trans_strict small
  have n : Near (𝓝 0) (f x) := by
    refine Metric.tendsto_nhds.mpr fun c h => ?_
    simp only [dist_zero_right]
    change Ev (‖f x‖ < c)
    price [l, h]
  have h := (j.mono (Budget.bound_base.mpr small.bound)).comp_left
    (.of_near (t.fderiv_right (by decide : _ ≤ ∞)) n)
  have m := h.bilinear (ContinuousLinearMap.compL ℝ E F G) j.fderiv
  simp only [one_mul] at m
  intro k
  refine (JetAt.of_hasFDerivAt (f := fun y => g (f y) - g 0) (m k) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · obtain ⟨_, v⟩ := (t.differentiableAt (by decide)).isBigO_sub.isBigOWith
    simp only [sub_zero] at v
    exact (.trans (Budget.base.of_at (Budget.base.const _)
      ((n.ev v.bound).mono fun i => by simpa only [abs_norm] using i)) j.val)
  · have b := (t.of_le (by decide : 1 ≤ ∞)).eventually (by decide)
    filter_upwards [(j 1).cd, n.ev (eventually_eventually_nhds.mpr b)] with _ p q
    filter_upwards [p.eventually (by decide), p.continuousAt.eventually q] with y e u
    exact ((u.differentiableAt (by decide)).hasFDerivAt.comp y
      (e.differentiableAt (by decide)).hasFDerivAt).sub_const _

end

/-! ## Window profile -/

def timeForm := Matrix.vecMulVec Ax.dt Ax.dt

def radialForm (x : V 3) := Matrix.vecMulVec (tx 0 (dir x)) (tx 0 (dir x))

lemma flat : eta 4 = 1 - (2 : ℝ) • timeForm := by
  have t : Ax.dt = tx 1 0 := ADS.ext4 rfl rfl rfl rfl
  ext i j
  simp only [eta, timeForm, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, t]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Ne.symm (Fin.succ_ne_zero _)]
  norm_num

def scale (x : V 3) := 2 / rad x

def profile (z : ℝ × V 3) :=
  scale z.2 • timeForm +
    ((1 - z.1 * scale z.2)⁻¹ * scale z.2) • radialForm z.2

lemma profile_smooth (z : ℝ × V 3) (r : rad z.2 = 1) (l : z.1 ≤ 0.2) :
    ContDiffAt ℝ ∞ profile z := by
  have o : z.2 ≠ 0 := rad_eq_zero.not.mp (r.symm ▸ one_ne_zero)
  have s := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := z)
  have f := contDiffAt_const (c:= (0:ℝ)) |>.tx ((contDiffAt_dir o).comp z s)
  have a : ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => scale y.2) z :=
    contDiffAt_const.div ((contDiffAt_rad o).comp z s) (r.symm ▸ one_ne_zero)
  have d : 1 - z.1 * scale z.2 ≠ 0 := by rw [scale, r, div_one]; karith [l]
  refine (a.smul contDiffAt_const).add ((((contDiffAt_const.sub
    (contDiffAt_fst.mul a)).inv d).mul a).smul ?_)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (contDiffAt_pi.mp f i).mul (contDiffAt_pi.mp f j)

variable [Request] [Design]

local notation "ratio" p:max => m / rad (sp p)

section
variable [Moment]

lemma separate (p : V 4) (r : rad (sp p) ≠ 0) (b : ℝ) (x : V 3)
    (l : 2 * m / rad (sp p) = b * scale x)
    (d : dir (sp p) = dir x)
    (n : 1 - b * scale x ≠ 0) :
    model p - emptyMetric p = b • profile (b, x) := by
  let e := radialForm x
  let s := (Real.sin (rad (sp p)) / rad (sp p)) ^ 2
  have form : emptyScreen p = 1 - timeForm - e := by
    simp only [emptyScreen, d, timeForm, show Ax.dt = tx 1 0 from ADS.ext4 rfl rfl rfl rfl]
    rfl
  rw [emptyMetric, form, flat, Real.sinc_of_ne_zero r, model,
    show Ax.dr p = tx 0 (dir x) from congrArg (tx 0) d, l]
  let k := 1 - b * scale x
  have a : k⁻¹ = 1 + b * (k⁻¹ * scale x) := by
    have t := mul_inv_cancel₀ n
    dsimp [k]
    karith [t]
  change (-k) • timeForm + k⁻¹ • e + s • (1 - timeForm - e) -
    (_ + (s-1) • _) = b • (scale x • timeForm + (k⁻¹ * scale x) • e)
  nth_rw 1 [a]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k]
  karith

lemma profile_eq (p : V 4) (r : 0 < rad (sp p)) (b : ratio p ≤ 0.2) :
    (model - emptyMetric) ∘ win p =ᶠ[𝓝 0]
      fun y => (ratio p) • profile (ratio p, dir (sp p) + sp y) := by
  have a : Continuous (fun y : V 4 => rad (dir (sp p) + sp y)) :=
    continuous_rad.comp (continuous_const.add continuous_sp)
  have t : 0.5 < rad (dir (sp p) + sp (0:V 4)) := by
    rw [sp_zero, add_zero, rad_dir (rad_pos_iff.mp r)]
    karith
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds t)] with y u
  have s : sp (win p y) = rad (sp p) • (dir (sp p) + sp y) := by
    rw [win, sp_add, sp_smul, smul_add, rad_smul_dir]
  have z := congrArg rad s
  rw [rad_smul, abs_of_pos r] at z
  exact separate _ (z.trans_ne (mul_pos r (by karith [u])).ne') _ _
    (by rw [scale, z, div_mul_div_comm, mul_comm 2])
    (by rw [s, dir_smul r]) (by
      refine (sub_pos.mpr ?_).ne'
      rw [scale, ←mul_div_assoc]
      exact (div_lt_one (by karith [u])).mpr (by karith [u, b]))

end

omit [Request] [Design] in
lemma at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    J 1 (fun y : E => y) 0 := .id (.const _)

variable [Scene] {p : Hy (V 4)}

lemma ppos (l : m ≺ rad (sp p)) : Ev (0 < rad (sp p)) :=
  l.nz.mono (fun y => lt_of_le_of_ne (rad_nonneg _) y.symm)

lemma lapse (l : m ≺ rad (sp p)) :
    J (ratio p) ((model - emptyMetric) ∘ win p) 0 := by
  have g := ppos l
  have r := g.mono (fun h => rad_dir (rad_pos_iff.mp h))
  have b : ratio p ≺ 1 := by price [l]
  have e : Ev (ratio p ∈ Set.Icc (0:ℝ) 0.2) := Ev.and (by price [g]) (by price [b])
  have i : J 1 (fun y : V 4 => (ratio p, dir (sp p) + sp y)) 0 := by
    refine (AllJetAt.const ?_).prodMk ((AllJetAt.const ?_).add (at_zero.map (spCLM _)))
    · simp only [Real.norm_eq_abs]
      exact Budget.bound_base.mpr b.bound.abs
    · exact Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (r.mono fun y => (norm_le_rad _).trans_eq y)
  have j := i.comp_left (AllJetAt.of_compact (f:=profile)
    ((isCompact_Icc (a:=(0:ℝ)) (b:=0.2)).prod (isCompact_rad_eq 1))
    (fun z h => profile_smooth z h.2 h.1.2)
    (by simp only [sp_zero, add_zero];exact e.and r))
  have s := j.const_smul (c := ratio p) .rfl
  simp only [mul_one] at s
  exact s.congr ((g.and e).mono fun y => profile_eq _ y.1 y.2.2)

/-! ## Reading off the limits -/

omit [Scene] [Design] [Request] in
lemma macro_limit (l : 1 ≲ rad (sp p))
    {f : Hy (V 4 → Mat 4 4)} {a : Hy ℝ} (z : J a (f ∘ win p) 0) :
    J a f p := by
  have i : J 1 (fun y => y - p) p := by
    have u := AllJetAt.comp_add_left (x := p) (-p) (at_zero.congr_point
      (.of_forall (neg_add_cancel p).symm))
    simpa only [neg_add_eq_sub] using u
  have h := i.const_smul (c := (rad (sp p))⁻¹)
    (show (rad (sp p))⁻¹ ≲[Budget.base] 1 by price [l])
  simp only [one_mul] at h
  refine (h.comp_left (z.congr_point (.of_forall (by simp)))).congr ?_
  have n : Ev (rad (sp p) ≠ 0) := by price [l]
  filter_upwards [n] with _ r
  exact Eventually.of_forall (fun y => by simp [win, smul_inv_smul₀ r])

omit [Scene] [Design] [Request] in
lemma space :
    J (rad (sp p)) (fun y => tx 0 (sp (win p y))) 0 := by
  simp only [win, sp_add, sp_smul]
  have h := (at_zero.map (spCLM 3)).const_smul (c := rad (sp p)) .rfl
  simp only [mul_one] at h
  have a : ‖sp p‖ ≲[Budget.base] rad (sp p) :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))
  exact (AllJetAt.zero.prodMk ((AllJetAt.const a).add h)).map
    (txCLE 3).toContinuousLinearMap

def conform (p : V 4) := (factor 1 p ^ 2)⁻¹

omit [Scene] [Design] [Request] in
lemma ann_limit [Canvas.API] [EmptyAPI] (l : rad (sp p) ≺ 1)
    {g : Hy (V 4 → Mat 4 4)} {a : Hy ℝ} (small : a ≺ 1)
    (z : J a ((g - emptyMetric) ∘ win p) 0) :
    ∃ A : Hy ℝ, A ≺ 1 ∧ J A (fun y => phys 1 g (win p y) - eta 4) 0 := by
  have c : ContDiffAt ℝ ∞ conform 0 :=
    (((Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)).pow 2).contDiffAt).inv
      (by simp [factor])
  have u := (fragile space l c).mono (Budget.bound_base.mpr l.bound)
  have w := u.add (AllJetAt.const (c:=conform 0) (.const _))
  simp only [sub_add_cancel] at w
  have m := w.smul z
  simp only [one_mul] at m
  have e := fragile (g := fun y => conform y • emptyMetric y) space l (c.smul EmptyAPI.smooth.contDiffAt)
  have eq : conform 0 = 1 := by simp [conform, factor]
  simp only [emptyMetric_zero, eq, one_smul] at e
  let A : Hy ℝ := |a| + rad (sp p)
  have r : Ev (0 ≤ rad (sp p)) := .of_forall (rad_nonneg _)
  have r' : rad (sp p) ≲[Budget.base] A := by dsimp [A]; price [r]
  have s : a ≲[Budget.base] A := by dsimp [A]; price [r]
  refine ⟨A, by dsimp [A]; price [l, small], ((m.mono s).add (e.mono r')).congr
    (.of_forall (Eventually.of_forall fun _ => ?_))⟩
  simp only [phys, conform, factor, sp_tx, Function.comp_apply, Pi.sub_apply,
    emptyMetric_eq_of_sp (sp_tx ..), ← add_sub_assoc, ← smul_add, sub_add_cancel]

end Horizon

/-!
# Limits, reversal and launch
-/

namespace Horizon

local notation "J" => AllJetAt Budget.base

/-- Reversal of an estimate in a window. -/
lemma win_rev {f : Hy (V 4 → Mat 4 4)} {p : Hy (V 4)} {a : Hy ℝ} {b : Budget}
    (z : AllJetAt b a (f ∘ win (timeFlip p)) 0) :
    AllJetAt b a (rev f ∘ win p) 0 := by
  refine (all_rev (z.congr_point (.of_forall timeFlip_zero.symm))).congr
    (.of_forall (Eventually.of_forall fun _ => ?_))
  simp only [Function.comp_apply, rev, win, sp_timeFlip]
  simp only [timeFlip, Matrix.mulVec_add,
    Matrix.mulVec_smul]

open Launch (bh)
open Wave (Trace)

variable [Request] [Design]

lemma reverse_mass [Moment] (μ) : rev (massDiag μ) = massDiag μ := by
  funext p
  rw [rev, massDiag, massDiag]
  simp only [Align.Map.Delay.dr, Align.Map.Delay.ds, sp_timeFlip, pull,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  simp only [eta, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.vecMulVec_apply]
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

variable [Scene]

lemma covered (k : ℕ) : h⁻¹ ^ k ≲[bh] 1 := by
  refine Budget.bound_one _ |>.mpr ⟨k, .const _, .of_forall ?_⟩
  intro
  rw [Real.rpow_natCast, abs_pow, abs_of_pos (inv_pos.mpr h_pos)]
  exact pow_le_pow_left₀ (inv_pos.mpr h_pos).le (le_max_right _ _) _

lemma fee (k : ℕ) : loss k ≲[bh] 1 := covered _

variable {p : Hy (V 4)}

lemma start_ok (l : m ≺[bh] rad (sp p)) : Ev (start ≤ rad (sp p)) := by
  have o : Ev (0 ≤ rad (sp p)) := .of_forall (rad_nonneg _)
  unfold start
  price [l, o, covered (c 180)]

lemma small (l : m ≺ rad (sp p)) : Ev (6*m ≤ rad (sp p)) := by
  price [l, ppos l]

variable [Outer] [Trace] [OuterFin]

local notation "g" => Outer.g
local notation "f" => Wave.Trace.fill
local notation "μ" => Outer.mass

lemma solution [Canvas.API] (l : m ≺ rad (sp p)) (u : Ev (rad (sp p) ≤ Real.pi/2)) :
    Ev (Solution 1 ∞ (rev g) p) := by
  filter_upwards [OuterFin.record, small l, u] with _ a b c
  exact Canvas.API.solution_rev (a.solution _ (by simpa) (by simpa))

/-! ## The all-time marking (small twist on the finite slab) -/

local notation "err" => (M ^ (0.435 : ℝ))

lemma twist {x : Hy ℝ} (e : Ev (|x| ≤ 0.65)) :
    J err (Outer.twist.clock - id) x ∧ J err (fun y => Outer.twist.rot y - 1) x := by
  have i : J 1 (fun y => y) x := .id (by simp only [Real.norm_eq_abs]; price [e])
  constructor
  · have a := OuterFin.record.mono (fun t => t.speed)
    have j := i.const_smul (show Outer.rate-1 ≲[Budget.base] err by price [a])
    simp only [mul_one, smul_eq_mul, sub_mul, one_mul] at j
    exact j
  · have a := OuterFin.record.mono (fun t => t.turn)
    have j := i.const_smul (show Outer.spin ≲[Budget.base] err by price [a])
    simp only [mul_one, smul_eq_mul] at j
    have w := fragile j.neg (by price []) turn_smooth.contDiffAt
    simp only [turn_zero] at w
    exact w

lemma mass : μ - 1 ≺ 1 := by
  price [OuterFin.record.mono (fun t => t.mass)]

/-! ## Sparse-scale limits -/

variable [Sparse]

lemma tests (k : ℕ) : Ev (Tests k g (rev f) μ) := by
  have h : Ev (k ≤ S 210) := Sparse.infinite (by decide) (by decide) k
  filter_upwards [OuterFin.record, h] with _ e l
  exact e.test k l

lemma compare (l : m ≺ rad (sp p)) (u : Ev (rad (sp p) ≤ Real.pi/2)) :
    ∃ a : Hy ℝ, a ≺ 1 ∧ J a ((g - emptyMetric) ∘ win p) 0 := by
  have i : J d ((g - model) ∘ win p) 0 := by
    intro k
    apply JetAt.of_bound .rfl
    filter_upwards [tests k, small l, u] with _ e b c
    exact e.compare _ b c
  have o := ppos l
  refine ⟨d + m/rad (sp p), by price [l], ((i.mono ?_).add ((lapse l).mono ?_)).congr ?_⟩
  · price [o]
  · price [o]
  · exact .of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma past [EmptyAPI] (l : m ≺ rad (sp p)) (u : Ev (rad (sp p) ≤ Real.pi/2)) :
    ∃ a : Hy ℝ, a ≺ 1 ∧ J a ((rev g - emptyMetric) ∘ win p) 0 := by
  obtain ⟨a, v, j⟩ := compare (p:=timeFlip p) (by simpa) (by simpa)
  exact ⟨a, v, by simpa only [rev_sub, EmptyAPI.rev_emptyMetric] using win_rev j⟩

lemma limits [Canvas.API] [EmptyAPI] : Align.Map.Delay.FarWorld (rev g) where
  solution := solution
  macro_limit l u :=
    let ⟨a, v, j⟩ := past (by price [l]) u
    ⟨a, v, macro_limit l j⟩
  ann_limit l u :=
    let ⟨_, v, j⟩ := past l (by price [u, Real.pi_pos])
    ann_limit u v j

/-! ## Two-term comparison on the slab -/

local notation "lead" => (m + (m / rad (sp p)) ^ 2)

lemma leading (l : m ≺[bh] rad (sp p)) (u : Ev (rad (sp p) ≤ 0.2 ∧ |p 0| ≤ 0.6)) :
    AllJetAt bh lead
      ((phys 1 (rev g) - phys 1 f - massDiag μ) ∘ win p) 0 := by
  have j : AllJetAt bh lead
      ((phys 1 g - phys 1 (rev f) - massDiag μ) ∘ win (timeFlip p)) 0 := by
    intro k
    apply JetAt.of_bound (show loss k * lead ≲[bh] lead by price [fee k])
    filter_upwards [tests k, start_ok l, u] with _ e a b
    have t := e.leading (timeFlip p)
    simp only [sp_timeFlip, timeFlip_coord, abs_neg] at t
    exact t a b.1 b.2
  simpa only [rev_sub, phys_rev, rev_rev, reverse_mass] using win_rev j

lemma far (u : Ev (p ∈ Canvas.tube 0.6 ∧ 0.1 ≤ rad (sp p))) :
    AllJetAt bh m (rev g - f) p := by
  have j : AllJetAt bh m (g - rev f) (timeFlip p) := by
    intro k
    apply JetAt.of_bound (show loss k * m ≲[bh] m by price [fee k])
    filter_upwards [tests k, u] with _ e a
    exact e.far _ (by simpa using a.2)
      ⟨by simpa using a.1.1, by simpa using a.1.2⟩
  simpa only [rev_sub, rev_rev] using all_rev j

/-- Arrival at the exterior alignment problem, after diagonalization. -/
theorem arrive [Canvas.API] [EmptyAPI] [Wave.Puffer] [Wave.TraceAPI] :
    OuterAfterAPI where
  delay := {
    toFarWorld := limits
    mass := mass
    fill_close := Wave.TraceAPI.fill_close
    fill_center := Wave.TraceAPI.fill_center
    leading u l := leading l u
    far := far }
  aligned := OuterFin.record.mono fun t => t.aligned
  twist_close := twist

end Horizon

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Horizon.arrive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
