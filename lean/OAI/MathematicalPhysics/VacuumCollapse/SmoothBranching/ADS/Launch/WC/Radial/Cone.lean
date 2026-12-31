module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Conic march: linear solution operator

The operator T solves the principal equations, with inputs supported
in an open annulus. This implements the annular error-transfer step
of [ADS]; the nonlinear application is in
`Radial.Solve`. Main results here:

* `Cool.solve`: w² L(T f) = f on the annulus.
* `system_gain`: in weighted jet norms of high decay order, the
  combinations B f needed for all lower terms have **small** cost
  relative to f. No derivative loss.
* `propagate`: hyperreal bookkeeping turning such a gain into
  uniform estimates on iterates.

Construction via a supported kernel (cf. Zd1 for the same ray
principle). After geometry and weight bookkeeping, we show integral
identities for a general kernel. Applying these and specializing the
directional support gives a potential solving double divergence,
then also the vector solution by symmetry/commutation.

## Annulus

We work on `0 < d < 0.7`, where d is distance from the center (resp.
from the outer boundary at radius π/2, for the wall). This lies in D and
contains the goal region. Marching direction q is the outward (resp.
inward) unit radial. Advancing for time t ∈ [0,1] near that direction,
if both ends are in this annulus, gains t/2 in d and is impossible
at t=1. The conic kernel will be supported accordingly.

In units d the known fields d, w, q have bounded jets with respective
prices d, d, 1. We also set up cutoffs ρ supported inside the open
annulus, eventually one on the goal region, with uniformly bounded
scaled jets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open Constraint _root_.Filter Side Ultra
open _root_.Set hiding center
open scoped _root_.ContDiff Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Normed

abbrev X := V 3
abbrev I := Fin 3

def d : Side → X → ℝ
  | center => rad
  | wall => fun x => π / 2 - rad x

def q : Side → X → X
  | center => dir
  | wall => fun x => -dir x

theorem w_wall (x) : wall.w x = Real.sin (d wall x) :=
  (Real.sin_pi_div_two_sub _).symm

def Pt (s : Side) (x : X) : Prop := d s x ∈ Ioo 0 0.7

variable {s : Side}

section
variable {x y : X}

theorem cont_d (s) : Continuous (d s) := by
  cases s
  · exact continuous_rad
  · exact continuous_const.sub continuous_rad

theorem cont_w (s) : Continuous (w s) := by
  cases s
  · exact continuous_rad
  · exact Real.continuous_cos.comp continuous_rad

theorem d_goal (hx : x ∈ s.goal) : d s x ∈ Ioo 0 0.68 := by
  cases s with
  | center => exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  | wall =>
    have h : 0.9 < rad x := hx.1
    exact ⟨sub_pos.mpr hx.2, by rw [d]; linarith [Real.pi_lt_d2]⟩

theorem pt_goal (hx : x ∈ s.goal) : Pt s x :=
  ⟨(d_goal hx).1, (d_goal hx).2.trans (by norm_num)⟩

theorem in_D (hx : d s x ∈ Icc 0 0.7) : x ∈ s.D := by
  cases s with
  | center => exact hx.2
  | wall =>
    rw [d] at hx
    exact ⟨by linarith [Real.pi_gt_three, hx.2], sub_nonneg.mp hx.1⟩

theorem wall_nz (hx : x ∈ wall.D) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)

theorem cd_d (s) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (d s) x := by
  cases s
  · exact contDiffAt_rad hx
  · exact contDiffAt_const.sub (contDiffAt_rad hx)

theorem cd_w (s) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (w s) x := by
  cases s
  · exact contDiffAt_rad hx
  · exact (contDiffAt_rad hx).cos

theorem cd_q (s) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (q s) x := by
  cases s
  · exact contDiffAt_dir hx
  · exact (contDiffAt_dir hx).neg

namespace Pt

theorem nb (hx : Pt s x) : ∀ᶠ z in 𝓝 x, Pt s z :=
  (cont_d s).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)

theorem pos (hx : Pt s x) : 0 < d s x := hx.1

theorem le (hx : Pt s x) : d s x ≤ 1 := hx.2.le.trans (by norm_num)

theorem mem (hx : Pt s x) : x ∈ s.D := in_D ⟨hx.1.le, hx.2.le⟩

theorem nz (hx : Pt s x) : x ≠ 0 := by
  cases s
  · exact rad_pos_iff.mp hx.1
  · exact wall_nz hx.mem

theorem d_le_pi (hx : Pt s x) : d s x ≤ π / 2 :=
  hx.le.trans (by linarith [Real.pi_gt_three])

theorem w_le (hx : Pt s x) : s.w x ≤ d s x := by
  cases s
  · exact le_rfl
  · rw [w_wall]
    exact Real.sin_le hx.pos.le

theorem w_lb (hx : Pt s x) : d s x / 2 ≤ s.w x := by
  cases s
  · exact half_le_self hx.pos.le
  · rw [w_wall, div_eq_inv_mul]
    have h : (2:ℝ)⁻¹ ≤ 2 / π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    exact (mul_le_mul_of_nonneg_right h hx.pos.le).trans (Real.mul_le_sin hx.pos.le hx.d_le_pi)

theorem w_pos (hx : Pt s x) : 0 < s.w x := (half_pos hx.pos).trans_le hx.w_lb

theorem w_mono (hx : Pt s x) (hy : Pt s y) (h : d s x ≤ d s y) : s.w x ≤ s.w y := by
  cases s
  · exact h
  · rw [w_wall, w_wall]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr (by positivity)).trans hx.pos.le) hy.d_le_pi h

theorem q_rad (hx : Pt s x) : rad (q s x) = 1 := by
  cases s
  · exact rad_dir hx.nz
  · exact (rad_neg _).trans (rad_dir hx.nz)

theorem q_le (hx : Pt s x) : ‖q s x‖ ≤ 1 := (norm_le_rad _).trans_eq hx.q_rad

/-- Progress along supported rays, whenever the two endpoints are in
the annulus. We don't need the middle points to stay there. -/
theorem march (hy : Pt s y) (hx : Pt s x) {t : ℝ} {e : X} (ht : t ∈ Icc 0 1)
    (he : ‖e - q s y‖ ≤ 0.01) (h : y + t • e = x) :
    t < 1 ∧ d s y ≤ d s x - t / 2 := by
  have hsmall : rad (e - q s y) ≤ 0.02 := by
    have hs : √(3 : ℕ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    exact (rad_le _).trans ((mul_le_mul hs he (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hrad : |rad x - rad (y + t • q s y)| ≤ t * 0.02 := by
    refine (abs_rad_sub_rad_le ..).trans ?_
    rw [← h, add_sub_add_left_eq_sub, ← smul_sub, rad_smul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hsmall ht.1
  suffices d s y + t * 0.98 ≤ d s x by
    constructor
    · linarith only [this, hy.1, hx.2]
    · linarith only [this, ht.1]
  cases s with
  | center =>
    have hc : y + t • q center y = (rad y + t) • dir y := by
      rw [q, add_smul, rad_smul_dir]
    rw [hc, rad_smul, abs_of_nonneg (add_nonneg (rad_nonneg _) ht.1), rad_dir hy.nz, mul_one]
      at hrad
    rw [d]
    linarith only [(abs_le.mp hrad).1]
  | wall =>
    have hc : y + t • q wall y = (rad y - t) • dir y := by
      rw [q, sub_smul, rad_smul_dir, smul_neg, sub_eq_add_neg]
    rw [hc, rad_smul, rad_dir hy.nz, mul_one] at hrad
    have hl := (abs_le.mp hrad).2
    rcases le_total t (rad y) with ht'|ht'
    · rw [abs_of_nonneg (sub_nonneg.mpr ht')] at hl
      simp only [d]
      linarith only [hl]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht')] at hl
      linarith only [hl, hx.mem.1, hy.mem.1, ht.2]

private theorem back (hx : Pt s x) {r : ℝ} (hr : r ∈ Icc 0 (d s x)) :
    d s (x - r • q s x) = d s x - r := by
  cases s with
  | center =>
    have h : x - r • q center x = (rad x - r) • dir x := by
      rw [q, sub_smul, rad_smul_dir]
    rw [h, d, rad_smul, rad_dir hx.nz, mul_one]
    exact abs_of_nonneg (sub_nonneg.mpr hr.2)
  | wall =>
    have h : x - r • q wall x = (rad x + r) • dir x := by
      rw [q, smul_neg, sub_neg_eq_add, add_smul, rad_smul_dir]
    rw [h]
    simp only [d, rad_smul, rad_dir hx.nz, mul_one,
      abs_of_nonneg (add_nonneg (rad_nonneg _) hr.1), sub_add_eq_sub_sub]

theorem vertex (hx : Pt s x) :
    ∃ y, s.w y = 0 ∧ segment ℝ y x ⊆ s.D ∧ ‖x - y‖ ≤ d s x := by
  refine ⟨x - d s x • q s x, ?_, ?_, ?_⟩
  · have h := (hx.back ⟨hx.pos.le, le_rfl⟩).trans (sub_self _)
    cases s
    · exact h
    · rw [w_wall, h, Real.sin_zero]
  · rw [segment_symm, segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have hr : t * d s x ∈ Icc 0 (d s x) :=
      ⟨mul_nonneg ht.1 hx.pos.le, mul_le_of_le_one_left hx.pos.le ht.2⟩
    apply in_D
    dsimp only
    rw [sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul, ← sub_eq_add_neg, hx.back hr]
    exact ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1).trans hx.2.le⟩
  · rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hx.pos.le]
    exact mul_le_of_le_one_right hx.pos.le hx.q_le

end Pt
end

/-! ## Cutoff and support -/

def low (r : ℝ) := Real.smoothTransition (r - 1)
def high (r : ℝ) := Real.smoothTransition (69 - 100 * r)
def ρ (s : Side) (m : ℕ) (x : X) := low (m * d s x) * high (d s x)

theorem cd_low : ContDiff ℝ ∞ low :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cd_high : ContDiff ℝ ∞ high :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem low_one {r : ℝ} (h : 2 < r) : low r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section
variable {x : X}

theorem ρ_goal (hx : x ∈ s.goal) :
    ∀ᶠ m in atTop, ρ s m =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨hd, hd'⟩ := d_goal hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / d s x)
  refine (eventually_ge_atTop N).mono fun m hm => ?_
  have h : 2 < m * d s x := (div_lt_iff₀ hd).mp (hN.trans_le (by exact_mod_cast hm))
  have h₁ := ((continuous_const (y := (m : ℝ))).mul (cont_d s)).continuousAt.eventually
    (lt_mem_nhds h)
  have h₂ := (cont_d s).continuousAt.eventually (gt_mem_nhds hd')
  filter_upwards [h₁, h₂] with y h₁ h₂
  change 2 < m * d s y at h₁
  rw [ρ, low_one h₁, one_mul]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cd_ρ (hx : Pt s x) (m) : ContDiffAt ℝ ∞ (ρ s m) x :=
  (cd_low.contDiffAt.comp x (contDiffAt_const.mul (cd_d _ hx.nz))).mul
    (cd_high.contDiffAt.comp x (cd_d _ hx.nz))

theorem ρ_off (hx : ¬Pt s x) (m) : ρ s m =ᶠ[𝓝 x] 0 := by
  rcases le_or_gt (d s x) 0 with h|h
  · have hm : m * d s x < 1 := (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans_lt zero_lt_one
    have hct : Continuous (fun y => m * d s y) := continuous_const.mul (cont_d s)
    filter_upwards [hct.continuousAt.eventually (gt_mem_nhds hm)] with y hy
    rw [ρ, low, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le), zero_mul]
    rfl
  · have h' : 0.69 < d s x :=
      lt_of_lt_of_le (by norm_num : (0.69:ℝ) < 0.7) (le_of_not_gt fun h' => hx ⟨h, h'⟩)
    filter_upwards [(cont_d s).continuousAt.eventually (lt_mem_nhds h')] with y hy
    have he : high (d s y) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [ρ, he, mul_zero]
    rfl
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth input supported away from the edges of the annulus. -/
structure Cool (s : Side) (f : X → E) : Prop where
  cd : ContDiff ℝ ∞ f
  off {x} : ¬Pt s x → f =ᶠ[𝓝 x] 0

def mask (s : Side) (m : ℕ) (f : X → E) (x) := ρ s m x • f x

theorem mask_goal {x : X} (hx : x ∈ s.goal) :
    ∀ᶠ m in atTop, ∀ f : X → E, mask s m f =ᶠ[𝓝 x] f :=
  (ρ_goal hx).mono fun _ hm _ => hm.mono fun _ hy => by rw [mask, hy, one_smul]

theorem mask_sub (s) (m) (f g : X → E) : mask s m (f - g) = mask s m f - mask s m g := by
  funext x
  exact smul_sub ..

namespace Cool

variable {f g : X → E}

theorem zero : Cool s (0 : X → E) := ⟨contDiff_const, fun _ => .rfl⟩

theorem sub (hf : Cool s f) (hg : Cool s g) : Cool s (f - g) :=
  ⟨hf.cd.sub hg.cd, fun hx =>
    ((hf.off hx).sub (hg.off hx)).trans (.of_eq (sub_self 0))⟩

theorem map (hf : Cool s f) (L : E →L[ℝ] F) : Cool s (fun x => L (f x)) :=
  ⟨L.contDiff.comp hf.cd, fun hx => (hf.off hx).mono fun _ hy => (congrArg L hy).trans (map_zero L)⟩

theorem of_mask (m) (hf : ∀ x, Pt s x → ContDiffAt ℝ ∞ f x) : Cool s (mask s m f) := by
  have off x (hx : ¬Pt s x) : mask s m f =ᶠ[𝓝 x] 0 := by
    filter_upwards [ρ_off hx m] with y hy
    rw [mask, hy, Pi.zero_apply, zero_smul, Pi.zero_apply]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun hx => off _ hx⟩
  by_cases hx : Pt s x
  · exact (cd_ρ hx m).smul (hf x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (off x hx)

end Cool

/-! ## Rescaled jets -/

abbrev J (k : ℕ) (A : Hy ℝ) (f : Hy (X → E)) := JetAt .base k A f 0

variable {k : ℕ} {A : Hy ℝ}

namespace J

variable {f : Hy (X → E)}

theorem jid : J k 1 (fun z => z) :=
  .of_compact (isCompact_singleton (x := 0)) (fun _ _ => contDiffAt_id)
    (.of_forall (mem_singleton _))

theorem smul_free {u : Hy (X → ℝ)} (hu : J k 1 u) (hf : J k A f) : J k A (fun z => u z • f z) :=
  (hu.smul hf (.const _)).mono (.of_ev_eq (.of_forall (one_mul _)))

theorem pay (c : Hy ℝ) (hf : J k 1 f) : J k c (fun z => c • f z) :=
  (hf.const_smul (.refl c)).mono (.of_ev_eq (.of_forall (mul_one _)))

theorem std_on (hf : J k 1 f) {g : E → F} {K : Set E} (hK : IsCompact K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) (hy : Ev (f 0 ∈ K)) :
    J k 1 (fun z => g (f z)) :=
  hf.comp_left (.of_compact hK (fun y hy => (hg y hy).of_le fin_le) hy) (.const _)

theorem std [FiniteDimensional ℝ E] (hf : J k 1 f) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    J k 1 (fun z => g (f z)) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hf.val)
  exact hf.std_on (isCompact_closedBall 0 C) (fun _ _ => hg.contDiffAt)
    (hC.mono fun h => mem_closedBall_zero_iff.mpr ((le_abs_self _).trans h))

end J

def tile (s : Side) (x : X) (z : X) := x + d s x • z

def roll (s : Side) (x : X) (f : X → E) := fun z => f (tile s x z)

@[simp] theorem tile0 (s) (x) : tile s x 0 = x := by simp [tile]

theorem cd_tile (s) (x) : ContDiff ℝ ∞ (tile s x) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem tends_tile (s) (x) : Tendsto (tile s x) (𝓝 0) (𝓝 x) := by
  simpa only [ContinuousAt, tile0] using (cd_tile s x).continuous.continuousAt (x := 0)

abbrev Spot (s : Side) (x : Hy X) := Ev (Pt s x)

namespace Spot

variable {x : Hy X}

theorem mem (hx : Spot s x) : Ev (x ∈ s.D) := hx.mono Pt.mem

theorem small (hx : Spot s x) : d s x ≲[Budget.base] 1 :=
  .of_le (hx.mono fun h => h.pos.le) (hx.mono Pt.le)

theorem jx (hx : Spot s x) : J k 1 (fun _ => x) := by
  obtain ⟨C, hC⟩ := s.compact.bddAbove_image continuous_norm.continuousOn
  exact .const (.trans (.of_le (.of_forall (norm_nonneg _)) (hx.mem.mono fun hy =>
    hC ⟨_, hy, rfl⟩)) (.const C))

theorem jt (hx : Spot s x) : J k 1 (tile s x) :=
  hx.jx.add ((J.jid.pay _).mono hx.small)

theorem rolled (hx : Spot s x) {f : Hy (X → E)} (hf : JetAt .base k A f x) :
    J k A (roll s x f) :=
  hx.jt.comp_left (hf.congr_point (.of_forall (tile0 ..).symm)) (.const _)

/-- A field with small value but only limited derivatives. -/
private theorem rolled_small (hx : Spot s x) [CompleteSpace E] {f : Hy (X → E)}
    (hf : JetAt .base (k + 1) 1 f x) (hv : ‖f x‖ ≲[Budget.base] d s x) :
    J k (d s x) (roll s x f) := by
  have hd : J k (d s x) (fun z => tile s x z - x) :=
    (J.jid.pay _).congr (.of_forall (.of_forall fun _ => add_sub_cancel_left ..))
  have hd' := hd.comp_sub (h := f) (B := 1) hx.jt hx.jx (fun y hy =>
    hf.congr_point (hy.mono fun hy => by
      rw [tile0, segment_same] at hy
      exact (mem_singleton_iff.mp hy).symm)) (.const _)
  exact ((hd'.mono (.of_ev_eq (.of_forall (one_mul _)))).add (.const hv)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

private theorem wall_regular (hx : Spot wall x) {f : X → E}
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ f y) : JetAt .base k 1 f x :=
  .of_compact wall.compact (fun y hy => (hf y (wall_nz hy)).of_le fin_le) hx.mem

private theorem center_version (hx : Spot center x) {f : X → E}
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ f y) : J k 1 (fun z => f (dir x + z)) := by
  have hi : J k 1 (fun z => dir x + z) :=
    JetAt.add (.const (.of_le (.of_forall (norm_nonneg _)) (hx.mono Pt.q_le))) J.jid
  refine hi.std_on (isCompact_rad_eq 1) (fun y hy =>
    hf y (rad_pos_iff.mp (zero_lt_one.trans_eq (Eq.symm hy)))) (hx.mono fun hy => ?_)
  rw [add_zero]
  exact rad_dir hy.nz

private theorem tile_center (x z) : tile center x z = rad x • (dir x + z) := by
  rw [smul_add, rad_smul_dir]
  rfl

theorem jq (hx : Spot s x) : J k 1 (roll s x (q s)) := by
  cases s with
  | wall => exact hx.rolled (hx.wall_regular fun _ => cd_q _)
  | center =>
    refine (hx.center_version (f := dir) fun _ => contDiffAt_dir).congr
      (hx.mono fun hy => .of_forall fun z => ?_)
    rw [roll, tile_center]
    exact dir_smul hy.pos _

theorem jd (hx : Spot s x) : J k (d s x) (roll s x (d s)) := by
  cases s with
  | wall => exact hx.rolled_small (hx.wall_regular fun _ => cd_d _) (.abs .rfl)
  | center =>
    refine ((hx.center_version (f := rad) fun _ => contDiffAt_rad).pay (rad x)).congr
      (hx.mono fun hy => .of_forall fun z => ?_)
    have hp : 0 < rad x := hy.pos
    rw [roll, tile_center, d, rad_smul, abs_of_pos hp]
    rfl

theorem jw (hx : Spot s x) : J k (d s x) (roll s x s.w) := by
  cases s with
  | wall =>
    exact hx.rolled_small (hx.wall_regular fun _ => cd_w _)
      (.abs (.of_le (hx.mono fun h => h.w_pos.le) (hx.mono Pt.w_le)))
  | center => exact hx.jd

theorem jwinv (hx : Spot s x) :
    J k (d s x)⁻¹ (roll s x (fun y => (s.w y)⁻¹)) := by
  have hp : J k 1 (fun z => (d s x)⁻¹ * w s (tile s x z)) :=
    ((hx.jw (k := k)).const_smul (.refl (d s x)⁻¹)).mono
      (.of_ev_eq (hx.mono fun h => inv_mul_cancel₀ h.pos.ne'))
  have hv : Ev ((d s x)⁻¹ * w s (tile s x 0) ∈ Icc (1/2) 1) :=
    hx.mono fun h => by
      rw [tile0, inv_mul_eq_div]
      exact ⟨(le_div_iff₀ h.pos).mpr (by rw [one_div, inv_mul_eq_div]; exact h.w_lb),
        (div_le_one h.pos).mpr h.w_le⟩
  have hi := hp.std_on (g := fun y => y⁻¹) isCompact_Icc
    (fun _ hy => contDiffAt_id.inv (lt_of_lt_of_le (by norm_num) hy.1).ne') hv
  refine (hi.pay (d s x)⁻¹).congr (hx.mono fun h => .of_forall fun z => ?_)
  dsimp only
  rw [roll, smul_eq_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ h.pos.ne']

theorem jρ (hx : Spot s x) (m : Hy ℕ) : J k 1 (roll s x (ρ s m)) := by
  have jd' : J k 1 (roll s x (d s)) := hx.jd.mono hx.small
  suffices h : J k 1 (fun z => low (m * d s (tile s x z))) from
    h.smul_free (jd'.std cd_high)
  by_cases hm : Ev (m * d s x ≤ 2)
  · have hb : m * d s x ≲[Budget.base] 1 :=
      .trans (.of_le (hx.mono fun h => mul_nonneg (by positivity) h.pos.le) hm) (.const _)
    have hi : J k 1 (fun z => m * d s (tile s x z)) :=
      (hx.jd.const_smul .rfl).mono hb
    exact hi.std cd_low
  refine (JetAt.const (c := 1) (.const _)).congr ?_
  refine (ev_not.mpr hm).mono fun hm => ?_
  have hc : Continuous (fun y => m * d s y) := continuous_const.mul (cont_d _)
  exact ((tends_tile ..).eventually (hc.continuousAt.eventually
    (lt_mem_nhds (lt_of_not_ge hm)))).mono fun _ hy => low_one hy

end Spot

/-! ## Paying with powers of d -/

theorem J.stretch {f : Hy (X → E)} (hf : J k A f) {r : Hy ℝ} (hr : Ev (1 ≤ r)) :
    J k (r^k * A) (fun z => f (r • z)) := by
  refine .of_bound (Budget.Bound.mul (.refl _) hf.bound) ?_
  filter_upwards [hf.cd, hr] with i hc hr
  let L := r • ContinuousLinearMap.id ℝ X
  have hc' : ContDiffAt ℝ k f (L 0) := by rwa [map_zero]
  refine ⟨hc'.comp 0 L.contDiff.contDiffAt, (jnorm_comp_clm L hc').trans ?_⟩
  have hn : ‖L‖ = r := by
    simp [L, norm_smul, abs_of_nonneg (zero_le_one.trans hr)]
  rw [map_zero, hn, max_eq_right hr]

/-- `k` scaled jets on the open annulus, with price a constant times A d^p.
Even for unbounded p, the implicit constant must be standard. -/
def Paid (s : Side) (k : ℕ) (p : Hy ℕ) (A : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, Spot s x → J k (A * d s x ^ p) (roll s x f)

def Fast (s : Side) (k : ℕ) (A : Hy ℝ) (f : Hy (X → E)) :=
  ∀ p : ℕ, Paid s k p A f

variable {f g : Hy (X → E)} {p : Hy ℕ}

namespace Paid

theorem zero : Paid (E := E) s k p A 0 := fun _ _ => .zero

theorem add (hf : Paid s k p A f) (hg : Paid s k p A g) : Paid s k p A (f + g) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

theorem sub (hf : Paid s k p A f) (hg : Paid s k p A g) : Paid s k p A (f - g) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

theorem neg (hf : Paid s k p A f) : Paid s k p A (-f) := fun _ hx => (hf _ hx).neg

theorem map (hf : Paid s k p A f) (L : E →L[ℝ] F) : Paid s k p A (fun x => L (f x)) :=
  fun _ hx => (hf _ hx).map L

theorem congr (hf : Paid s k p A f) (he : Ev (g = f)) : Paid s k p A g :=
  fun _ hx => (hf _ hx).congr (he.mono fun h => .of_eq (congrArg (roll _ _) h))

theorem mono (hf : Paid s k p A f) {B : Hy ℝ} (h : A ≲[Budget.base] B) : Paid s k p B f :=
  fun _ hx => (hf _ hx).mono (h.mul .rfl)

theorem weaken (hf : Paid s k p A f) {l : Hy ℕ} (hl : Ev (l ≤ p)) : Paid s k l A f :=
  fun _ hx => (hf _ hx).mono (.mul .rfl (.of_le (hx.mono fun h => pow_nonneg h.pos.le _)
    ((hx.and hl).mono fun ⟨h, hl⟩ => pow_le_pow_of_le_one h.pos.le h.le hl)))

theorem cut (hf : Paid s k p A f) (m : Hy ℕ) : Paid s k p A (mask s m f) :=
  fun _ hx => (hx.jρ m).smul_free (hf _ hx)

end Paid

namespace Fast

theorem zero : Fast (E := E) s k A 0 := fun _ => .zero

theorem sub (hf : Fast s k A f) (hg : Fast s k A g) : Fast s k A (f - g) :=
  fun _ => (hf _).sub (hg _)

theorem congr (hf : Fast s k A f) (he : Ev (g = f)) : Fast s k A g :=
  fun _ => (hf _).congr he

theorem cut (hf : Fast s k A f) (m : Hy ℕ) : Fast s k A (mask s m f) :=
  fun _ => (hf _).cut m

theorem free (hf : Fast s k A f) {x : Hy X} (hx : Spot s x) : J k A (roll s x f) :=
  (hf 0 x hx).mono (.of_ev_eq (.of_forall (by intro; simp)))

theorem jet (hf : Fast s k A f) (hc : Ev (Cool s f)) (x : Hy X) : JetAt .base k A f x := by
  by_cases hx : Spot s x
  · have hj := (hf k x hx).stretch (r := (d s x)⁻¹)
      (hx.mono fun h => (one_le_inv₀ h.pos).mpr h.le)
    have hj' : JetAt .base k A (fun z => roll s x f ((d s x)⁻¹ • z)) (-x + x) :=
      (hj.congr_point (.of_forall (neg_add_cancel _).symm)).mono
        (.of_ev_eq (hx.mono fun h => by rw [inv_pow]; field_simp [h.pos.ne']))
    refine (hj'.comp_add_left (-x)).congr (hx.mono fun h => .of_forall fun y => ?_)
    dsimp only
    rw [roll, tile, smul_inv_smul₀ h.pos.ne', add_neg_cancel_left]
  · exact JetAt.zero.congr ((hc.and (ev_not.mpr hx)).mono fun ⟨hc,h⟩ => hc.off h)

end Fast

private theorem from_vertex {f : X → E} (hf : Flat s f) {C : ℝ} (hc : 0 ≤ C) (N : ℕ)
    (hb : ∀ z ∈ s.D, ContDiffAt ℝ N f z ∧ jnorm N f z ≤ C) {x} (hx : Pt s x)
    (k p : ℕ) (h : k + p ≤ N) : jnorm k f x ≤ C * d s x ^ p := by
  obtain ⟨y, hy, hs, hd⟩ := hx.vertex
  suffices ∀ z ∈ segment ℝ y x, jnorm k f z ≤ C * d s x ^ p from
    this _ (right_mem_segment ..)
  induction p generalizing k with
  | zero =>
    intro z hz
    rw [pow_zero, mul_one]
    exact (jnorm_mono h).trans (hb z (hs hz)).2
  | succ p ih =>
    intro z hz
    refine jnorm_le_iff.mpr fun j hj => ?_
    have hy' := left_mem_segment ℝ y x
    have he : iteratedFDeriv ℝ j f y = 0 :=
      norm_le_zero_iff.mp ((iteratedFDeriv_le_jnorm hj).trans_eq (hf _ (hs hy') hy k))
    have hdif t (ht : t ∈ segment ℝ y x) : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) t :=
      (hb t (hs ht)).1.differentiableAt_iteratedFDeriv (by exact_mod_cast (by omega : j < N))
    have he' := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le hdif
      (fun t ht => norm_fderiv_iteratedFDeriv.trans_le
        ((iteratedFDeriv_le_jnorm le_rfl).trans (ih (j + 1) (by omega) t ht))) hy' hz
    rw [he, sub_zero] at he'
    rw [pow_succ, ← mul_assoc]
    exact he'.trans (mul_le_mul_of_nonneg_left ((norm_sub_le_of_mem_segment hz).trans hd)
      (mul_nonneg hc (pow_nonneg hx.pos.le _)))

theorem Bounds.fast (hb : Bounds s .base A f) (hf : Ev (Flat s f)) : Fast s k A f := by
  intro p x hx
  obtain ⟨C, hC, hc, h⟩ := jetAt_uniform .base (· ∈ s.D) (fun _ => k + p)
    (fun _ => A) (fun _ => f) (fun x => x) (fun y hy => hb y hy (k+p))
  refine hx.rolled (.of_bound ((hC.mul_left (.abs .rfl)).mul .rfl) ?_)
  filter_upwards [(hb _ hx.mem k).cd, hc, h, hx, hf] with i hd hc h hx hf
  exact ⟨hd, from_vertex hf (mul_nonneg hc.le (abs_nonneg _)) _ h hx k p le_rfl⟩

/-! ## Propagation

The Picard scheme will work at each jet order k separately. The power
p=k+n+3 can be chosen as high as desired; the step costs 1/(n+2),
giving contraction at high p.
-/

private def Literal (s : Side) (k p : ℕ) (C : ℝ) (f : X → E) :=
  ∀ x, Pt s x → ContDiffAt ℝ k (roll s x f) 0 ∧ jnorm k (roll s x f) 0 ≤ C * d s x ^ p

private theorem paid_literal (h : Ev (Literal s k p A f)) : Paid s k p A f :=
  fun _ hx => .of_bound .rfl ((h.and hx).mono fun ⟨h,hx⟩ => h _ hx)

private theorem literal_induction {k p : ℕ} {a : ℕ → ℝ} {r e : ℕ → X → E} {C D : ℝ}
    (ha : ∀ i, |a i| ≤ 2 * |a (i+1)|) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h0 : Literal s k p (C * |a 0|) (r 0)) (he : ∀ i, Literal s k p (D * |a (i+1)|) (e i))
    (hs : ∀ i, ∀ B : ℝ, 0 ≤ B → Literal s k p B (r i) →
      Literal s k p (B/4) (r (i+1) - e i))
    (i : ℕ) : Literal s k p ((C + 2*D) * |a i|) (r i) := by
  induction i with
  | zero =>
    intro x hx
    obtain ⟨h,h'⟩ := h0 x hx
    exact ⟨h, h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)) (pow_nonneg hx.pos.le _))⟩
  | succ i ih =>
    intro x hx
    obtain ⟨h,h'⟩ := hs i _ (by positivity) ih x hx
    obtain ⟨j,j'⟩ := he i x hx
    have eq : roll s x (r (i+1)) = roll s x (r (i+1) - e i) + roll s x (e i) :=
      funext fun _ => (sub_add_cancel ..).symm
    rw [eq]
    refine ⟨h.add j, (jnorm_add h j).trans ((add_le_add h' j').trans ?_)⟩
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx.pos.le _)
    linarith only [mul_le_mul_of_nonneg_left (ha i) (show 0 ≤ C + 2*D by positivity),
      mul_nonneg hc (abs_nonneg (a (i+1)))]

private theorem literal_paid (a : Hy (ℕ → ℝ)) (e : Hy (ℕ → X → E))
    (h : ∀ i : Hy ℕ, Paid s k p (a i) (e i)) :
    ∃ C : Hy ℝ, C ≲[Budget.base] 1 ∧ Ev (0 < C) ∧ Ev (∀ i, Literal s k p (C * |a i|) (e i)) := by
  obtain ⟨C, hC, hc, hb⟩ := jetAt_uniform .base (fun z : ℕ × X => Pt s z.2) (fun _ => k)
    (fun z => a z.1 * d s z.2 ^ p) (fun z => roll s z.2 (e z.1)) (fun _ => 0)
    (fun z => h z.1 z.2)
  refine ⟨C, hC, hc, hb.mono fun hb i x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb (i,x) hx
  dsimp only at h₂
  rw [abs_mul, abs_of_pos (pow_pos hx.pos p), ← mul_assoc] at h₂
  exact ⟨h₁,h₂⟩

private theorem absorb {n : Hy ℕ} (hn : Near atTop n) (ha : Ev (0 ≤ A))
    (hf : Paid s k p (A / (n+2)) f) :
    Ev (Literal s k p (A/4) f) := by
  unfold Literal
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨C, _, hC⟩ := Budget.bound_base.mp (hf x hx).bound
  obtain ⟨N,hN⟩ := exists_nat_gt (4*C)
  have h : Ev (N ≤ n) := hn (eventually_ge_atTop N)
  filter_upwards [(hf x hx).cd, hC, h, ha, hx] with _ hc hC h ha hx
  have hp := (pow_pos hx.pos p).le
  rw [abs_of_nonneg (mul_nonneg (by positivity) hp), ← mul_assoc] at hC
  refine ⟨hc, (le_abs_self _).trans (hC.trans (mul_le_mul_of_nonneg_right ?_ hp))⟩
  rw [mul_div_left_comm]
  have he : C / (n+2) ≤ (4:ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hN.trans_le (by exact_mod_cast h : (N:ℝ) ≤ n)]
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left he ha

private theorem high_std (u : Hy (ℕ → Prop))
    (h : ∀ n : Hy ℕ, Near atTop n → Ev (u n)) (l : ℕ) :
    ∃ n : ℕ, l ≤ n ∧ Ev (u n) := by
  by_contra! bad
  obtain ⟨n, hn, hb⟩ := overspill (fun n => l ≤ n → ¬ u n)
    (fun n => ev_imp.mpr fun hle => ev_not.mpr (bad n hle.exists.choose_spec))
  exact ev_not.mp (ev_imp.mp hb (hn (eventually_ge_atTop l))) (h n hn)

/-- Fast forcing and a 1/(n+2) gain in a step imply fast iterates,
uniformly up to an optional index-dependent price a. -/
theorem propagate (a : Hy (ℕ → ℝ)) (r e : Hy (ℕ → X → E))
    (ha : Ev (∀ i, |a i| ≤ 2 * |a (i+1)|))
    (h0 : Fast s k (a 0) (r 0)) (he : ∀ i : Hy ℕ, Fast s k (a (i+1)) (e i))
    (step : ∀ (n i : Hy ℕ) (B : Hy ℝ), Paid s k (k+n+3) B (r i) →
      Paid s k (k+n+3) (B / (n+2)) (r (i+1) - e i))
    (i : Hy ℕ) : Fast s k (a i) (r i) := by
  intro l
  -- At unlimited n there is literal contraction, so also at some
  -- suitably high standard n. This is where uniformity in n is key.
  obtain ⟨n, hn, hs⟩ := high_std (fun n => ∀ i B, 0 ≤ B → Literal s k (k+n+3) B (r i) →
    Literal s k (k+n+3) (B/4) (r (i+1) - e i))
    (fun n hn => ev_forall.mpr fun j => ev_forall.mpr fun B => ev_imp.mpr fun hb =>
      ev_imp.mpr fun hr => absorb hn hb (step n j B (paid_literal hr))) l
  obtain ⟨C, hC, hc, hc'⟩ := literal_paid (fun _ => a 0) (fun _ => r 0) (fun _ => h0 (k+n+3))
  obtain ⟨D, hD, hd, hd'⟩ := literal_paid (fun j => a (j+1)) e (fun j => he j (k+n+3))
  have h : Ev (Literal s k (k+n+3) ((C + 2*D) * |a i|) (r i)) := by
    filter_upwards [ha, hc, hc', hd, hd', hs] with _ ha hc hc' hd hd' hs
    exact literal_induction ha hc.le hd.le (hc' 0) hd' hs i
  have hb : C + 2 * D ≲[Budget.base] 1 := hC.add (.mul_left (.const _) hD)
  exact ((paid_literal h).mono (hb.mul_left (.abs .rfl))).weaken (.of_forall (by intro; omega))

end

/-! ## Integral transform and transport identities

Write

    scan a Φ(x) = ∫_K ∫₀¹ a(t) Φ(x-te,e) dt de,

where K is large enough to contain the directional support and the
outer measure de has constant density. We will use a = 1 and a(t) = t.

* `scan_div`: Σ ∂ᵢ scan a (eᵢ Φ) = scan a' Φ plus endpoint at t=0
  (if t=1 is inactive, as in our annulus). This identity used twice
  solves scalar double divergence.
* `scan_pd`: ∂ᵢ scan id Φ = scan 1 (∂/∂eᵢ Φ). Thus we can get one
  derivative for free. This is key to treating both the vector
  equation and lower-order terms.
-/

open MeasureTheory

abbrev XX := X × X

def K := Metric.closedBall (0 : X) 2

theorem compact_K : IsCompact K := isCompact_closedBall ..

def lag (z : XX) (t : ℝ) : XX := (z.1 - t • z.2, z.2)

def beam (a : ℝ → ℝ) (f : XX → ℝ) (z : XX) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, a t * f (lag z t)

def scan (a : ℝ → ℝ) (f : XX → ℝ) (x : X) : ℝ :=
  ∫ e in K, beam a f (x, e)

def tag (i : I) (f : XX → ℝ) (z : XX) := z.2 i * f z

section

variable {a b : ℝ → ℝ} {f g : XX → ℝ}

theorem cd_tag (hf : ContDiff ℝ ∞ f) (i) : ContDiff ℝ ∞ (tag i f) := by unfold tag; fun_prop

theorem cd_all (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : XX × ℝ => a p.2 * f (lag p.1 p.2)) := by
  unfold lag
  fun_prop

theorem ct_ray (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (z) :
    Continuous (fun t => a t * f (lag z t)) :=
  (cd_all ha hf).continuous.comp (continuous_const.prodMk continuous_id)

theorem cd_beam (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (beam a f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => (cd_all ha hf).contDiffAt) (by simp)

theorem cd_scan (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scan a f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact compact_K
    (fun _ _ => (cd_beam ha hf).contDiffAt) (by simp)

theorem int_right (hf : ContDiff ℝ ∞ f) (x) : IntegrableOn (fun e => f (x,e)) K :=
  (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    compact_K

theorem scan_sub (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    scan a (f - g) = scan a f - scan a g := by
  funext x
  rw [Pi.sub_apply, scan, scan, scan, ← integral_sub (int_right (cd_beam ha hf) x)
    (int_right (cd_beam ha hg) x)]
  refine integral_congr_ae (.of_forall fun e => ?_)
  dsimp only [beam]
  rw [← integral_sub ((ct_ray ha hf _).continuousOn.integrableOn_compact isCompact_Icc)
    ((ct_ray ha hg _).continuousOn.integrableOn_compact isCompact_Icc)]
  simp_rw [Pi.sub_apply, mul_sub]

private theorem slice (hf : ContDiff ℝ ∞ f) (x e v) :
    fderiv ℝ (fun y => f (y,e)) x v = fderiv ℝ f (x,e) (v,0) := by
  change fderiv ℝ (f ∘ _) _ _ = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x e)).fderiv]
  rfl

private theorem slice' (hf : ContDiff ℝ ∞ f) (x e v) :
    fderiv ℝ (fun u => f (x,u)) e v = fderiv ℝ f (x,e) (0,v) := by
  change fderiv ℝ (f ∘ _) _ _ = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp e (hasFDerivAt_prodMk_right x e)).fderiv]
  rfl

private theorem pd_outer (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (i x) :
    pd i (scan a f) x = ∫ e in K, pd i (fun y => beam a f (y,e)) x :=
  pd_setIntegral_compact compact_K (fun _ _ => (cd_beam ha hf).contDiffAt.of_le (by simp)) i

private theorem pd_int (hf : ContDiff ℝ ∞ f) (i x) :
    IntegrableOn (fun e => pd i (fun y => f (y,e)) x) K := by
  simp_rw [pd, slice hf]
  exact int_right ((hf.fderiv_right (by simp)).clm_apply contDiff_const) _

private theorem dbeam (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (z v) :
    fderiv ℝ (beam a f) z v =
      ∫ t in Icc (0:ℝ) 1, a t * fderiv ℝ f (lag z t) (lag v t) := by
  unfold beam
  rw [(hasFDerivAt_setIntegral_compact isCompact_Icc
    (fun _ _ => (cd_all ha hf).contDiffAt.of_le (by simp))).fderiv,
    ContinuousLinearMap.integral_apply]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    let L : XX →L[ℝ] XX :=
      (ContinuousLinearMap.fst ℝ X X - t • ContinuousLinearMap.snd ℝ X X).prod
        (ContinuousLinearMap.snd ℝ X X)
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp z
      L.hasFDerivAt).const_mul (a t)
    exact congrArg (fun M : XX →L[ℝ] ℝ => M v) h.fderiv
  · refine ContinuousOn.integrableOn_compact isCompact_Icc
      ((ContDiff.fderiv (m := ∞) (n := ∞) ?_ contDiff_const (by simp)).continuous.continuousOn)
    exact (cd_all ha hf).comp (contDiff_snd.prodMk contDiff_fst)

private theorem ftc (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ t, HasDerivAt a (b t) t) (hf : ContDiff ℝ ∞ f)
    (z : XX) (hend : f (lag z 1) = 0) :
    fderiv ℝ (beam a f) z (z.2, 0) = a 0 * f z + beam b f z := by
  let V : XX := (z.2, 0)
  have hd t : HasDerivAt (lag z) (-V) t := by
    simpa [V] using!
      ((hasDerivAt_const t z.1).sub ((hasDerivAt_id' t).smul_const z.2)).prodMk
        (hasDerivAt_const t z.2)
  -- Use v(t) = - f(lag z t) in interval integration by parts.
  have h t : HasDerivAt (fun t => -f (lag z t)) (fderiv ℝ f (lag z t) V) t := by
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t)).neg
    rw [map_neg, neg_neg] at h
    exact h
  have hc := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := V))).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun t _ => hab t) (fun t _ => h t) (hb.continuous.intervalIntegrable ..)
    (hc.intervalIntegrable ..)
  have hv t : lag (z.2, 0) t = V := by simp [lag, V]
  have h0 : lag z 0 = z := by simp [lag]
  rw [dbeam ha hf, beam]
  simp_rw [hv]
  simpa only [hend, h0, neg_zero, mul_zero, mul_neg, sub_neg_eq_add, zero_add,
    intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, integral_neg] using H

theorem scan_div (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ t, HasDerivAt a (b t) t) (hf : ContDiff ℝ ∞ f) (x)
    (hend : ∀ e, f (lag (x,e) 1) = 0) :
    ∑ i, pd i (scan a (tag i f)) x = a 0 * (∫ e in K, f (x,e)) + scan b f x := by
  simp_rw [pd_outer ha (cd_tag hf _)]
  rw [← integral_finsetSum _ (fun i _ => pd_int (cd_beam ha (cd_tag hf i)) i x), scan,
    ← integral_const_mul, ← integral_add ((int_right hf x).const_mul _) (int_right (cd_beam hb hf) x)]
  refine integral_congr_ae (.of_forall fun e => ?_)
  dsimp only
  have htag i y : beam a (tag i f) (y,e) = e i * beam a f (y,e) := by
    unfold beam tag
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => mul_left_comm ..)
  simp_rw [htag, pd_const_mul]
  rw [← ftc ha hb hab hf _ (hend e), ← slice (cd_beam ha hf), fderiv_apply_eq_sum_pd]
  rfl

def de (v : X) (f : XX → ℝ) (z) := fderiv ℝ f z (0,v)

theorem cd_de (hf : ContDiff ℝ ∞ f) (v) : ContDiff ℝ ∞ (de v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem free_d (hf : ContDiff ℝ ∞ f) (z v) :
    de v (beam 1 f) z =
      beam 1 (de v f) z - fderiv ℝ (beam id f) z (v,0) := by
  have ha : ContDiff ℝ ∞ (1 : ℝ → ℝ) := contDiff_const
  have hd : Continuous (fun z => fderiv ℝ f z (v,0)) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hv (t) : lag (v,0) t = (v,0) := by simp [lag]
  rw [de, dbeam ha hf, dbeam contDiff_id hf]
  simp_rw [beam, hv]
  have hc : Continuous (lag z) := by unfold lag; fun_prop
  have hct : Continuous (fun t => id t * fderiv ℝ f (lag z t) (v,0)) :=
    continuous_id.mul (hd.comp hc)
  rw [← integral_sub ((ct_ray ha (cd_de hf v) _).continuousOn.integrableOn_compact isCompact_Icc)
      (hct.continuousOn.integrableOn_compact isCompact_Icc)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [Pi.one_apply, de, id_eq]
  have he : lag (0,v) t = (0,v) - t • ((v,0) : XX) := Prod.ext rfl (by simp [lag])
  rw [he, map_sub, map_smul, one_mul, one_mul, smul_eq_mul]

private theorem ibp {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (hoff : ∀ e ∉ K, u e = 0) (v) :
    ∫ e in K, fderiv ℝ u e v = 0 := by
  have hdoff e (he : e ∉ K) : fderiv ℝ u e v = 0 := by
    have h : u =ᶠ[𝓝 e] fun _ => 0 :=
      (compact_K.isClosed.isOpen_compl.eventually_mem he).mono hoff
    rw [h.fderiv_eq]
    simp
  have iz {f : X → ℝ} (hc : Continuous f) (hf : ∀ e ∉ K, f e = 0) : Integrable f :=
    hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact compact_K
      (fun e he => by_contra fun h => he (hf e h)))
  have hd := iz ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous hdoff
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdoff]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => 1) (g := u) (v := v)
    (by simp) (by simpa using hd) (by simpa using iz hu.continuous hoff)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hu.differentiable (by simp) _)

theorem scan_pd (hf : ContDiff ℝ ∞ f) (hoff : ∀ z, z.2 ∉ K → f z = 0) (i) :
    pd i (scan id f) = scan 1 (de (Pi.single i 1) f) := by
  let v : X := Pi.single i 1
  funext x
  have ha : ContDiff ℝ ∞ (1 : ℝ → ℝ) := contDiff_const
  have hi := cd_beam contDiff_id hf
  have h0 e (he : e ∉ K) : beam 1 f (x,e) = 0 := by
    have h (t) : f (lag (x,e) t) = 0 := hoff _ he
    simp [beam, h]
  rw [pd_outer contDiff_id hf, scan]
  apply Eq.symm
  rw [← sub_eq_zero, ← integral_sub (int_right (cd_beam ha (cd_de hf _)) x) (pd_int hi i x),
    ← ibp ((cd_beam ha hf).comp (contDiff_const.prodMk contDiff_id)) h0 v]
  refine integral_congr_ae (.of_forall fun e => ?_)
  change beam 1 (de v f) (x,e) - pd i (fun y => beam id f (y,e)) x =
    fderiv ℝ (fun u => beam 1 f (x,u)) e v
  rw [pd, slice hi, slice' (cd_beam ha hf)]
  exact (free_d hf (x,e) v).symm

end

/-! ## Supported kernel -/

structure Spray (κ : XX → ℝ) : Prop where
  cd : ContDiff ℝ ∞ κ
  van {z : XX} : 0.01 < ‖z.2 - z.1‖ → κ z = 0

def bump : ContDiffBump (0 : X) := ⟨0.005, 0.01, by norm_num, by norm_num⟩

def mist (z : XX) := bump.normed volume (z.2 - z.1)

theorem mist_spray : Spray mist := by
  refine ⟨bump.contDiff_normed.comp (contDiff_snd.sub contDiff_fst), ?_⟩
  intro z h
  by_contra hn
  change z.2 - z.1 ∈ Function.support (bump.normed volume) at hn
  rw [bump.support_normed_eq, mem_ball_zero_iff] at hn
  exact h.not_ge hn.le

def burst (s : Side) (κ : XX → ℝ) (f : X → ℝ) (z : XX) :=
  κ (q s z.1, z.2) * ((s.w z.1)⁻¹ ^ 2 * f z.1)

/-- Single component of the tensor potential solving double divergence.
The directional weight is eᵢ eⱼ times a unit-mass bump centered at
the ray direction of the source point. -/
def pot (s : Side) (f : X → ℝ) (i j : I) :=
  scan id (burst s (tag j (tag i mist)) f)

section
variable {κ : XX → ℝ}

theorem Spray.mark (h : Spray κ) (i) : Spray (tag i κ) :=
  ⟨cd_tag h.cd i, fun hz => by rw [tag, h.van hz, mul_zero]⟩

theorem Spray.off (h : Spray κ) {z : XX} (hz : 0.01 < ‖z.2 - z.1‖) :
    κ =ᶠ[𝓝 z] fun _ => 0 :=
  ((continuous_snd.sub continuous_fst).norm.continuousAt.eventually (lt_mem_nhds hz)).mono
    fun _ hz => h.van hz

theorem Spray.diff (h : Spray κ) (v) : Spray (de v κ) := by
  refine ⟨cd_de h.cd v, fun hz => ?_⟩
  rw [de, (h.off hz).fderiv_eq]
  simp

section
variable {f g : X → ℝ}

theorem burst_off (hk : Spray κ) (hf : Cool s f) {z : XX}
    (hz : ¬(Pt s z.1 ∧ ‖z.2 - q s z.1‖ ≤ 0.01)) :
    burst s κ f =ᶠ[𝓝 z] fun _ => 0 := by
  by_cases hp : Pt s z.1
  · have hc := ((cd_q s hp.nz).continuousAt.comp (x := z) continuous_fst.continuousAt).prodMk_nhds
      continuous_snd.continuousAt
    have he := hk.off (z := (q s z.1, z.2)) (lt_of_not_ge fun h => hz ⟨hp, h⟩)
    exact (hc.eventually he).mono fun y hy =>
      (show κ (q s y.1, y.2) * _ = 0 from mul_eq_zero_of_left hy _)
  · filter_upwards [continuous_fst.continuousAt.eventually (hf.off hp)] with y hy
    rw [burst, hy, Pi.zero_apply, mul_zero, mul_zero]

theorem cd_burst (hk : Spray κ) (hf : Cool s f) : ContDiff ℝ ∞ (burst s κ f) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hp : Pt s z.1
  · have hq := cd_q s hp.nz
    have hw := (cd_w s hp.nz).inv hp.w_pos.ne'
    exact (hk.cd.contDiffAt.comp z ((hq.comp z contDiffAt_fst).prodMk contDiffAt_snd)).mul
      (((hw.pow 2).mul hf.cd.contDiffAt).comp z contDiffAt_fst)
  · exact contDiffAt_const.congr_of_eventuallyEq (burst_off hk hf fun h => hp h.1)

private theorem burst_de (hk : Spray κ) (hf : Cool s f) (v) :
    de v (burst s κ f) = burst s (de v κ) f := by
  funext ⟨x,e⟩
  have hd := (hk.cd.comp (contDiff_const (c := q s x) |>.prodMk contDiff_id)).differentiable
    (by simp) e
  change DifferentiableAt ℝ (fun u => κ (q s x, u)) e at hd
  rw [de, ← slice' (cd_burst hk hf)]
  simp only [burst]
  rw [fderiv_mul_const hd, smul_apply, slice' hk.cd, smul_eq_mul, mul_comm]
  rfl

private theorem burst_tag (s κ f i) : burst s (tag i κ) f = tag i (burst s κ f) := by
  funext z; exact mul_assoc ..

private theorem burst_k (hk : Spray κ) (hf : Cool s f) (z) (he : z.2 ∉ K) :
    burst s κ f z = 0 := by
  refine (burst_off hk hf ?_).eq_of_nhds
  rintro ⟨hp,hq⟩
  refine he (mem_closedBall_zero_iff.mpr ?_)
  linarith [norm_sub_norm_le z.2 (q s z.1), hp.q_le]

private theorem burst_end (hk : Spray κ) (hf : Cool s f) {x} (hx : Pt s x) (e) :
    burst s κ f (lag (x,e) 1) = 0 :=
  (burst_off hk hf fun ⟨hp,hq⟩ => (hp.march hx ⟨zero_le_one, le_rfl⟩ hq
    (sub_add_cancel ..)).1.false).eq_of_nhds

theorem pot_symm (s f i j) : pot s f i j = pot s f j i := by
  unfold pot
  have h : tag j (tag i mist) = tag i (tag j mist) :=
    funext fun _ => mul_left_comm ..
  rw [h]

theorem cd_pot (hf : Cool s f) (i j) : ContDiff ℝ ∞ (pot s f i j) :=
  cd_scan contDiff_id (cd_burst ((mist_spray.mark i).mark j) hf)

theorem pot_sub (hf : Cool s f) (hg : Cool s g) (i j) :
    pot s (f - g) i j = pot s f i j - pot s g i j := by
  have h (κ) : burst s κ (f - g) = burst s κ f - burst s κ g := by
    funext z; simp [burst, mul_sub]
  have hk := (mist_spray.mark i).mark j
  rw [pot, h]
  exact scan_sub contDiff_id (cd_burst hk hf) (cd_burst hk hg)

theorem pot_pd (hf : Cool s f) (i j l) :
    pd l (pot s f i j) = scan 1 (burst s (de (Pi.single l 1) (tag j (tag i mist))) f) := by
  have hk := (mist_spray.mark i).mark j
  rw [pot, scan_pd (cd_burst hk hf) (burst_k hk hf), burst_de hk hf]

private theorem pot_div (hf : Cool s f) (i) {x} (hx : Pt s x) :
    ∑ j, pd j (pot s f i j) x = scan 1 (tag i (burst s mist f)) x := by
  have ha : ContDiff ℝ ∞ (1 : ℝ → ℝ) := contDiff_const
  have hk := mist_spray.mark i
  have h := scan_div contDiff_id ha (fun t => hasDerivAt_id t) (cd_burst hk hf) x
    (burst_end hk hf hx)
  rw [id_eq, zero_mul, zero_add, burst_tag] at h
  simpa only [pot, burst_tag] using h

theorem pot_div_div (hf : Cool s f) {x} (hx : Pt s x) :
    ∑ i, ∑ j, pd i (pd j (pot s f i j)) x = (s.w x)⁻¹ ^ 2 * f x := by
  have h (i) :
      ∑ j, pd i (pd j (pot s f i j)) x = pd i (scan 1 (tag i (burst s mist f))) x := by
    have hd (j) : ContDiff ℝ ∞ (pd j (pot s f i j)) := (cd_pot hf i j).pd j (by simp)
    have he : (fun y => ∑ j, pd j (pot s f i j) y) =ᶠ[𝓝 x] scan 1 (tag i (burst s mist f)) :=
      hx.nb.mono fun _ hy => pot_div hf i hy
    rw [← pd_fun_sum (fun j _ => (hd j).differentiable (by simp) x)]
    exact (he.pd i).eq_of_nhds
  simp_rw [h]
  have ha : ContDiff ℝ ∞ (1 : ℝ → ℝ) := contDiff_const
  rw [scan_div ha (b := 0) contDiff_const (fun t => hasDerivAt_const t 1)
    (cd_burst mist_spray hf) _ (burst_end mist_spray hf hx)]
  have hz : scan 0 (burst s mist f) x = 0 := by simp [scan, beam]
  rw [hz, add_zero, Pi.one_apply, one_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun e he => burst_k mist_spray hf (x,e) he)]
  simp only [burst, mist, sub_eq_add_neg]
  rw [integral_mul_const, integral_add_right_eq_self, bump.integral_normed, one_mul]

def zone (s : Side) (r : ℝ) := {x | Pt s x ∧ s.w x < r}

theorem zone_open (s r) : IsOpen (zone s r) :=
  (isOpen_Ioo.preimage (cont_d s)).inter (isOpen_lt (cont_w s) continuous_const)

theorem pot_eq (hf : Cool s f) (hg : Cool s g) {r : ℝ} (he : EqOn f g (zone s r))
    (i j) : EqOn (pot s f i j) (pot s g i j) (zone s r) := by
  intro x hx
  unfold pot scan beam
  refine integral_congr_ae (.of_forall fun e => setIntegral_congr_fun measurableSet_Icc
    (fun t ht => congrArg (id t * ·) ?_))
  let z := lag (x,e) t
  by_cases hm : Pt s z.1 ∧ ‖z.2 - q s z.1‖ ≤ 0.01
  · have hd := (hm.1.march hx.1 ht hm.2 (sub_add_cancel ..)).2
    have hw := hm.1.w_mono hx.1 (hd.trans (sub_le_self _ (div_nonneg ht.1 (by norm_num))))
    rw [burst, burst, he ⟨hm.1, hw.trans_lt hx.2⟩]
  have hk := (mist_spray.mark i).mark j
  exact (burst_off hk hf hm).eq_of_nhds.trans (burst_off hk hg hm).eq_of_nhds.symm

end

/-! ## The gain

To exploit `propagate`, the key estimate needs a small constant as
the decay order tends to infinity. For a ray from y to x we have
d_y ≤ d_x - t/2; a fee d_y^(n+1) for the integrand thus results in
O(d_x^(n+2) / (n+2)).

For k jets we use exponent p=k+n+3, reserving d_y^2 to offset the
division by w², and d_y^k to accommodate the change of scale from
y's units to x's units.
-/

def fee (r : ℝ) (n : ℕ) (t : ℝ) := (max 0 (r-t/2)) ^ (n+1)

private theorem fee_nonneg (r n t) : 0 ≤ fee r n t := pow_nonneg (le_max_left ..) _

private theorem fee_ct (r n) : Continuous (fee r n) := by unfold fee; fun_prop

private theorem fee_int {r} (hr : 0 < r) (n) :
    ∫ t in Icc (0:ℝ) 1, fee r n t ≤ 2 * r ^ (n+2) / (n+2) := by
  have he : 0 ≤ ∫ t in 1..2*r, fee r n t := by
    rcases le_total 1 (2*r) with h|h
    · exact intervalIntegral.integral_nonneg h fun _ _ => fee_nonneg ..
    · have hz : EqOn (fee r n) (fun _ => 0) (uIcc 1 (2*r)) := by
        rw [uIcc_of_ge h]
        intro t ht
        have h0 : r-t/2 ≤ 0 := by linarith [ht.1]
        rw [fee, max_eq_left h0, zero_pow (by simp)]
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine (le_add_of_nonneg_right he).trans_eq ?_
  let F (t : ℝ) := (-2 / (n+2)) * (r - t/2) ^ (n+2)
  have hd : ∀ t ∈ uIcc 0 (2*r), HasDerivAt F (fee r n t) t := by
    rw [uIcc_of_le (by positivity : 0 ≤ 2*r)]
    intro t ht
    have h0 : 0 ≤ r-t/2 := by linarith [ht.2]
    rw [fee, max_eq_right h0]
    convert! ((((hasDerivAt_id' t).div_const 2).const_sub r).fun_pow (n+2)).const_mul
      (-2 / (n+2) : ℝ) using 1
    push_cast
    field_simp
  have hc (a b) := (fee_ct r n).intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_add_adjacent_intervals (hc ..) (hc ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc ..)]
  dsimp [F]
  rw [show r - 2*r/2 = 0 by ring, zero_pow (by omega)]
  ring

variable {k : ℕ} {A : Hy ℝ} {n : Hy ℕ}

private theorem j_fee {r : Hy ℝ} (hr : Ev (0 < r)) (f : Hy (X → ℝ → ℝ))
    (hc : Ev (ContDiff ℝ ∞ (Function.uncurry f)))
    (hf : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      J k (A * fee r n t) (fun z => f z t)) :
    J k (A * (r^(n+2) / (n+2))) (fun z => ∫ t in Icc (0:ℝ) 1, f z t) := by
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform .base (· ∈ Icc 0 1) (fun _ => k)
    (fun t => A * fee r n t) (fun t z => f z t) (fun _ => 0) hf
  have hb : C * |A| * (2 * r^(n+2) / (n+2)) ≲[Budget.base] A * (r^(n+2) / (n+2)) :=
    (hC.mul_left (.abs .rfl)).mul (.trans (.of_ev_eq (.of_forall (mul_div_assoc ..)))
      (.mul_left (.const _) .rfl))
  refine .of_bound hb ?_
  filter_upwards [hc, hr, hp, h] with _ hc hr hp h
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => hc.contDiffAt.of_le fin_le) (by simp), jnorm_le_iff.mpr fun j hj => ?_⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc (fun _ _ => hc.contDiffAt.of_le fin_le)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (fee_int hr _) (by positivity))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ?_
  · exact ((continuous_const.mul (fee_ct ..)).continuousOn.integrableOn_compact isCompact_Icc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh := (h t ht).2
    rw [abs_mul, abs_of_nonneg (fee_nonneg ..), ← mul_assoc] at hh
    exact (iteratedFDeriv_le_jnorm hj).trans hh

variable {f : Hy (X → ℝ)} {x e : Hy X}

/-- Cost in y's units, spending d_y². -/
private theorem j_burst (hk : Spray κ) (hf : Paid s k (k+n+3) A f)
    (he : Ev (e ∈ K)) {y : Hy X} (hy : Spot s y) :
    J k (A * d s y ^ (k+n+1)) (fun z => burst s κ f (tile s y z, e)) := by
  have je : J k 1 (fun _ => e) := .const (.trans
    (.of_le (.of_forall (norm_nonneg _)) (he.mono fun h => mem_closedBall_zero_iff.mp h)) (.const _))
  have jp : J k 1 (fun z => (q s (tile s y z), e)) := hy.jq.prodMk je
  simp only [burst, sq]
  refine (jp.std hk.cd).smul_free
    (((hy.jwinv.mul hy.jwinv (.const _)).mul (hf y hy) (.const _)).mono
      (.of_ev_eq (hy.mono fun h => ?_)))
  dsimp only
  rw [show k+n+3=k+n+1+2 from rfl, pow_add _ _ 2]
  field_simp [h.pos.ne']

private theorem j_active (hk : Spray κ) (hf : Paid s k (k+n+3) A f)
    (he : Ev (e ∈ K)) {t : Hy ℝ} {y : Hy X} (ht : Ev (0 ≤ t))
    (hy : Spot s y) (hyx : Ev (d s y ≤ d s x - t/2)) (l : ℕ) :
    J k (A * d s x ^ (k+l) * fee (d s x) n t)
      (fun z => t^l * burst s κ f (y + d s x • z, e)) := by
  let r : Hy ℝ := d s x / d s y
  have hr : Ev (1 ≤ r) := by
    filter_upwards [hy, hyx, ht] with _ hy hyx ht
    exact (one_le_div hy.pos).mpr (by linarith)
  have h := (j_burst hk hf he hy).stretch hr
  have hs : J k (A * d s x ^ k * d s y ^ (n+1))
      (fun z => burst s κ f (y + d s x • z, e)) := by
    refine (h.mono (.of_ev_eq (hy.mono fun hy => ?_))).congr
      (hy.mono fun hy => .of_forall fun z => ?_)
    · dsimp only [r]
      rw [Nat.add_assoc, pow_add _ k (n+1), div_pow]
      field_simp [hy.pos.ne']
    · dsimp only [tile, r]
      rw [smul_smul, mul_div_cancel₀ _ hy.pos.ne']
  have hb : t^l ≲[Budget.base] d s x ^ l := by
    refine .trans (.of_le (ht.mono fun h => pow_nonneg h _) ?_) (.mul_left (.const (2^l)) .rfl)
    filter_upwards [hy, hyx, ht] with _ hy hyx ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ ht (by linarith [hy.pos]) _
  have hc : d s y ^ (n+1) ≲[Budget.base] fee (d s x) n t :=
    .of_le (hy.mono fun h => pow_nonneg h.pos.le _)
      ((hy.and hyx).mono fun ⟨hy,hyx⟩ => pow_le_pow_left₀ hy.pos.le
        (hyx.trans (le_max_right ..)) _)
  refine (hs.const_smul hb).mono (.trans (.mul .rfl (.mul .rfl hc)) (.of_ev_eq (.of_forall ?_)))
  intro; rw [pow_add]; ring

private theorem j_lag (hk : Spray κ) (hc : Ev (Cool s f))
    (hf : Paid s k (k+n+3) A f) (hx : Spot s x) (he : Ev (e ∈ K))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) (l : ℕ) :
    J k (A * d s x ^ (k+l) * fee (d s x) n t)
      (fun z => t^l * burst s κ f (lag (tile s x z, e) t)) := by
  let y : Hy X := x - t • e
  by_cases hp : Ev (Pt s y ∧ ‖e - q s y‖ ≤ 0.01)
  · have hyx : Ev (d s y ≤ d s x - t/2) := by
      filter_upwards [hp, hx, ht] with _ hp hx ht using
        (hp.1.march hx ht hp.2 (sub_add_cancel ..)).2
    refine (j_active hk hf he ht.left hp.left hyx l).congr
      (.of_forall (.of_forall fun z => ?_))
    dsimp only [lag, tile, y]
    rw [add_sub_right_comm]
  refine JetAt.zero.congr ?_
  filter_upwards [hc, ev_not.mpr hp] with _ hc hp
  have hz := burst_off hk hc (z := (y,e)) hp
  have ct : Tendsto (fun z => lag (tile s x z, e) t) (𝓝 0) (𝓝 (y,e)) :=
    ((tends_tile s x).sub_const (t • e)).prodMk_nhds tendsto_const_nhds
  exact (ct.eventually hz).mono fun _ h => mul_eq_zero_of_right _ h

private theorem scan_gain (hk : Spray κ) (hc : Ev (Cool s f))
    (hf : Paid s k (k+n+3) A f) (l : ℕ) :
    Paid s k (k+n+2+l) (A / (n+2)) (scan (·^l) (burst s κ f)) := by
  intro x hx
  have ha : ContDiff ℝ ∞ (fun t : ℝ => t^l) := contDiff_id.pow _
  refine (JetAt.setIntegral_compact' (μ := volume) (A := A * d s x ^ (k+l) *
    (d s x ^ (n+2) / (n+2)))
    (f := fun z e => beam (·^l) (burst s κ f) (tile s x z,e))
    (.of_forall (by intro; exact compact_K)) ?_ ?_).mono
    (.mul_right (.of_ev_eq (.of_forall ?_)) (.const _))
  · intro e _
    refine hc.mono fun hc => ?_
    exact ((cd_beam ha (cd_burst hk hc)).comp
      (((cd_tile s x).comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.of_le fin_le
  · intro e he
    refine j_fee (hx.mono Pt.pos) _ ?_ (fun t ht => j_lag hk hc hf hx he ht l)
    exact hc.mono fun hc =>
      (cd_all ha (cd_burst hk hc)).comp
        ((((cd_tile s x).comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)
  · intro
    dsimp only
    rw [show k+n+2+l = (k+l)+(n+2) by omega, pow_add _ _ (n+2)]
    ring

theorem pot_gain (hc : Ev (Cool s f)) (hf : Paid s k (k+n+3) A f) (i j) :
    Paid s k (k+n+3) (A / (n+2)) (pot s f i j) :=
  (scan_gain ((mist_spray.mark i).mark j) hc hf 1).congr
    (.of_forall (by intro; simp only [pot, pow_one]; rfl))

theorem pot_pd_gain (hc : Ev (Cool s f)) (hf : Paid s k (k+n+3) A f) (i j l) :
    Paid s k (k+n+2) (A / (n+2)) (pd l (pot s f i j)) := by
  refine (scan_gain (((mist_spray.mark i).mark j).diff (Pi.single l 1)) hc hf 0).congr ?_
  filter_upwards [hc] with _ hc
  simp only [pot_pd hc, pow_zero]
  rfl

end

/-! ## Tensor assembly

The scalar potentials solve the first equation. For a vector, combine
its three potentials to give a symmetric matrix with prescribed
divergence, by cancellation.
-/

abbrev Y := ℝ × X
private abbrev Sq := I → I → ℝ

def r0 : Y →L[ℝ] ℝ := ContinuousLinearMap.fst ..
def ri (i : I) : Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..)

def P (s) (f : Source) (R : Y →L[ℝ] ℝ) := pot s (fun x => R (f x))

def arm (s) (f : Source) (i j : I) (x) :=
  ∑ l, (pd l (P s f (ri i) j l) x + pd l (P s f (ri j) i l) x - pd l (P s f (ri l) i j) x)

def T (s : Side) (f : Source) : Pair := fun x =>
  (Matrix.of fun i j => P s f r0 i j x, Matrix.of fun i j => arm s f i j x)

/-- Combinations needed in lower terms. -/
def B (s : Side) (f : Source) := s.first (T s f)

private theorem dd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : ContDiff ℝ ∞ f) {x} : DifferentiableAt ℝ f x := h.differentiable (by simp) _

private theorem cd_sq {u : X → Mat 3 3}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => u x i j)) : ContDiff ℝ ∞ u := by
  let v : X → Sq := u
  exact (show ContDiff ℝ ∞ v from contDiff_pi.mpr fun _ => contDiff_pi.mpr (h _))

private theorem pd_sq_aux {u : X → Sq} (h : ContDiff ℝ ∞ u) (l x i j) :
    pd l u x i j = pd l (fun y => u y i j) x := by
  rw [pd_apply (dd (contDiff_pi.mp h i)), pd_apply (dd h)]

private theorem pd_sq {u : X → Mat 3 3} (h : ContDiff ℝ ∞ u) (l x i j) :
    pd l u x i j = pd l (fun y => u y i j) x :=
  pd_sq_aux (u := u) h l x i j

section
variable {f g : Source}

namespace Cool

private theorem cp (hf : Cool s f) (R i j) : ContDiff ℝ ∞ (P s f R i j) :=
  cd_pot (hf.map R) i j

private theorem dp (hf : Cool s f) (R i j l) : ContDiff ℝ ∞ (pd l (P s f R i j)) :=
  (hf.cp ..).pd l (by simp)

theorem ct (hf : Cool s f) : ContDiff ℝ ∞ (T s f) := by
  refine (cd_sq (fun i j => hf.cp r0 i j)).prodMk (cd_sq fun i j => ?_)
  change ContDiff ℝ ∞ (arm s f i j)
  exact ContDiff.sum (fun _ _ => ((hf.dp ..).add (hf.dp ..)).sub (hf.dp ..))

private theorem ct₁ (hf : Cool s f) : ContDiff ℝ ∞ (fst (T s f)) := hf.ct.fst
private theorem dt₁ (hf : Cool s f) (l) : ContDiff ℝ ∞ (pd l (fst (T s f))) :=
  hf.ct₁.pd l (by simp)

theorem cb (hf : Cool s f) {x} (hx : Pt s x) : ContDiffAt ℝ ∞ (B s f) x := by
  have hd : ContDiff ℝ ∞ (fun y l => pd l (fst (T s f)) y) :=
    contDiff_pi.mpr hf.dt₁
  have hw := cd_w s hx.nz
  exact (hf.ct₁.contDiffAt.prodMk (hw.smul hf.ct.snd.contDiffAt)).prodMk
    (hw.smul hd.contDiffAt)

private theorem dentry (hf : Cool s f) (l x i j) :
    pd l (fst (T s f)) x i j = pd l (P s f r0 i j) x :=
  pd_sq hf.ct₁ l x i j

private theorem ddentry (hf : Cool s f) (l k x i j) :
    pd l (pd k (fst (T s f))) x i j = pd l (pd k (P s f r0 i j)) x := by
  rw [pd_sq (hf.dt₁ k)]
  simp_rw [hf.dentry]

private theorem d_arm (hf : Cool s f) (k x i j) :
    pd k (snd (T s f)) x i j =
      ∑ l, (pd k (pd l (P s f (ri i) j l)) x + pd k (pd l (P s f (ri j) i l)) x -
        pd k (pd l (P s f (ri l) i j)) x) := by
  rw [pd_sq (show ContDiff ℝ ∞ (snd (T s f)) from hf.ct.snd)]
  change pd k (arm s f i j) x = _
  unfold arm
  have d R i j l := dd (hf.dp R i j l) (x := x)
  rw [pd_fun_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_fun_sub, pd_fun_add]
    · exact d ..
    · exact d ..
    · exact (d ..).add (d ..)
    · exact d ..
  · exact fun _ _ => ((d ..).add (d ..)).sub (d ..)

theorem solve (hf : Cool s f) {x} (hx : Pt s x) :
    s.w x ^ 2 • L (T s f) x = f x := by
  have h (R : Y →L[ℝ] ℝ) :
      s.w x ^ 2 * ∑ i, ∑ j, pd i (pd j (P s f R i j)) x = R (f x) := by
    unfold P
    rw [pot_div_div (hf.map R) hx, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hx.w_pos.ne')]
  simp only [L, hf.ddentry, hf.d_arm]
  apply Prod.ext
  · exact h r0
  funext i
  have cancel :
      ∑ j, ∑ l, pd j (pd l (P s f (ri j) i l)) x =
      ∑ j, ∑ l, pd j (pd l (P s f (ri l) i j)) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      pd_comm ((hf.cp ..).contDiffAt.of_le (by exact_mod_cast (fin_le (k := 2)))) l j
  simp only [Prod.smul_snd, Pi.smul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    cancel, add_sub_cancel_right]
  exact h (ri i)

theorem t_sub (hf : Cool s f) (hg : Cool s g) : T s (f-g) = T s f - T s g := by
  have h (R : Y →L[ℝ] ℝ) i j : P s (f-g) R i j = P s f R i j - P s g R i j := by
    have he : (fun x => R ((f-g) x)) = (fun x => R (f x)) - (fun x => R (g x)) :=
      funext fun _ => map_sub R ..
    rw [P, he, pot_sub (hf.map R) (hg.map R)]
    rfl
  funext x
  apply Prod.ext
  · exact Matrix.ext fun i j => congrFun (h r0 i j) x
  · refine Matrix.ext fun i j => ?_
    change arm s (f-g) i j x = arm s f i j x - arm s g i j x
    unfold arm
    simp_rw [h, pd_sub (dd (hf.cp ..)) (dd (hg.cp ..))]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel

theorem b_sub (hf : Cool s f) (hg : Cool s g) : B s (f-g) = B s f - B s g := by
  have h x : (Change.jet (T s f - T s g) x).2 =
      (Change.jet (T s f) x).2 - (Change.jet (T s g) x).2 :=
    funext fun _ => pd_sub (dd hf.ct₁) (dd hg.ct₁)
  funext x
  rw [B, hf.t_sub hg]
  apply Prod.ext
  · exact Prod.ext rfl (smul_sub ..)
  · change s.w x • _ = _
    rw [h, smul_sub]
    rfl

theorem t_eq (hf : Cool s f) (hg : Cool s g) {r} (he : EqOn f g (zone s r)) :
    EqOn (T s f) (T s g) (zone s r) := by
  intro x hx
  have hp R i j : P s f R i j =ᶠ[𝓝 x] P s g R i j :=
    (pot_eq (hf.map R) (hg.map R) (fun _ hy => congrArg R (he hy)) i j).eventuallyEq_of_mem
      ((zone_open ..).mem_nhds hx)
  have hd R i j l := ((hp R i j).pd l).eq_of_nhds
  apply Prod.ext
  · exact Matrix.ext fun i j => (hp r0 i j).eq_of_nhds
  · refine Matrix.ext fun i j => ?_
    change arm s f i j x = arm s g i j x
    simp only [arm, hd]

end Cool

theorem T_symm (s f) : IsSymm (T s f) := by
  have h R i j : P s f R j i = P s f R i j := pot_symm ..
  intro x
  refine ⟨.ext (fun i j => congrFun (h r0 i j) x), .ext (fun i j => ?_)⟩
  change arm s f j i x = arm s f i j x
  unfold arm
  exact Finset.sum_congr rfl fun l _ => by rw [add_comm, h (ri l) i j]

theorem T_zero (s) : T s 0 = 0 := by
  simpa using (Cool.t_sub (s := s) .zero .zero)

theorem B_zero (s) : B s 0 = 0 := by
  simpa using (Cool.b_sub (s := s) .zero .zero)

theorem first_congr (s : Side) {u v : Pair} {x} (h : u =ᶠ[𝓝 x] v) :
    s.first u x = s.first v x := by
  have h1 : fst u =ᶠ[𝓝 x] fst v := h.mono fun _ hy => congrArg Prod.fst hy
  have hd : (Change.jet u x).2 = (Change.jet v x).2 :=
    funext fun i => (h1.pd i).eq_of_nhds
  rw [first, first, h.eq_of_nhds, hd]

theorem Cool.b_eq (hf : Cool s f) (hg : Cool s g) {r} (he : EqOn f g (zone s r)) :
    EqOn (B s f) (B s g) (zone s r) :=
  fun _ hx => first_congr s ((hf.t_eq hg he).eventuallyEq_of_mem ((zone_open ..).mem_nhds hx))

end

variable {k : ℕ} {A : Hy ℝ}

private theorem j_sq {u : Hy (X → Mat 3 3)}
    (h : ∀ i j, J k A (fun z => u z i j)) : J k A u := by
  let v : Hy (X → Sq) := u
  exact (show J k A v from .pi fun i => .pi (h i))

theorem system_gain {f : Hy Source} {n : Hy ℕ}
    (hc : Ev (Cool s f)) (hf : Paid s k (k+n+3) A f) :
    Paid s k (k+n+3) (A / (n+2)) (B s f) ∧ Paid s k (k+n+2) (A / (n+2)) (T s f) := by
  let a : Hy ℝ := A / (n+2)
  have hu : Paid s k (k+n+3) a (fst (T s f)) :=
    fun x hx => j_sq fun i j =>
      pot_gain (hc.mono fun h => h.map r0) (hf.map r0) i j x hx
  have hp R i j l : Paid s k (k+n+2) a (pd l (P s f R i j)) :=
    pot_pd_gain (hc.mono fun h => h.map R) (hf.map R) i j l
  have hv : Paid s k (k+n+2) a (snd (T s f)) := by
    intro x hx
    refine j_sq fun i j => ?_
    change J k _ (fun z => arm s f i j (tile s x z))
    unfold arm
    exact JetAt.sum fun l _ =>
      ((hp _ _ _ _ x hx).add (hp _ _ _ _ x hx)).sub (hp _ _ _ _ x hx)
  constructor
  · intro x hx
    have hd : J k (a * d s x ^ (k+n+2))
        (roll s x (fun y => (Change.jet (T s f) y).2)) :=
      .pi fun l => j_sq fun i j => (hp r0 i j l x hx).congr
        (hc.mono fun h => .of_forall fun _ => h.dentry ..)
    have he : d s x * (a * d s x ^ (k+n+2)) ≲[Budget.base] a * d s x ^ (k+n+3) :=
      .of_ev_eq (.of_forall (by intro; ring))
    exact ((hu x hx).prodMk ((hx.jw.smul (hv x hx) (.const _)).mono he)).prodMk
      ((hx.jw.smul hd (.const _)).mono he)
  · have hu' := hu.weaken (l := k+n+2) (.of_forall (Nat.le_succ _))
    exact fun x hx => (hu' x hx).prodMk (hv x hx)

theorem system_fast {f : Hy Source} (hc : Ev (Cool s f)) (hf : Fast s k A f) :
    Fast s k A (B s f) ∧ Fast s k A (T s f) := by
  have ha (p : ℕ) : A / (p+2) ≲[Budget.base] A :=
    .trans (.of_ev_eq (.of_forall (div_eq_mul_inv ..))) (.mul_right .rfl (.const _))
  constructor
  · intro p
    exact ((system_gain hc (n := p) (hf _)).1.mono (ha p)).weaken (.of_forall (by intro; omega))
  · intro p
    exact ((system_gain hc (n := p) (hf _)).2.mono (ha p)).weaken (.of_forall (by intro; omega))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial
