module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualSpiral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVDualShiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastAuxShiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualFacing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.IVDualLuster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Block
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Spectral estimates on disks

## Certificates at one and two radii

The wind bounds near an orderly loom allow returns at two radii:
the actual shop and a possibly smaller disk with the same
auxiliary stability. We work exclusively with a fixed loom.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

@[expose] public section

namespace Stabilization.Reflection
open Stabilization.Branching

open _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Bay

variable {I : Type} [Fintype I]

/-- A return problem on the disk of one radius. -/
abbrev tube (s : Side) (b : Bay) (P β : ℝ) (m : Machine I) : Return I :=
  ⟨m, b.port s, P, β⟩

variable [DecidableEq I]

structure Glass (s : Side) (b : Bay) (P β r : ℝ) (m : Machine I) : Prop where
  shiny : m.Shiny P 300000
  listens : m.delay.Listens (ball radius)
  frozen : (tube s b P β m).Frozen r

lemma Glass.fixed {s b P β r} {m : Machine I} (h : Glass s b P β r m) :
    (tube s b P β m).Fixed :=
  ⟨fun i hi t x hx => h.listens i hi t x (fun ha => hx (b.active s ha)), fun _ => rfl⟩

structure Mirror (s : Side) (b : Bay) (P β r : ℝ) (m : Machine I) : Prop where
  front : Glass s b P β r m
  back : Glass s.other b P β r m.dual

/-- Growth cut for reflection. -/
def Side.wick (s : Side) := -s.σ + 0.9

abbrev level : ℝ := (600000 : ℕ) - (100 : ℝ)

namespace Loom

/-- Main returns at a cut. -/
abbrev x (l : Loom) (s : Side) (P β : ℝ) := tube s s.here P β l.red

abbrev x' (l : Loom) (s : Side) (P β : ℝ) := tube s.other s.here P β l.red.dual

structure Polished (l : Loom) (s : Side) (P : ℝ) (b : Bay) (r : ℝ) : Prop where
  red {β} : s.wick ≤ β → Mirror s b P β r l.red
  aux (a : Aux) : Mirror s b P (-4) r (l.aux a)

/-- Everything needed from a station for spectral reflection. -/
structure Gold (l : Loom) (s : Side) (P : ℝ) : Prop extends l.Silver s P where
  here : l.Polished s P s.here level
  small : l.Polished s P .small level
  depleted (a : Aux) : (tube s s.here P (-4) (l.aux a)).past = ⊥
  collar {β v} (h : (l.x s P β).Raw 2 0 v) (z : Clear v) (t) :
    EqOn (v t) 0 (s.here.port s).out

end Loom
end Stabilization.Reflection

end

/-!
## Half-transport of the literal dual

Transpose the half-transport of the primal along reversed light rays.
Consequently the same rate bound works for the dual. Compare the
`Reversal` calculation in SB PRS for divergence-form waves.
-/

namespace SmoothBranching.Ha.Machine
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open _root_.Set SmoothBranching.WJ Stabilization.Branching.WJ Stabilization SmoothBranching.Cyl SmoothBranching.Gear Stabilization.Branching.Gear SmoothBranching.Bichar _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Subprincipal term -/

private lemma twice (a) : revMat (revMat a) = a := by
  rw [revMat_pull, revMat_pull, ← pull_mul, mul_revM_sq, pull_one]

private def diagFlip : Mat 4 4 ≃L[ℝ] Mat 4 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := revMat
      invFun := revMat
      left_inv := twice
      right_inv := twice
      map_add' := by intros; ext; simp [revMat, mul_add]
      map_smul' := by intros; ext; simp [revMat, mul_left_comm] }

private lemma pd_flip (i) (f : V 4 → Mat 4 4) (x) :
    pd i (revMat ∘ f) x = revMat (pd i f x) := by
  change fderiv ℝ (diagFlip ∘ f) x _ = _
  rw [diagFlip.comp_fderiv]
  rfl

private lemma div_dual (m : Machine I) (t x j) :
    LC.divAg m.dual.lc t x j = revSign j * LC.divAg m.lc (-t) x j := by
  have h : (fun z => (m.dual.lc.uncurry z).a) =
      revMat ∘ ((fun z => (m.lc.uncurry z).a) ∘ reversal) :=
    funext m.dual_a
  unfold LC.divAg
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_flip, pd_reversal, reversal_tx]
  simp only [revMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm (revSign i), ← mul_assoc, mul_assoc (revSign j), revSign_mul, mul_one]

private lemma remainder_dual (m : Machine I) (t x i) :
    LC.remainder m.dual.lc t x i =
      -(revSign i • (LC.remainder m.lc (-t) x i)ᵀ) := by
  rw [LC.remainder, div_dual]
  change revSign i • (LC.divAg m.lc (-t) x i • 1 - LC.remainder m.lc (-t) x i)ᵀ - _ = _
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    smul_sub, smul_smul, sub_sub_cancel_left]

omit [Fintype I] in
private lemma fiberRate (m : Machine I) (t : ℝ) (e : Phase) :
    LC.fiberRate m.lc.uncurry t e =
      (2 * ((m.lc t e.1).a *ᵥ cov m.g t e) 0)⁻¹ •
        (-∑ i, cov m.g t e i • LC.remainder m.lc t e.1 i) := by
  simp only [LC.fiberRate, LC.rate, Ground.uncurry_tx, LC.remainder, smul_sub,
    smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [dotProduct_comm, neg_sub, smul_sub, smul_smul]
  rfl

/-! ## Generator transposition -/

private def turn (k : V 4) := -revT k

private lemma turn_zero (k) : turn k 0 = k 0 := by simp [turn]

private lemma space (k) : sp (turn k) = -sp k := by rfl

private lemma act (a) (k) : a *ᵥ turn k = turn (revMat a *ᵥ k) := by
  unfold turn
  rw [Matrix.mulVec_neg, ← mulVec_revM, ← mulVec_revM, revMat_pull, pull,
    transpose_revM, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← mul_assoc, ← mul_assoc, mul_revM_sq, one_mul]

private lemma wave {a : Mat 4 4} (ha : Sliced a) (hb : Sliced (revMat a))
    {p} (hp : p ≠ 0) :
    wav a (-p) = turn (wav (revMat a) p) := by
  have h := wav_spec hb hp
  have hw : Wav a (turn (wav (revMat a) p)) :=
    ⟨by
      rw [turn, bil_neg_neg, ← mulVec_revM, ← bil_pull, ← revMat_pull, ← inv_revMat]
      exact h.null,
     by
      rw [act, turn_zero, ← inv_revMat]
      exact h.neg⟩
  simpa only [space, sp_wav] using (hw.eq ha).symm

variable {m : Machine I} {P : ℝ}

omit [Fintype I] [DecidableEq I] in
private lemma sliced (h : m.Layout) (z) : Sliced (m.g z) := by
  have a : GoodA (m.lc.uncurry z).a := h.good _ _
  refine ⟨a.1.inv, ?_⟩
  rw [g, mat_inv_inv a.1.det_ne, a.2]
  exact neg_lt_zero.mpr one_pos

omit [DecidableEq I] in
private lemma regular (h : m.Shiny P 2) (z) : Bichar.Regular m.g z :=
  ⟨h.lc.cd.contDiffAt.fst.matrix_inv (h.layout.good _ _).1.det_ne,
   .of_forall (sliced h.layout)⟩

local notation "flip" => Damping.reversePhase

private lemma transpose (h : m.Layout) (t : ℝ) (e : Phase) (hp : e.2 ≠ 0) :
    LC.fiberRate m.lc.uncurry (-t) (flip e) =
      (LC.fiberRate m.dual.lc.uncurry t e)ᵀ := by
  have hg : m.dual.g (tx t e.1) = revMat (m.g (tx (-t) e.1)) := by
    rw [dual_g, revMet, revT_tx, revMat_pull]
  have hc : cov m.g (-t) (flip e) = turn (cov m.dual.g t e) := by
    unfold cov
    rw [hg]
    exact wave (sliced h _) (hg ▸ sliced h.dual _) hp
  rw [fiberRate, fiberRate, hc, act, turn_zero, Matrix.transpose_smul,
    Matrix.transpose_neg, Matrix.transpose_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [remainder_dual, Matrix.transpose_smul, Matrix.transpose_neg,
    Matrix.transpose_smul, Matrix.transpose_transpose, smul_neg, smul_smul]
  have he (k) : turn k i = -(k i * revSign i) := by
    change -(reversal k i) = _
    rw [reversal_apply, mul_comm]
  rw [he, neg_smul]
  rfl

/-! ## Segment reversal -/

variable {K : Set (V 3)} {s t : ℝ} {e : Phase}

private lemma cross [ChangeAPI] (h : m.Shiny P 2) (hd : m.dual.Shiny P 2)
    (ht : Through m.dual.g (sp ⁻¹' K) s e t) :
    Through m.g (sp ⁻¹' K) (-s) (flip e) (-t) ∧
      ray m.g (-s) (flip e) (-t) = flip (ray m.dual.g s e t) := by
  refine Damping.through_reverse (fun z _ => ?_) ht
  refine ⟨regular hd _, regular h _, .of_forall fun y => ?_⟩
  change _ = pull (m.g (revT y)) (jacmat revT y)
  rw [dual_g, revMet, jac_revT]

private lemma deriv_half (h : m.Shiny P 2) (ht : Lives m.g s e t) :
    HasDerivAt (LC.transportHalf m.lc.uncurry s e)
      (LC.fiberRate m.lc.uncurry t (ray m.g s e t) * LC.transportHalf m.lc.uncurry s e t) t := by
  have hw : Tendsto (fun u => (s, e, u)) (𝓝 t) (𝓝 (s, e, t)) :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  exact LC.Along.deriv ((hw.eventually ht.eventually).mono fun _ hw =>
    ⟨hw, fun _ _ => h.lc.cd.continuous.snd.fst.continuousAt⟩)

private lemma deriv_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivAt f v (-t)) :
    HasDerivAt (fun u => f (-u)) (-v) t := by
  rw [← neg_one_smul ℝ]
  exact h.scomp t (hasDerivAt_id' _).neg

variable [ChangeAPI]

private lemma transport (h : m.Shiny P 2) (hd : m.dual.Shiny P 2)
    (ht : Through m.dual.g (sp ⁻¹' K) s e t) :
    (LC.transportHalf m.dual.lc.uncurry s e t)ᵀ =
      LC.transportHalf m.lc.uncurry (-t) (ray m.g (-s) (flip e) (-t)) (-s) := by
  let b := LC.transportHalf m.dual.lc.uncurry s e
  let f := LC.transportHalf m.lc.uncurry (-t) (ray m.g (-s) (flip e) (-t))
  let both := fun u => (b u)ᵀ * f (-u)
  have deriv (u) (hu : u ∈ uIcc s t) : HasDerivAt both 0 u := by
    have l := (ht.sub hu).lives
    obtain ⟨lu, he⟩ := cross h hd (ht.sub hu)
    have lt := (cross h hd ht).1
    have hdu := (deriv_half hd l).matrix_transpose.matrix_mul
      (deriv_neg <| deriv_half h (lt.changeStart lu).lives)
    rw [lt.lives.comp lu.lives, he, transpose h.layout u _ l.finish.2,
      Matrix.transpose_mul, mul_neg, mul_assoc, add_neg_cancel] at hdu
    exact hdu
  have hbth : both t = both s := by
    have hs := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (fun u hu => (deriv u hu).hasDerivWithinAt)
      (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hs
  simpa [both, b, f, LC.transportHalf_self] using hbth

private lemma thermal {v : ℝ} (h : m.Shiny P 2) (hd : m.dual.Shiny P 2)
    (ht : Thermal K m.lc v) : Thermal K m.dual.lc v := by
  obtain ⟨C, hC⟩ := ht
  refine ⟨C, fun s t e hst hl => ?_⟩
  rw [← Matrix.norm_transpose, transport h hd hl, show t-s = -s - -t by ring]
  exact hC _ _ _ (neg_le_neg hst) (cross h hd hl).1.rev

omit [ChangeAPI] in
private lemma sym_rev (a) : symbol (revMat a) = revMat (symbol a) := by
  rw [symbol, symbol, inv_revMat]
  ext
  simp [revMat, mul_left_comm]

public theorem Shiny.rated_dual [DualAPI] {v : ℝ} {g : Met} (h : m.Shiny P 4)
    (hr : Rated P K g m.lc v) : Rated P K (revMet g) m.dual.lc v := by
  have hd : m.dual.Shiny P 2 := h.dual le_rfl
  refine ⟨fun z hz => ?_, hd.period.lc, thermal (h.of_le (by decide)) hd hr.thermal⟩
  rw [dual_a, hr.principal _ (by simpa), revMet, ← revMat_pull, sym_rev]

end SmoothBranching.Ha.Machine

/-!
## Clearing the slightly larger disk

For the shrinking shop, if a mode vanishes on the reflection disk,
it vanishes on the entire shop. Zero propagates across the collar
because the flux is strictly outward. There are no delay interactions:
readings are supported on the small disk.
-/

section
namespace Stabilization.Reflection.Glass
open Stabilization.Branching

open _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ Bay
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]
variable {m : Machine I} {u v : Ground (I → ℝ)}
variable {P β r : ℝ}

public lemma on_small {s : Side} (hp : Profile 2 u) (hb : Bound s u) (hz : Clear u)
    (t) : EqOn (u t) 0 (home s).out :=
  agree hb (g := 0) (fun _ _ _ => rfl) hz
    ((hp.class (k := 2)).space (mem_univ t)).continuous continuous_const
    (hp.per t) (fun _ _ => rfl)

private lemma no_delay (h : m.delay.Listens (ball radius))
    (he : ∀ t, EqOn (u t) (v t) (ball radius)) :
    m.delay.act u = m.delay.act v := by
  have ho := (tor_ball radius).isOpen.preimage continuous_sp
  refine h.act_eq fun t x hx => ?_
  rw [← uncurry_tx u.j1, ← uncurry_tx v.j1, uncurry_j1, uncurry_j1]
  exact WJ.j1_congr ((ho.eventually_mem (by simpa)).mono fun _ h => he _ h)

variable [DecidableEq I]
variable (h : Glass .w .large P β r m)
include h

private lemma per : Function.Periodic m.g (tx P 0) := by
  intro z
  simp [Machine.g, uncurry, sp_add, h.shiny.period.lc _]

private lemma cd (z) : ContDiffAt ℝ 1 m.g z :=
  ((h.shiny.lc.cd.of_le (by norm_num)).contDiffAt.fst).matrix_inv
    (h.shiny.layout.good _ _).1.det_ne

variable [PanelAPI] [PDE.FinitePropagation]

variable (hf : Efflux m.g 1 (Icc 0.112 0.133))
include hf

private lemma cross (hu : Profile 2 u) (hv : Profile 2 v)
    (he : ∀ t, EqOn (u t) (v t) (ball radius))
    (ha : ∀ t, EqOn (m.raw u t) (m.raw v t) (ball 0.133))
    {x : V 4} (hx : rad (sp x) < 0.133) :
    u.uncurry x = v.uncurry x := by
  have hr : 0.112 < radius := lt_of_lt_of_le (by norm_num) radius_band.1
  by_cases hlow : rad (sp x) < radius
  · exact he _ (lens_active hlow)
  have dep := PanelAPI.depends_radial isLowerSet_univ (zero_lt_one.trans_le h.shiny.one) h.per
    (one_ne_zero) (show 0 ∉ Icc 0.112 (rad (sp x)) from fun h => by norm_num at h)
    (fun _ _ => (h.cd _).continuousAt.continuousWithinAt)
    (by
      simp only [one_mul]
      exact ⟨fun z hz => hf.sliced z ⟨hz.1, hz.2.trans hx.le⟩,
        fun z hz => hf.temporal z ⟨hz.1, hz.2.trans hx.le⟩⟩)
  refine congrArg Prod.fst (lc_unique dep (l := m.lc.uncurry) (fun _ _ => h.shiny.layout.good ..)
    h.shiny.lc.cd.continuous.continuousOn (fun _ _ => h.cd _)
    (fun _ _ => hu.cd.contDiffAt) (fun _ _ => hv.cd.contDiffAt) ?_ ?_ (x := x) ?_)
  · intro z hz
    have hi : rad (sp z) < 0.133 := by simpa using hz.2.2.trans_lt hx
    have e := ha (z 0) (mem_ball.mpr ((torRad_le _).trans_lt hi))
    rw [h.shiny.layout.raw_formula, h.shiny.layout.raw_formula, no_delay h.listens he] at e
    rw [← uncurry_j2, ← uncurry_j2]
    exact add_right_cancel e
  · intro z hz
    have h0 : rad (sp z) = 0.112 := by simpa using hz.2
    exact WJ.j1_congr ((lens_open.eventually_mem (h0.trans_lt hr)).mono fun _ hy =>
      he _ (lens_active hy))
  · exact ⟨trivial, by rw [one_mul]; exact ⟨hr.le.trans (not_lt.mp hlow), le_rfl⟩⟩

public lemma collar [RunAPI] [LabelAPI] {β'} (hu : (tube .w .large P β' m).Raw 2 0 u)
    (hz : Clear u) (t) : EqOn (u t) 0 (ball 0.133) := by
  have ze : m.raw 0 = 0 := (h.frozen.toBase.raw_eq Class.zero).trans (map_zero _)
  intro x hx
  obtain ⟨k, _, hk⟩ := torRad_cube x
  rw [← hu.profile.per t x k, ← uncurry_tx u]
  exact h.cross hf hu.profile (v := 0) ⟨contDiff_const, fun _ _ _ => rfl⟩
    (on_small hu.profile (bound_w _) hz) (by rw [ze]; exact hu.eqn)
    (by rw [sp_tx, ← hk]; exact mem_ball.mp hx)

end Stabilization.Reflection.Glass
end

/-!
## Polishing the mirrors

Thermal rating and dualization for the metric and auxiliary machines.
The radius can be smaller than the zone on which we have the wind
and damping bounds; in particular this does not require a new
trapping analysis at that radius.
-/

section
namespace Stabilization.Reflection.Loom
open Stabilization.Branching

open _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Gear Stabilization.Branching.Gear SmoothBranching.Micro Stabilization.Branching.Micro Bay
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

public structure Tempered (l : Loom) (s : Side) (P : ℝ) (k : ℕ) : Prop
    extends l.Orderly s P k where
  low : 600000 ≤ k
  zephyr : ∃ ν : ℝ, ν * k < 0.9 ∧ Zephyr P ν (met l.u) s.zone
  damped : l.scene.Damped P l.u s.zone
  out {b : Bay} : b.r ≤ s.here.r → Shop.Past (panelMet l.γ l.u) univ (fun _ => (b.port s).out)
  inner {b : Bay} : b.r ≤ s.here.r → Shop.Past (panelMet l.γ l.u) univ (b.port s).inner

variable {l : Loom} {s : Side} {P ν : ℝ} {k : ℕ}

private lemma minor (hn : ν * k < 0.9) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ k) :
    ν * x < 0.9 := by
  rcases le_total 0 ν with hv | hv
  · exact (mul_le_mul_of_nonneg_left h hv).trans_lt hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hv hx).trans_lt (by norm_num)

private lemma no_channel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j} {f : Ground E} (hp : Profile j f) (hs : footprint f ⊆ lens)
    (t x) (hx : x ∉ ball radius) : f t x = 0 := by
  obtain ⟨k, hk⟩ := exists_grid_cube x
  rw [← hp.per t x k]
  by_contra hn
  have ha := lens_active (hs (tx_mem_footprint hk hn))
  rw [sp_tx] at ha
  exact hx (((tor_ball radius).shift x k).mp ha)

private lemma reflected_eq (g) : reflected g = Cyl.revMet g := by
  funext x
  change pull (g (Cyl.revT x)) (jacmat Cyl.revT x) = _
  rw [Cyl.jac_revT]
  rfl

section

variable {I : Type} [Fintype I] [DecidableEq I] {m : Machine I}
variable {b : Bay} {v β : ℝ}

variable [PanelAPI] [TurnAPI] [LabelAPI] [Machine.ThermalAPI]

private lemma glass {i : Side} {g}
    (low : 600000 ≤ k) (hn : ν * k < 0.9)
    (hb : b.r ≤ s.here.r) (hv : v + 0.9 ≤ β)
    (hz : Zephyr P ν g s.zone)
    (hr : Rated P s.zone g m.lc v)
    (hd : m.Shiny P (k-16)) (hf : m.Fit (b.port i))
    (hs : m.delay.Listens (ball radius)) :
    Glass i b P β (k-100) m := by
  have hk : 600000 ≤ (k : ℝ) := by exact_mod_cast low
  have he := hd.established (by unfold Machine.Hot; omega)
    (r := k-100) (by unfold Machine.threshold; linarith only [hk])
    (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  have hc (j : ℝ) (hj : |j - 1/2| ≤ k) : m.Cold (b.port i) P j β :=
    hf.shop.cold_panel (fun _ hx => s.manages (le_trans (b.covers i hx) hb))
      (hz.cold hr (Machine.realizes ⟨he.region, he.w_periodic⟩ (fun _ _ _ => rfl))
        ((add_lt_add_right (minor hn (abs_nonneg _) hj) _).trans_le hv))
  exact ⟨hd.of_le (by omega), hs, ⟨he, hf, fun _ => rfl, b.accepts i⟩,
    hc _ (by rw [abs_le]; constructor <;> linarith only [hk]),
    hc _ (by rw [abs_le]; constructor <;> linarith only [hk])⟩

variable [Bichar.ChangeAPI] [ZephyrAPI] [Machine.DualAPI]

private lemma mirror (h : l.Tempered s P k) (hn : ν * k < 0.9)
    (hz : Zephyr P ν (met l.u) s.zone)
    (hb : b.r ≤ s.here.r) (hv : v + 0.9 ≤ β)
    (hr : Rated P s.zone (met l.u) m.lc v)
    (hd : m.Shiny P (k-14)) (he : m.g = panelMet l.γ l.u)
    (hs : ∀ i, footprint (m.delay.sensor i) ⊆ lens)
    (ht : ∀ i, footprint (m.delay.sender i) ⊆ lens) :
    Mirror s b P β (k-100) m := by
  have hk := h.low
  have ha : m.delay.Listens (ball radius) :=
    fun i hi => no_channel (hd.sensor i hi) (hs i)
  have hc i hi := no_channel (hd.sender i hi) (ht i)
  have hf : m.Fit (b.port s) :=
    ⟨b.good s, he.symm ▸ h.out hb, he.symm ▸ h.inner hb,
      fun i hi _ _ hx => hc i hi _ _ (b.not_active hx)⟩
  have hz' := hz.reverse
  rw [reflected_eq] at hz'
  exact
    ⟨glass hk hn hb hv hz hr (hd.of_le (by omega)) hf ha,
     glass hk hn hb hv hz' ((hd.of_le (by omega)).rated_dual hr)
       (hd.dual (by omega))
       (hd.dual_fit (by omega) hf (b.good _) (b.facing _)
         (fun i hi _ _ hx => ha i hi _ _ fun hy => hx (b.active _ hy)))
       (fun i hi _ _ hx => Prod.ext (hc i hi _ _ hx) rfl)⟩

end

namespace Tempered

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

variable (h : l.Tempered s P k)
include h

private lemma station : PB.Station l.scene l.u k P :=
  ⟨h.shape, h.period, h.profile, h.periodic, -s.σ,
    by cases s <;> norm_num [Side.σ, Side.ch, Cyl.Ch.sgn],
    by rw [neg_neg, h.paint]⟩

private lemma label : Label l.scene P k l.u :=
  h.station.label h.one ((by decide : 300000 ≤ 600000).trans h.low) le_rfl

private lemma season : Season l.scene P l.u s.zone :=
  have hk := h.low
  ⟨h.shape.of_le (by exact_mod_cast show 2 ≤ k by omega), h.period,
   h.profile.class.of_le (by omega), h.periodic, s.compact⟩

private lemma shiny [Machine.ThermalAPI] : l.red.Shiny P (k-14) := by
  have hh : Hub l.γ P ⟨(home s).full, l.scene, l.u⟩ k :=
    ⟨h.one, ⟨fun _ => rfl, h.period, h.periodic⟩, h.shape, h.label.iso, h.label.per,
     ⟨Shop.good_full, Shop.past_empty, fun _ _ hx => hx⟩,
     ⟨1, one_pos, fun _ _ _ => Shop.past_univ⟩⟩
  exact hh.shiny ((by decide : 500100 ≤ 600000).trans h.low)

private lemma sensors : l.scene.sensors ⊆ lens := by
  rw [Scene.sensors, h.paint, Paint.basic, footprint_zero, union_empty]
  exact fun _ hx => h.locus (.inl hx)

private lemma senders : l.scene.senders ⊆ lens := by
  rw [Scene.senders, h.paint, Paint.basic, footprint_zero, union_empty]
  exact fun _ hx => h.locus (.inr hx)

variable [ClipAPI]

private lemma clip_match : MatchClip l.γ l.scene l.u :=
  ClipAPI.match_ready h.ready (fun _ _ => trivial)

private lemma lc : l.red.lc = l.scene.lc l.u :=
  funext fun _ => funext fun _ => h.clip_match.lc (h.ready _ _ trivial)

private lemma aux_lc (a) : (l.aux a).lc = l.scene.auxLC a l.u :=
  funext fun _ => funext fun _ => h.ready.windLC (fun _ _ => trivial) _ _ trivial

private lemma raw (v) : l.red.raw v = l.scene.dF l.u v := by
  funext t x
  have he := h.clip_match.deval (v := v) (ξ := 0) (h.ready t x trivial)
  rw [Machine.raw_simple_pb rfl rfl]
  refine (Doctrine.deval_split v ?_).symm.trans he
  exact (ClipAPI.regular _).smooth _

variable [RegAPI] [LabelAPI]

private lemma aux_shiny (a) : (l.aux a).Shiny P (k-14) :=
  have hk := h.low
  h.label.auxShiny _ a (by omega)

variable [Machine.ThermalAPI]

public lemma silver (hv : l.Vacuum s) : l.Silver s P :=
  have hk := h.low
  ⟨h.lower (by omega), fun _ => ClipAPI.safe_good (h.ready _ _ trivial), hv,
   h.shiny.of_le (by omega), fun a => (h.aux_shiny a).of_le (by omega), h.raw,
   fun _ _ => funext fun _ => funext fun _ =>
     h.ready.windRaw (fun _ _ => trivial) _ _ _ trivial⟩

variable [PanelAPI] [TurnAPI] [Bichar.ChangeAPI]
variable [ZephyrAPI] [Machine.DualAPI] [ThermostatAPI] [ThermalLaw]

public theorem polished {b : Bay} (hb : b.r ≤ s.here.r) :
    l.Polished s P b (k-100) := by
  obtain ⟨ν, hn, hz⟩ := h.zephyr
  have hk := h.low
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast show 1 ≤ k by omega
  obtain ⟨hd, hc, hx⟩ := h.season.rates h.damped.dry
    (v := -s.σ) (by rw [neg_neg, h.paint]) hz
    (by linarith only [minor hn zero_le_one hk'])
    (by cases s <;> norm_num [Side.σ, Side.ch, Cyl.Ch.sgn])
    (by cases s <;> norm_num [Side.σ, Side.ch, Cyl.Ch.sgn])
  rw [← h.lc] at hd
  constructor
  · intro β hv
    let d := (clip l.γ).duty l.scene l.u
    exact mirror h hn hz hb hv hd h.shiny rfl
      (fun i => (d.delay_sensor_subset _ i).trans h.sensors)
      (fun i => (d.delay_sender_subset _ i).trans h.senders)
  · intro a
    refine mirror h hn hz hb (v := -30) (by norm_num) ?_ (h.aux_shiny a)
      (by cases a <;> rfl) ?_ ?_
    · rw [h.aux_lc]
      cases a
      · exact hc
      · exact hx
    · exact fun i _ hi => h.locus (.inl (a.sensors hi))
    · exact fun i _ hi => h.locus (.inr (a.senders hi))

end Tempered

end Stabilization.Reflection.Loom
end

/-!
## Using the spectral stations

The base hypotheses on the expanding station give both primal and
dual spectral bounds (`FacingAPI`). On vacuum stations with armor in
both orientations we have the full certificates for reflection.
-/

section
namespace Stabilization
open Stabilization.Branching

open Stabilization.Reflection _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Gear Stabilization.Branching.Gear

local notation "U" => Ground (Ten ℝ)

public abbrev East.loom (γ : ℕ) (s : Setup) (u : U) : Loom := ⟨γ, s.expand 0, u⟩

public abbrev West.loom (γ : ℕ) (s : Setup) (u : U) : Loom := ⟨γ, s.shrink, u⟩

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : U}

private lemma breeze {ν : ℝ} (lo : 600000 ≤ k) (hi : 10 * k ≤ 8 * θ.S)
    (hν : ν < 1.1 / θ.S) : ν * k < 0.9 := by
  have hs : 0 < (θ.S : ℝ) := by exact_mod_cast show 0 < θ.S by omega
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  apply (mul_le_mul_of_nonneg_right hν.le hk).trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
  have : 10 * (k : ℝ) ≤ 8 * (θ.S : ℝ) := by exact_mod_cast hi
  linarith

variable [PanelAPI] [ClipAPI]

private lemma east (h : East.Base θ γ P k s u) :
    (East.loom γ s u).Tempered .e P k := by
  have g := PB.stationE h.hall
  obtain ⟨ν, hν, hz⟩ := h.zephyr
  refine ⟨⟨h.one, g.shape, g.period, g.profile, g.periodic, h.ready, rfl, h.no_alloc, ?_⟩,
    h.low, ⟨ν, breeze h.low h.high hν, hz⟩, h.damped, fun _ => Shop.past_univ, ?_⟩
  · intro x hx
    exact (lt_radF_iff (a := 0.130) (by norm_num) (by norm_num)).mp
      (lt_trans (by norm_num) (h.hall.studio.setup.supp hx).1)
  · intro b hb
    cases b
    · exact (PB.harborE h.hall.studio (fun t _ => g.profile.per t)
        (b := 0.130) ⟨by norm_num, by norm_num⟩ (fun _ _ _ => h.ready _ _ trivial)).inlet
    · have := (show 0.133 ≤ Reflection.radius from hb).trans radius_band.2
      norm_num at this

private lemma flux (h : West.Base θ γ P k s u) (hr : Ready γ univ u) :
    Efflux (panelMet γ u) 1 (Icc 0.112 0.133) :=
  PanelAPI.efflux_panel (fun _ _ _ => hr _ _ trivial)
    ⟨fun _ _ => (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (hr _ _ trivial)),
     fun _ hx => by rw [one_smul]; exact h.hall.out _ hx⟩

private lemma west (h : West.Base θ γ P k s u) (hi : 10 * k ≤ 8 * θ.S)
    (hr : Ready γ univ u) : (West.loom γ s u).Tempered .w P k := by
  have g := PB.stationI h.hall
  obtain ⟨ν, hν, hz⟩ := h.zephyr
  refine ⟨⟨h.one, g.shape, g.period, g.profile, g.periodic, hr, rfl, h.hall.setup.no_alloc, ?_⟩,
    h.low, ⟨ν, breeze h.low hi hν, hz⟩, h.damped, ?_, fun _ => Shop.past_empty⟩
  · exact fun _ hx => lt_of_lt_of_le (h.hall.setup.supp hx) radius_band.1
  · intro b _
    have sub : {b.r} ⊆ Icc (0.112 : ℝ) 0.133 :=
      singleton_subset_iff.mpr ⟨le_trans (by norm_num) b.band.1, b.band.2⟩
    have f := flux h hr
    exact PanelAPI.past_ball b.pos b.half (PB.panel_per _ (fun t _ => g.profile.per t))
      ⟨fun z hz => f.sliced z (sub hz), fun z hz => f.temporal z (sub hz)⟩

variable [RegAPI] [LabelAPI] [TurnAPI] [Machine.ThermalAPI]
  [Bichar.ChangeAPI] [ZephyrAPI] [Machine.DualAPI] [ThermostatAPI] [ThermalLaw]

public theorem East.facingAPI : FacingAPI where
  facing := Bay.small.facing .e
  dual_frozen h _ lo :=
    ((east h).polished le_rfl |>.red
      ((by norm_num [Side.wick, Side.σ, Side.ch, Cyl.Ch.sgn] : Side.e.wick ≤ -0.1).trans lo)).back.frozen

public theorem East.Stable.gold [East.BaseAPI] (h : East.Stable θ γ P 600000 s u)
    (hv : (East.loom γ s u).Vacuum .e) :
    (East.loom γ s u).Gold .e P :=
  have g := east h.toBase
  have p := g.polished le_rfl
  ⟨g.silver hv, p, p, h.auxPast, fun h z => Glass.on_small h.profile h.safe z⟩

public theorem West.Stable.gold [West.BaseAPI] [PDE.FinitePropagation] [RunAPI]
    (h : West.Stable θ γ P 600000 s u) (hi : 10 * 600000 ≤ 8 * θ.S)
    (hr : Ready γ univ u) (hv : (West.loom γ s u).Vacuum .w) :
    (West.loom γ s u).Gold .w P :=
  have g := west h.toBase hi hr
  have p := g.polished le_rfl
  ⟨g.silver hv, p, g.polished Side.w.here.low, h.auxPast,
    (p.red le_rfl).front.collar (flux h.toBase hr)⟩

end Stabilization
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.facingAPI

end

end OAI.MathematicalPhysics.VacuumCollapse
