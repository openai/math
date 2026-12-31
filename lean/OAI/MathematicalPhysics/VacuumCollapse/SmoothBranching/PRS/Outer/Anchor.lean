module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksOuterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftTwin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.StartCylinder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door.Pattern
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Twin cap anchor

Identify two full disks on the stationary box (`Box`). Each disk,
in its corresponding chamber, stays on that side of the launch seam;
this lets us place it in the corresponding Sleeve's strip. Far
from the center the disk runs along the launch seam itself.
Thus these disks are valid inputs to the cut extension across the
whole passage.

The cap completion (including compactification), lift and anchoring
now work on both sides as in Sphere.Caps, giving `OuterAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere DeckStat Cyl Sphere.Caps Bichar Set Filter
open Box (speed speed_pos)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
open Real (exp log)

sb_fix_matrix

structure Anchor where
  S : Box
  B : ℝ

namespace Anchor

variable (A : Anchor) (i : Side)

abbrev disk : Disk := ⟨A.B,i⟩

def ref (r : ℝ) := (A.disk i).point r (1 : SO).ang

def loc (r : ℝ) := A.S.loc (flipSide i) (A.ref i r)

def cut : Cut where
  y r := (A.loc i r).2
  s r :=
    if 0 < r then (A.loc i r).1
    else centerTime (A.S.C (flipSide i)) speed r

abbrev panel := A.S.panel (flipSide i)
abbrev mid := A.S.p.m (flipSide i)
abbrev scale := A.S.C (flipSide i)

def disks : Disks where
  toMarks := marks A.S.p
  B := A.B
  a := 0
  τ := -log 8 - offset A.S.p false
  cut := A.cut
  P := A.panel
  c _ := speed⁻¹

structure Ready : Prop extends A.S.Valid where
  large : 2 < A.B
  live : A.S.p.Live
  upright : A.disks.pat.Upright (met A.S.g)

variable {r : ℝ}

lemma sign : -i.sign = Box.sign (flipSide i) := by
  cases i <;> simp [Side.sign, Box.sign, flipSide]

lemma coords (p : 0 < r) : (A.cut i).coords r = A.loc i r :=
  Prod.ext (ite_eq_left p) rfl

lemma ne (p : 0 < r) : sp (A.ref i r) ≠ 0 := by
  rw [ref, Disk.point, sp_tx]
  exact ray_ne p (SO.rad_ang 1)

namespace Ready
open SmoothBranching.Extensions
open scoped DecArith RealArith

variable {A} (h : A.Ready)
include h

lemma B_pos : 0 < A.B := zero_lt_two.trans h.large

/-! ## Disk location -/

lemma ref_loc (p : 0 < r) :
    (A.panel i).atFrame (A.loc i r) 1 = A.ref i r := by
  have d : dir (sp (A.ref i r)) = (1 : SO).ang := by
    rw [ref, Disk.point, sp_tx, dir_smul p, dir, SO.rad_ang, inv_one, one_smul]
  have e := h.point_loc (flipSide i) (A.ne i p)
  rw [d] at e
  exact e

lemma slice (p : 0 < r) (θ : V 3) (u : rad θ = 1) :
    (A.panel i).point ((A.cut i).coords r) θ =
      i.chart A.disks.pat (tx 0 (r • θ)) := by
  obtain ⟨g,rfl⟩ := SO.exists_ang u
  rw [A.coords i p]
  change (A.panel i).atFrame (A.loc i r) g =
    (A.disk i).i.chart (A.disk i).pat _
  rw [(A.disk i).chart p u, ← mul_one g, panel, A.S.radial,
    h.ref_loc i p, ref, Disk.point, SO.spin_mulVec_tx, Matrix.mulVec_smul, ← SO.ang_mul]
  rfl

lemma mid_le (p : 0 < r) : (A.loc i r).2 ≤ A.mid i := by
  rw [mid, ← h.atFrame_le _ _ 1, h.ref_loc i p, ref, Disk.point, tx_zero,
    Disk.time, ← sign]
  change -i.sign * (i.sign * _) ≤ 0
  cases i <;> simp [Side.sign, Real.smoothTransition.nonneg]

lemma lt (p : 0 < r) : (A.loc i r).2 < A.S.top (flipSide i) :=
  (h.mid_le i p).trans_lt (h.mid_lt_top _)

lemma cd (p : 0 < r) : ContDiffAt ℝ ∞ (A.loc i) r := by
  have j : ContDiffAt ℝ ∞ (A.ref i) r :=
    (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp r
      (contDiffAt_const.sub (contDiffAt_id.div_const _)))).tx
        (contDiffAt_id.smul contDiffAt_const)
  exact (h.loc_cd (A.ne i p) (h.lt i p)).comp r j

lemma identifies (z : ℝ × ℝ) (eq : (A.panel i).atFrame z 1 = A.ref i r) :
    A.loc i r = z := by rw [loc, ← eq]; exact h.loc_atFrame _ _ _

lemma plateau (g : 2 * A.B < r) :
    (A.cut i).coords r =
      (-log 8 - offset A.S.p (flipSide i) - log r, A.mid i) := by
  have p := (mul_pos zero_lt_two h.B_pos).trans g
  rw [A.coords i p]
  apply h.identifies
  have t : (A.disk i).time r = 0 := by
    rw [Disk.time, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ h.B_pos).mpr g.le)), mul_zero]
  have v := h.R_pos (h.mid_lt_top (flipSide i))
  rw [ref, Disk.point, t, panel, mid, h.atFrame_mid, offset,
    neg_sub, Real.exp_sub, Real.exp_log p,
    Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log v, smul_smul]
  congr 2
  field_simp
  norm_num

/-! ## The center -/

lemma center_point (p : 0 < r) (q : centerHeight speed r ≤ -3.7)
    (s f : ℝ) (e : exp (-s) = f * (A.scale i * (1 + r/speed))) (g : SO) :
    (A.panel i).atFrame (s,centerHeight speed r) g = tx (i.sign * f) ((r*f) • g.ang) := by
  let j := flipSide i
  let y := centerHeight speed r
  have lag := lag_formula speed_pos p (h.lag_core j q)
  have w := speed_pos
  have rad : A.S.radius j y = r := by
    rw [h.radius_core _ q, centerHeight, sub_sub_cancel]
    field_simp
  have t : exp (-(s + A.S.lag j y)) = f := by
    rw [neg_add, ← sub_eq_add_neg, Real.exp_sub,
      div_eq_iff (Real.exp_pos _).ne', lag]
    exact e
  rw [panel, A.S.atFrame, Box.into_speed, h.portal_time, Portal.sp_atFrame]
  · change exp (-(s + A.S.lag j y)) • tx _ (A.S.radius j y • _) = _
    rw [t, rad, ← tx_smul, ← sign i, neg_neg, smul_smul,
      mul_comm f r, mul_comm f]
  · rw [h.portal_rad]
    exact h.radius_core_le _ q

omit h in
lemma lt_core : ∀ᶠ r in 𝓝[>] (0 : ℝ), centerHeight speed r ≤ -3.7 := by
  filter_upwards [Ioc_mem_nhdsGT (div_pos speed_pos (by norm_num : (0:ℝ) < 4))] with _ k
  rw [centerHeight, sub_le_comm, le_div_iff₀ k.1]
  darith [k.1,k.2]

lemma loc_center : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    A.loc i r = (centerTime (A.scale i) speed r, centerHeight speed r) := by
  filter_upwards [Ioc_mem_nhdsGT h.B_pos, lt_core] with r k q
  apply h.identifies
  have t : (A.disk i).time r = i.sign := by
    have u : 1 ≤ 2 - r/A.B := by rarith [(div_le_one h.B_pos).mpr k.2]
    rw [Disk.time, Real.smoothTransition.one_of_one_le u, mul_one]
  rw [h.center_point _ k.1 q _ 1]
  · rw [ref, Disk.point, t, mul_one, mul_one]
  · rw [one_mul, centerTime, neg_neg,
      Real.exp_log (mul_pos (h.C_pos _) (add_pos one_pos (div_pos k.1 speed_pos)))]

lemma central :
    Central (A.cut i) i (A.panel i) (Iic (A.mid i)) (A.scale i) speed where
  pos := h.C_pos _
  speed := speed_pos
  time := by
    filter_upwards [eventually_nhdsWithin_iff.mp (h.loc_center i)] with r k
    by_cases p : 0 < r
    · exact (ite_eq_left p).trans (congrArg Prod.fst (k p))
    · exact ite_eq_right p
  height := (h.loc_center i).mono fun _ k => congrArg Prod.snd k
  point := by
    filter_upwards [h.loc_center i, lt_core, self_mem_nhdsWithin] with r k q p
    refine ⟨?_, fun s f e θ u => ?_⟩
    · exact (congrArg Prod.snd k).ge.trans (h.mid_le i p)
    · obtain ⟨g,rfl⟩ := SO.exists_ang u
      exact h.center_point i p q s f e g

/-! ## Panel data -/

omit h in
lemma le_inf {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma shows {n : ℕ} {t : ℝ × ℝ} (y : t.2 < A.S.top (flipSide i)) :
    A.disks.model.Shows n univ (met A.S.g) (A.S.B ^ 2) i (A.panel i) t where
  regular u := (h.regular y u).of_le le_inf
  mem _ := by simp
  view u := by
    rw [sign]
    change View _ _ _ (((exp t.1 * (A.S.p.rad (flipSide i)).R t.2)^2)⁻¹) _
    rw [← inv_pow, mul_inv, ← Real.exp_neg, ← div_eq_mul_inv]
    exact h.view _ y u
  arc u := by
    rw [sign]
    refine ⟨_,rfl,?_,(h.arc _ y u).congr (fun z _ => ?_)⟩
    · simp [Box.B, Render.Gas.promote]
    · rw [Caps.Pair.field, Pulse.physical_f]
      exact congrArg _ ((h.pair.frozen _ _ y).pulse_f (t := t) z).symm

omit h in
lemma continuous_grid {S : Box} (v : S.Valid) (z : V 4) (nz : z ≠ 0) :
    ContinuousAt (met S.g) z :=
  EAlg.mat.continuous.continuousAt.comp (v.cont nz)

omit h in
lemma good {S : Box} (v : S.Valid) : Good S.g := by
  rw [← face_false S.g]
  exact (v.base false).good

lemma axis {x : V 4} (nx : x ≠ 0) (ex : sp x = 0) :
    ContinuousAt (met A.S.g) x ∧ Sliced (met A.S.g x) ∧ (A.S.B ^ 2) x = 0 := by
  obtain ⟨j,core⟩ := h.cover_axis nx ex
  refine ⟨continuous_grid h.toValid _ nx, good h.toValid _ nx, ?_⟩
  ext z
  simp [Box.B, Render.Gas.promote, h.root_core j (core _)]

lemma display (n : ℕ) :
    A.disks.model.Display n univ (met A.S.g) (A.S.B ^ 2) A.disks.P A.disks.c where
  slice i _ _ p := (lt_mem_nhds p).mono fun _ => h.slice i
  shows i r _ p := by
    have j : ((A.disks.model.cut i).coords r).2 < A.S.top (flipSide i) := h.lt i p
    exact (continuousAt_snd.eventually (gt_mem_nhds j)).mono fun _ => h.shows i
  pos _ := inv_pos.mpr speed_pos
  axis i _ := by
    have ne : i.sign ≠ 0 := by cases i <;> norm_num [Side.sign]
    filter_upwards [eventually_ne_nhds ne] with s k
    exact ⟨by simp, h.axis (fun e => k (by simpa using congrFun e 0)) (sp_tx ..)⟩
  center i _ := by
    filter_upwards [(h.central i).center_points] with _ e
    exact fun l => ⟨h.shows i (lt_of_le_of_lt (e l).1 (h.mid_lt_top _)), (e l).2⟩

/-! ## From disks to caps -/

lemma bright : ∃ z, 0 < z ∧ (A.S.p.rad false).f (A.S.p.m false) z ≠ 0 := by
  let q := A.S.q false (A.S.p.m false)
  have l := h.mid_lt_top false
  have qp : 0 < q := h.q_pos (h.c_lt_mid false) l
  obtain ⟨e,u,v⟩ := exists_between (h.pair.ehi_bounds false).1
  have ep : 0 < e := (Real.sqrt_nonneg _).trans_lt u
  let z := e + Real.sqrt (e^2 + 2*q)
  have zp : 0 < z := add_pos_of_pos_of_nonneg ep (Real.sqrt_nonneg _)
  have en : Radial.energy q z = e := by
    rw [Radial.energy, div_eq_iff zp.ne']
    dsimp only [z]
    rarith [Real.sq_sqrt (show 0 ≤ e^2 + 2*q by positivity)]
  refine ⟨z,zp, ((h.pair.gas _ _ l z zp).mpr ⟨h.live,.inl ?_⟩).ne'⟩
  change Radial.energy q z ∈ _
  rw [en]; exact ⟨u,v⟩

lemma cd_s (p : 0 ≤ r) : ContDiffAt ℝ ∞ (A.cut i).s r := by
  rcases p.eq_or_lt with e|p
  · rw [← e]; exact (h.central i).cd
  exact (h.cd i p).fst.congr_of_eventuallyEq ((lt_mem_nhds p).mono fun _ u => ite_eq_left u)

lemma disks_valid {n : ℕ} (hn : 2 ≤ n) :
    A.disks.Valid n univ (met A.S.g) (A.S.B ^ 2) where
  order := hn
  large := h.large
  radius := ⟨le_rfl,h.B_pos⟩
  upright := h.upright
  display := h.display n
  cd_s i _ r := (h.cd_s i (by cases i <;> exact r.1)).of_le le_inf
  cd_y i _ _ p := (h.cd i p).snd.of_le le_inf
  patch i _ _ p := h.mid_le i p
  neg i _ := (h.central i).neg
  center i _ := (h.central i).center_points.mono fun _ e l => (e l).1
  core i _ := (h.central i).center_cut
  mem := le_refl (A.S.p.m false)
  over := lt_trans (lt_trans (by norm_num) (h.pair.c_lower false)) (h.c_lt_mid false)
  bright := h.bright
  merge l := by
    refine ⟨h.plateau .past l, (h.plateau .future l).trans (Prod.ext ?_ rfl)⟩
    dsimp [disks,marks,flipSide]
    ring

end Ready

lemma eventual {S : Box} (h : S.Valid) (live : S.p.Live) :
    ∀ᶠ B in atTop, Ready ⟨S,B⟩ := by
  have e : Echo 1 S.g := fun x =>
    h.css (show 0 < (2:ℝ) ^ ((1 : ℕ) : ℤ) by positivity) x
  have u := Attach.Door.Pattern.upright_eventually
    (Ready.good h) (Ready.continuous_grid h) Nat.zero_lt_one e
  filter_upwards [eventually_gt_atTop (2:ℝ), u] with B l j
  exact ⟨h,l,live,j⟩

end Anchor

public theorem makeOuterAPI [CompletionAPI] [TwinLiftAPI] : OuterAPI where
  make {k n S} le high live moves := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+40 := ⟨n-40,by omega⟩
    filter_upwards [Anchor.eventual high.toValid live] with B ready
    obtain ⟨p,v,e,a⟩ := (ready.disks_valid high.order).exists_start (moves.route (by omega))
    obtain ⟨R,F,c⟩ := CompletionAPI.finish (by omega) v.toInner
    obtain ⟨P,t,g⟩ := TwinLiftAPI.lift (k := k) (by omega) (by omega) v c a
    exact ⟨P,t,g.trans e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Outer.makeOuterAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer
