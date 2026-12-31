module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage.StageRiser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Stage construction: assembling the panels

SB Xb2. Install joint metric and gas using the `Lamp` construction at each
point, with a choice of one of the panels and an angular frame. Use local
time checks (`Light`) for Cartesian temporality and orientation, then
compare frames to verify the data are realized in every panel and frame
throughout the overlap. Even on the exterior filler region we keep a panel
formulation; cut off the gas where we don't require transport.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Stage
open scoped DecArith RealArith
open Cyl World
open Real (exp log)

section
variable (S : Stage)

def lamp (x : V 4) : Lamp := ⟨S.g x, S.root x⟩

def fade (y : ℝ) := Riser.ramp (-1.8) (-1.5) (y / S.b)

def fI (t : ℝ × ℝ) (z : ℝ) := exp (-t.1) * S.shot.I.f t.2 z
def fE (t : ℝ × ℝ) (z : ℝ) := (exp (-t.1) * S.fade t.2) * S.shot.E.f t.2 z

def rE (t : ℝ × ℝ) (g : SO) := S.aE t * frost (S.E.atFrame t g)

def lampI (t : ℝ × ℝ) (g : SO) :=
  Lamp.make (S.I.atFrame t g) (S.I.frame t g) (S.qI t.2) (S.aI t) 1 (S.fI t)
def lampE (t : ℝ × ℝ) (g : SO) :=
  Lamp.make (S.E.atFrame t g) (S.E.frame t g) (S.qE t.2) (S.rE t g) (-1) (S.fE t)

abbrev SeenI (t : ℝ × ℝ) (g : SO) :=
  (S.lamp (S.I.atFrame t g)).Seen (S.I.atFrame t g) (S.I.frame t g)
    (S.qI t.2) (S.aI t) 1 (S.fI t)
abbrev SeenE (t : ℝ × ℝ) (g : SO) :=
  (S.lamp (S.E.atFrame t g)).Seen (S.E.atFrame t g) (S.E.frame t g)
    (S.qE t.2) (S.rE t g) (-1) (S.fE t)

def pick (u : V 4) : SO := Function.invFun SO.ang (dir (sp u))

def axisE : Mat 4 4 := S.CE^2 • eta 4

open Classical in
def screen (x : V 4) : Lamp :=
  if sp x = 0 then
    if x 0 < 0 then ⟨EAlg.ten S.axisI, 0⟩
    else if 0 < x 0 then ⟨EAlg.ten S.axisE, 0⟩
    else ⟨0, 0⟩
  else if rad (sp (toI x)) ≤ rim then
    S.lampI (S.i.loc (toI x)) (pick (toI x))
  else
    S.lampE (S.e.loc (toE x)) (pick (toE x))

end

def theater : Kit :=
  ⟨fun S x => (S.screen x).metric, fun S x => (S.screen x).root⟩

abbrev Ready (S : Stage) (n : ℕ) := Prepared theater S n

variable {S : Stage} {n : ℕ} {t : ℝ × ℝ} {y : ℝ} {x u : V 4}

theorem Ready.screen_eq (h : S.Ready n) (x : V 4) : S.lamp x = S.screen x :=
  congrArg₂ Lamp.mk (congrFun h.g_eq _) (congrFun h.root_eq _)

theorem ang_pick (hu : sp u ≠ 0) : (pick u).ang = dir (sp u) :=
  Function.invFun_eq (SO.exists_ang (rad_dir hu))

/-! ## The frost-free region -/

private theorem frostRadius_pos : 0 < frostRadius := by
  unfold frostRadius; positivity

theorem frost_axis (h : sp x = 0) : frost x = 1 := by
  have e : x 1 = 0 := congrFun h 0
  simp [frost, e]

theorem no_frost [FrostAPI] (h : rad (sp u) ≤ 0.3) : frost (ofI u) = 1 := by
  by_cases hz : sp u = 0
  · exact frost_axis (by rw [sp_ofI, hz, smul_zero])
  apply FrostAPI.eq_one
  rw [← tx_sp u, ofI_tx _ hz, ← tx_smul, tx_zero, sp_tx,
    rad_smul, abs_of_pos (Real.exp_pos _), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let r := rI (sp u)
  let a := rad (sp u)
  have ha : 0 < a := rad_pos_iff.mpr hz
  have hq : Cyl.qI r ≤ exp r :=
    (sub_le_self _ (sub_nonneg.mpr (blend_le_one _))).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (blend_le_one _))
  apply (mul_le_mul_of_nonneg_left hq frostRadius_pos.le).trans
  have e : exp r = (8*a)^100 := by
    rw [← Real.exp_log (show 0 < 8*a by positivity), ← Real.exp_nat_mul]
    norm_num [r, rI, a]
  rw [frostRadius, e, div_mul_eq_mul_div, mul_assoc, ← mul_pow,
    show 1/4*(8*a) = 2*a by ring]
  have ha' : 2*a ≤ 1 := by darith [show a ≤ 0.3 from h]
  calc
    _ ≤ 1/8 * (2*a) / 100 := by
      gcongr
      exact pow_le_of_le_one (by positivity) ha' (by decide)
    _ ≤ a := by rarith [ha]

/-! ## Orientation -/

theorem face_view {c : Ch} {G : Fabric} {A B : Mat 4 4} {q r s σ : ℝ}
    (h : FrameEq (met G (place c u)) A q r)
    (he : A = jacmat (place c) u * B)
    (hv : View (back c G u) B q s σ)
    (ht : Sliced (met G (place c u)) ∧ (ori c G u).temporal (Pi.single 0 1)) :
    View (met G (place c u)) A q r σ := by
  obtain ⟨τ, w⟩ := h.exists_view ht.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (w.sign_sq.trans hv.sign_sq.symm) with e | e
  · exact e ▸ w
  have ho : (ori c G u).causal (τ • (B *ᵥ pack4 0 1 0)) := by
    rw [causal_ori, ← jacmat_mulVec, mulVec_smul, mulVec_mulVec, ← he]
    exact w.causal_y
  rw [e, ← single_pack4_one, mulVec_single_one] at ho
  have en : ((-σ) • B.col 1) 0 < 0 := by
    change (-σ) * B 0 1 < 0
    rw [neg_mul, neg_lt_zero]
    exact hv.orient
  have hp := ht.2 _ ho (fun e => ne_of_lt en (congrFun e 0))
  rw [single_dotProduct, one_mul] at hp
  exact (lt_asymm hp en).elim

private theorem rim_rad : rim = 0.125 := by norm_num [rim]

variable {g : SO}

def RadOK (B : V 4 → Mat 4 4) (u : V 4) :=
  (rad (sp u) ∈ Icc 0.112 0.14 ∨ rad (sp u) ∈ Icc 0.182 0.203) →
    (Cone.ofSlice (B u)).temporal (tx 0 (sp u))

variable [FrostAPI]

namespace Ready
variable (H : S.Ready n)
include H

section
omit [FrostAPI]

theorem chamberI (hr : S.radius t.2 ≤ 0.14)
    (he : FrameEq (met S.g (S.I.atFrame t g)) (S.I.frame t g) (S.qI t.2) (S.aI t)) :
    View (gi S.g (S.i.panel.atFrame t g)) (S.i.panel.frame t g)
      (S.qI t.2) (S.bI t.2) 1 ∧ RadOK (gi S.g) (S.i.panel.atFrame t g) := by
  have hr' : S.radius t.2 ≤ 0.141 := by darith [hr]
  have hy := H.tv_i hr'
  have hw : FrameEq (gi S.g (S.i.panel.atFrame t g)) (S.i.panel.frame t g)
      (S.qI t.2) (S.bI t.2) :=
    (H.reg_i hy g).frameEq_chamber he (by rw [scaleLog_i, bI_eq])
  have v := (H.ok_i hy).view hw (H.lagI_deriv hr').1 (H.lagI_deriv hr').2
  refine ⟨v, fun h => ?_⟩
  rw [H.sound_i.rad_atFrame, i_radius] at h
  rw [Portal.sp_atFrame]
  exact (H.ok_i hy).radial_temporal v (H.qI_pos (by rcases h with h | h <;> darith [h.1]) hy)
    (mul_pos (mul_pos zero_lt_one (H.dradius_pos hy)) (H.radius_pos _))

theorem chamberE (hr : 0.112 ≤ S.e.radius t.2)
    (he : FrameEq (met S.g (S.E.atFrame t g)) (S.E.frame t g) (S.qE t.2) (S.rE t g)) :
    View (ge S.g (S.e.panel.atFrame t g)) (S.e.panel.frame t g)
      (S.qE t.2) (S.bE t.2 * frost (S.E.atFrame t g)) (-1) ∧
    RadOK (ge S.g) (S.e.panel.atFrame t g) := by
  have hr' : 0.111 ≤ S.e.radius t.2 := by darith [hr]
  have hx := H.tv_e hr'
  have hw : FrameEq (ge S.g (S.e.panel.atFrame t g)) (S.e.panel.frame t g)
      (S.qE t.2) (S.bE t.2 * frost (S.E.atFrame t g)) :=
    (H.reg_e hx g).frameEq_chamber he
      (by rw [scaleLog_e, ← _root_.mul_assoc, bE_eq, rE])
  have v := (H.ok_e hx).view hw (H.lagE_deriv hr').1 (H.lagE_deriv hr').2
  refine ⟨v, fun h => ?_⟩
  rw [H.sound_e.rad_atFrame] at h
  rw [Portal.sp_atFrame]
  refine (H.ok_e hx).radial_temporal v ?_
    (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos zero_lt_one) (H.dradius_e_neg hx))
      (H.sound_e.pos _))
  rcases h with h | h
  · rw [e_radius] at h
    have hl := lt_sub_comm.mp hx
    have hu := H.tv_i (h.2.trans (by darith))
    have e := H.qE_match hl hu
    rw [sub_sub_cancel] at e
    rw [e]
    exact H.qI_pos (by darith [h.1]) hu
  · exact H.qE_rear ⟨h.1, by darith [h.2]⟩

theorem makeI (hr : S.radius t.2 ≤ rim)
    (h : S.lamp (S.I.atFrame t g) = S.lampI t g) :
    S.SeenI t g := by
  have hy := H.tv_i (hr.trans (by darith [rim_rad]))
  have he : FrameEq (S.lamp (S.I.atFrame t g)).mat (S.I.frame t g) (S.qI t.2) (S.aI t) := by
    rw [h]
    exact Lamp.frame_make (H.regI hy g).det (H.aI_pos hy)
  obtain ⟨v, ok⟩ := H.chamberI (by darith [hr, rim_rad]) he
  have er := (H.sound_i.rad_atFrame t g).le.trans hr
  have ht := light_i er v.sliced
    (fun h => ok (.inl ⟨by darith [h], by darith [er, rim_rad]⟩))
  rw [SeenI, h]
  apply Lamp.seen_make (S.atFrameI_ne t g)
  change View (S.lampI t g).mat _ _ _ _
  rw [← h]
  exact face_view (c := .i) he (H.frameI hy g) v ht

end

theorem makeE (hr : rim < S.e.radius t.2)
    (h : S.lamp (S.E.atFrame t g) = S.lampE t g) :
    S.SeenE t g := by
  have hx := H.tv_e ((show 0.111 ≤ rim by darith [rim_rad]).trans hr.le)
  have he : FrameEq (S.lamp (S.E.atFrame t g)).mat (S.E.frame t g) (S.qE t.2) (S.rE t g) := by
    rw [h]
    have pos : 0 < S.rE t g := mul_pos (H.aE_pos hx) (FrostAPI.pos _)
    exact Lamp.frame_make (H.regE hx g).det pos
  obtain ⟨v, ok⟩ := H.chamberE (by darith [hr, rim_rad]) he
  have er := hr.le.trans (H.sound_e.rad_atFrame t g).ge
  have ht := light_e er v.sliced
    (fun h => ok (.inl ⟨by darith [er, rim_rad], by darith [h]⟩))
  rw [SeenE, h]
  apply Lamp.seen_make (S.atFrameE_ne t g)
  change View (S.lampE t g).mat _ _ _ _
  rw [← h]
  exact face_view (c := .e) he (H.frameE hx g) v ht

omit [FrostAPI] in
theorem chosenI (hr : S.radius t.2 ≤ rim) (g : SO) : S.SeenI t g := by
  have hy := H.tv_i (hr.trans (by darith [rim_rad]))
  let k := pick (S.i.panel.atFrame t g)
  have ea : k.ang = g.ang :=
    (ang_pick (H.sound_i.sp_ne t g)).trans (H.sound_i.dir_atFrame t g)
  have ex : S.I.atFrame t k = S.I.atFrame t g :=
    congrArg (S.I.point t) ea
  have h : S.lamp (S.I.atFrame t k) = S.lampI t k := by
    have ne : sp (S.I.atFrame t g) ≠ 0 := by
      rw [atFrameI, sp_ofI]
      exact smul_ne_zero (Real.exp_ne_zero _) (H.sound_i.sp_ne t g)
    rw [ex, H.screen_eq, screen, ite_eq_right ne, atFrameI, toI_ofI, H.sound_i.rad_atFrame,
      i_radius, ite_eq_left hr, H.sound_i.loc_atFrame]
  have v := (H.makeI hr h).rel (H.regI hy k) ea
  rw [ex] at v
  exact v

theorem chosenE (hr : rim < S.e.radius t.2) (g : SO) : S.SeenE t g := by
  have hx := H.tv_e ((show 0.111 ≤ rim by darith [rim_rad]).trans hr.le)
  let k := pick (S.e.panel.atFrame t g)
  have ea : k.ang = g.ang :=
    (ang_pick (H.sound_e.sp_ne t g)).trans (H.sound_e.dir_atFrame t g)
  have ex : S.E.atFrame t k = S.E.atFrame t g :=
    congrArg (S.E.point t) ea
  have h : S.lamp (S.E.atFrame t k) = S.lampE t k := by
    have ne : sp (S.E.atFrame t g) ≠ 0 := by
      rw [atFrameE, ofE, sp_ofI, sp_switch]
      exact smul_ne_zero (Real.exp_ne_zero _) (H.sound_e.sp_ne t g)
    rw [ex, H.screen_eq, screen, ite_eq_right ne, atFrameE, toE_ofE, ofE, toI_ofI, sp_switch,
      H.sound_e.rad_atFrame, ite_eq_right (not_le.mpr hr), H.sound_e.loc_atFrame]
  have v := (H.makeE hr h).rel (H.regE hx k) ea
  rw [rE, ex] at v
  exact v

/-! ## Consistency across panels -/

section
omit [FrostAPI]

theorem fade_zero (h : y ≤ -1.8*S.b) : S.fade y = 0 :=
  Riser.ramp_zero (by darith) ((div_le_iff₀ H.b_pos).mpr h)

theorem fade_one (h : -1.5*S.b ≤ y) : S.fade y = 1 :=
  Riser.ramp_one (by darith) ((le_div_iff₀ H.b_pos).mpr h)

theorem fE_zero (h : t.2 ≤ -1.8*S.b) (z : ℝ) : S.fE t z = 0 := by
  rw [fE, H.fade_zero h, mul_zero, zero_mul]

theorem fE_eq (h : -1.5*S.b ≤ t.2) :
    S.fE t = fun z => exp (-t.1) * S.shot.E.f t.2 z := by
  funext z
  rw [fE, H.fade_one h, mul_one]

theorem match_f (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (z : ℝ) (hz : 0 < z) :
    S.fE (t.1 - S.shot.w t.2, S.Y - t.2) (2*S.qI t.2/z) = S.fI t z := by
  have hx : -1.5*S.b ≤ S.Y - t.2 := by darith [hu, H.h_nonneg, H.b_pos]
  have e : S.shot.E.f (S.Y - t.2) (2*S.qI t.2/z) = _ :=
    (H.double.matching _ hl hu).f z hz
  rw [H.fE_eq hx, fI]
  dsimp only
  rw [e, ← _root_.mul_assoc, ← Real.exp_add]
  rw [show -(t.1 - S.shot.w t.2) + -S.shot.w t.2 = -t.1 by ring]

end

theorem frostI (hy : t.2 < S.Y - S.h) (g : SO) :
    frost (S.I.atFrame t g) = 1 := by
  rw [atFrameI]
  exact no_frost (by rw [H.sound_i.rad_atFrame, i_radius]; darith [H.i_range hy])

theorem clean_rE (hr : S.e.radius t.2 ≤ 0.3) (g : SO) :
    S.rE t g = S.aE t := by
  rw [rE, atFrameE, ofE, no_frost, mul_one]
  rwa [sp_switch, H.sound_e.rad_atFrame]

theorem match_iff (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (g : SO) :
    S.SeenI t g ↔ S.SeenE (t.1 - S.shot.w t.2, S.Y - t.2) g := by
  have hq : 0 < S.qI t.2 := H.double.qI_pos _ hl hu
  rw [SeenI, SeenE, rE, ← H.atFrame_match hl hu, H.frostI hu, mul_one,
    H.qE_match hl hu, H.a_match hl hu, H.frame_match hl hu]
  constructor
  · intro w
    have v := w.swap hq (H.match_f hl hu)
    rwa [Matrix.mul_assoc, swapFrame_mul, Matrix.mul_one] at v
  · intro w
    rw [show (1 : ℝ) = - -1 by ring]
    apply w.swap hq
    intro z hz
    rw [← H.match_f hl hu _ (by positivity),
      show 2*S.qI t.2/(2*S.qI t.2/z) = z by field_simp]

theorem seenI (hy : t.2 < S.Y - S.h) (g : SO) : S.SeenI t g := by
  rcases le_or_gt (S.radius t.2) rim with hr | hr
  · exact H.chosenI hr g
  have hl := H.radius_mono.lt_iff_lt.mp
    (show S.radius S.c < S.radius t.2 by darith [H.radius_c, hr, rim_rad])
  rw [H.match_iff hl hy]
  exact H.chosenE (by rwa [e_radius, sub_sub_cancel]) g

theorem seenE (hx : t.2 < S.Y - S.c) (g : SO) : S.SeenE t g := by
  rcases lt_or_ge rim (S.e.radius t.2) with hr | hr
  · exact H.chosenE hr g
  rw [e_radius] at hr
  have hl := lt_sub_comm.mp hx
  have hy := H.tv_i (hr.trans (by darith [rim_rad]))
  have w := (H.match_iff (t := (t.1 + S.shot.w (S.Y-t.2), S.Y-t.2)) hl hy g).mp
    (H.chosenI hr g)
  rwa [add_sub_cancel_right, sub_sub_cancel] at w

/-! ## Global properties -/

inductive Spot (S : Stage) : V 4 → Prop where
| i (t : ℝ × ℝ) (hy : t.2 < S.Y - S.h) (g : SO) : Spot S (S.I.atFrame t g)
| e (t : ℝ × ℝ) (hx : t.2 < S.Y - S.c) (g : SO) : Spot S (S.E.atFrame t g)
| neg {x : V 4} (hx : x 0 < 0) (hz : sp x = 0) : Spot S x
| pos {x : V 4} (hx : 0 < x 0) (hz : sp x = 0) : Spot S x

omit [FrostAPI] in
theorem spot_ofI (u : V 4) : Spot S (ofI u) := by
  by_cases hz : sp u = 0
  · rw [← tx_sp u, hz, ofI_axis]
    exact .neg (by rw [tx_zero]; exact neg_neg_of_pos (Real.exp_pos _)) (sp_tx ..)
  rcases le_or_gt (rad (sp u)) rim with hr | hr
  · obtain ⟨g, he⟩ := H.sound_i.exists_atFrame hz
    have hy : S.radius (S.i.loc u).2 ≤ rim := (H.sound_i.radius_y hz).le.trans hr
    rw [← he, ← atFrameI]
    exact .i _ (H.tv_i (hy.trans (by darith [rim_rad]))) _
  · have hz' : sp (switch u) ≠ 0 := by rwa [sp_switch]
    obtain ⟨g, he⟩ := H.sound_e.exists_atFrame hz'
    have hx : rim ≤ S.e.radius (S.e.loc (switch u)).2 :=
      le_trans (by rw [sp_switch]; exact hr.le) (H.sound_e.radius_y hz').ge
    rw [← switch_switch u, ← ofE, ← he, ← atFrameE]
    exact .e _ (H.tv_e (le_trans (by darith [rim_rad]) hx)) _

section
omit [FrostAPI]

theorem spot (hx : x ≠ 0) : Spot S x := by
  by_cases hi : x ∈ domI
  · exact ofI_toI hi ▸ H.spot_ofI (toI x)
  have hz : sp x = 0 := by_contra fun h => hi (.inl h)
  have hn : x 0 ≠ 0 := fun he => hx (by rw [← tx_sp x, he, hz]; exact tx_sp 0)
  exact .pos ((le_of_not_gt fun h => hi (.inr h)).lt_of_ne hn.symm) hz

theorem zero_lamp : S.lamp 0 = ⟨0, 0⟩ := by rw [H.screen_eq]; simp [screen]

theorem neg_lamp (hx : x 0 < 0) (hz : sp x = 0) : S.lamp x = ⟨EAlg.ten S.axisI, 0⟩ := by
  rw [H.screen_eq, screen, ite_eq_left hz, ite_eq_left hx]

theorem pos_lamp (hx : 0 < x 0) (hz : sp x = 0) : S.lamp x = ⟨EAlg.ten S.axisE, 0⟩ := by
  rw [H.screen_eq, screen, ite_eq_left hz, ite_eq_right (not_lt_of_ge hx.le), ite_eq_left hx]

theorem g_zero : S.g 0 = 0 := congrArg Lamp.metric H.zero_lamp

theorem root_zero : S.root 0 = 0 := congrArg Lamp.root H.zero_lamp

theorem axis_root (hz : sp x = 0) : S.root x = 0 := by
  change (S.lamp x).root = _
  rw [H.screen_eq, screen, ite_eq_left hz]
  split_ifs <;> rfl

omit H in
theorem eta_block : eta 4 = spaceBlock (-1) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Shrink space by Y. -/
def axial (S : Stage) : Mat 4 4 := spaceBlock 1 (S.Y⁻¹ • 1)

omit H in
theorem axial_block : pull (eta 4) (axial S) = spaceBlock (-1) ((S.Y^2)⁻¹ • 1) := by
  rw [pull, eta_block, axial, transpose_spaceBlock, transpose_smul, transpose_one,
    ← spaceBlock_mul, ← spaceBlock_mul, one_mul, mul_one, Matrix.mul_one, smul_mul_assoc,
    one_mul, smul_smul, ← sq, inv_pow]

theorem slicedI : Sliced S.axisI := by
  rw [axisI, sliced_smul_iff (pow_pos H.CI_pos _)]
  have det0 (a : ℝ) (h : a ≠ 0) : (a • (1 : Mat 3 3)).det ≠ 0 := by
    rw [det_smul, det_one, mul_one]
    exact pow_ne_zero _ h
  constructor
  · have e : spaceBlock (-1) ((S.Y^2)⁻¹ • 1) = pull (eta 4) (axial S) :=
      axial_block.symm
    rw [e, lorentz_pull_iff, axial, det_spaceBlock, one_mul]
    exact ⟨lorentz_eta 4, det0 _ (inv_ne_zero H.Y_pos.ne')⟩
  · rw [inv_spaceBlock (show (-1 : ℝ) ≠ 0 by norm_num) (det0 _ (inv_ne_zero (pow_ne_zero _ H.Y_pos.ne')))]
    change (-1 : ℝ)⁻¹ < 0
    norm_num

theorem slicedE : Sliced S.axisE :=
  (sliced_smul_iff (pow_pos H.CE_pos _)).mpr (sliced_eta _)

theorem neg_metric (hx : x 0 < 0) (hz : sp x = 0) :
    met S.g x = S.axisI := by
  change EAlg.mat (S.lamp x).metric = _
  rw [H.neg_lamp hx hz]
  exact EAlg.mat_ten_of_isSymm H.slicedI.isSymm

theorem pos_metric (hx : 0 < x 0) (hz : sp x = 0) :
    met S.g x = S.axisE := by
  change EAlg.mat (S.lamp x).metric = _
  rw [H.pos_lamp hx hz]
  exact EAlg.mat_ten_of_isSymm H.slicedE.isSymm

omit H in
private theorem block_spin (g : SO) (a : ℝ) :
    pull (spaceBlock (-1) (a • 1)) g.spin = spaceBlock (-1) (a • 1) := by
  rw [pull, SO.spin, transpose_spaceBlock, ← spaceBlock_mul, ← spaceBlock_mul, one_mul,
    mul_one, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, SO.transpose_mul]

omit H in
theorem spin_axis (g : SO) :
    pull S.axisI g.spin = S.axisI ∧ pull S.axisE g.spin = S.axisE := by
  constructor
  · rw [axisI, smul_pull, block_spin]
  · have e := block_spin g 1
    rw [one_smul, ← eta_block] at e
    rw [axisE, smul_pull, e]

theorem axisE_eq (τ : ℝ) : met S.g (ofD (tx τ 0)) = S.axisE := by
  rw [ofD_axis]
  exact H.pos_metric (Real.exp_pos _) (sp_tx ..)

end

theorem good : Good S.g := by
  intro x hx
  cases H.spot hx with
  | i t hy g => exact (H.seenI hy g).sliced
  | e t he g => exact (H.seenE he g).sliced
  | neg h hz => rw [H.neg_metric h hz]; exact H.slicedI
  | pos h hz => rw [H.pos_metric h hz]; exact H.slicedE

private theorem radI (hr : rad (sp u) ≤ 0.14) :
    Sliced (gi S.g u) ∧ RadOK (gi S.g) u := by
  by_cases hz : sp u = 0
  · refine ⟨(H.good.cone .i u).sliced (H.good.temporal_i ?_), ?_⟩
    · rw [hz, rad_zero]; exact radiusAt_pos _
    · unfold RadOK
      rw [hz, rad_zero]
      norm_num
  obtain ⟨g, he⟩ := H.sound_i.exists_atFrame hz
  have hr' : S.radius (S.i.loc u).2 ≤ 0.14 := (H.sound_i.radius_y hz).le.trans hr
  have hy := H.tv_i (hr'.trans (by norm_num))
  obtain ⟨v, h⟩ := H.chamberI hr' (H.seenI hy g).toFrameEq
  rw [← he]
  exact ⟨v.sliced, h⟩

private theorem radE (hr : 0.112 ≤ rad (sp u)) :
    Sliced (ge S.g u) ∧ RadOK (ge S.g) u := by
  have hz := rad_pos_iff.mp (show 0 < rad (sp u) by darith [hr])
  obtain ⟨g, he⟩ := H.sound_e.exists_atFrame hz
  have hr' : 0.112 ≤ S.e.radius (S.e.loc u).2 := hr.trans (H.sound_e.radius_y hz).ge
  have hx := H.tv_e (le_trans (by norm_num) hr')
  obtain ⟨v, h⟩ := H.chamberE hr' (H.seenE hx g).toFrameEq
  rw [← he]
  exact ⟨v.sliced, h⟩

theorem base : Base S.g := House.base
  { pos_axis := fun _ h hp => by rw [H.pos_metric hp h]; exact H.slicedE
    i := fun _ h => (H.radI h).1
    e := fun _ h => (H.radE h).1
    rad_i := fun _ h => (H.radI h.2).2 (.inl h)
    rad_e := fun _ h => (H.radE h.1).2 (.inl h)
    rear := fun _ h => (H.radE (le_trans (by norm_num) h.1)).2 (.inr h) }

theorem root_profile (x : V 4) : Render.Gas.Profile 1 (S.root x) := by
  by_cases hz : sp x = 0
  · rw [H.axis_root hz]; exact .zero
  have hx : x ≠ 0 := by rintro rfl; exact hz (by simp)
  cases H.spot hx with
  | i t hy g => exact (H.seenI hy g).profile
  | e t hy g => exact (H.seenE hy g).profile
  | neg | pos => contradiction

theorem root_nonneg (x : V 4) (p : V 3) : 0 ≤ S.root x p := by
  by_cases hz : sp x = 0
  · rw [H.axis_root hz]; exact le_rfl
  have hx : x ≠ 0 := by rintro rfl; exact hz (by simp)
  cases H.spot hx with
  | i t hy g =>
    exact (H.seenI hy g).nonneg (fun z _ =>
      mul_nonneg (Real.exp_pos _).le ((H.double.frozenI _ hy).f_nonneg z)) _
  | e t he g =>
    refine (H.seenE he g).nonneg (fun z _ => ?_) _
    rcases le_or_gt t.2 (-1.8*S.b) with h | h
    · exact (H.fE_zero h z).ge
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le Riser.ramp_nonneg)
      ((H.double.frozenE _ (by darith [h, H.b_pos]) he).f_nonneg _)
  | neg | pos => contradiction

theorem root_core (hr : rad (sp u) ≤ S.radius (-4)) : S.root (ofI u) = 0 := by
  by_cases hz : sp u = 0
  · exact H.axis_root (by rw [sp_ofI, hz, smul_zero])
  obtain ⟨t, g, rfl⟩ : ∃ t g, S.i.panel.atFrame t g = u :=
    ⟨_, H.sound_i.exists_atFrame hz⟩
  rw [H.sound_i.rad_atFrame, i_radius] at hr
  have hn := H.radius_mono.le_iff_le.mp hr
  have hy : t.2 < S.Y - S.h := (hn.trans_lt (by rarith [H.c_pos])).trans H.double.c_lt
  exact (H.seenI hy g).dark (fun z _ => by rw [fI, (H.double.core _ hn).f, mul_zero])

/-! ## Symmetries -/

private theorem shiftI (hy : t.2 < S.Y - S.h) (g : SO) (b : ℝ) :
    S.lamp (exp (-b) • S.I.atFrame t g) = S.lamp (S.I.atFrame t g) := by
  have ea : S.aI (t.1+b, t.2) = exp (-b)^2 * S.aI t := by
    dsimp only [aI]
    rw [neg_add_rev, Real.exp_add, mul_div_assoc, mul_pow]
  have ef : S.fI (t.1+b, t.2) = fun z => exp (-b) * S.fI t z := by
    funext z
    dsimp only [fI]
    rw [neg_add_rev, Real.exp_add, _root_.mul_assoc]
  have v := H.seenI (t := (t.1+b, t.2)) hy g
  rw [SeenI, H.frameI_shift hy g b, S.similarI t b g, ea, ef] at v
  exact v.unique ((H.seenI hy g).scale (Real.exp_pos _))

private theorem shiftE (hx : t.2 < S.Y - S.c) (g : SO) (b : ℝ) :
    S.lamp (exp (-b) • S.E.atFrame t g) = S.lamp (S.E.atFrame t g) := by
  have ea : S.rE (t.1+b, t.2) g = exp (-b)^2 * S.rE t g := by
    dsimp only [rE, aE]
    rw [S.similarE t b g, FrostAPI.smul (Real.exp_pos _), neg_add_rev, Real.exp_add,
      mul_div_assoc, mul_pow, _root_.mul_assoc]
  have ef : S.fE (t.1+b, t.2) = fun z => exp (-b) * S.fE t z := by
    funext z
    dsimp only [fE]
    rw [neg_add_rev, Real.exp_add, _root_.mul_assoc, _root_.mul_assoc, _root_.mul_assoc]
  have v := H.seenE (t := (t.1+b, t.2)) hx g
  rw [SeenE, H.frameE_shift hx g b, S.similarE t b g, ea, ef] at v
  exact v.unique ((H.seenE hx g).scale (Real.exp_pos _))

theorem scale {a : ℝ} (ha : 0 < a) (x : V 4) :
    S.lamp (a • x) = S.lamp x := by
  by_cases hz : x = 0
  · rw [hz, smul_zero]
  have ea : a = exp (- -log a) := by rw [neg_neg, Real.exp_log ha]
  cases H.spot hz with
  | i t hy g => rw [ea, H.shiftI hy]
  | e t hx g => rw [ea, H.shiftE hx]
  | neg h hs =>
    rw [H.neg_lamp h hs, H.neg_lamp]
    · exact mul_neg_of_pos_of_neg ha h
    · rw [sp_smul, hs, smul_zero]
  | pos h hs =>
    rw [H.pos_lamp h hs, H.pos_lamp]
    · exact mul_pos ha h
    · rw [sp_smul, hs, smul_zero]

theorem spin (R : SO) (x : V 4) :
    pull (met S.g (R.spin *ᵥ x)) R.spin =
      (frost (R.spin *ᵥ x) / frost x) • met S.g x ∧
    ∀ p, S.root (R.spin *ᵥ x) (R.1 *ᵥ p) = S.root x p := by
  by_cases hz : x = 0
  · have hm : met S.g 0 = 0 := by rw [met, H.g_zero, map_zero]
    subst x
    rw [mulVec_zero, hm, H.root_zero, smul_zero]
    exact ⟨by simp [pull], fun _ => rfl⟩
  have axis (hs : sp x = 0) : R.spin *ᵥ x = x := by
    rw [SO.spin_mulVec, hs, mulVec_zero, ← hs, tx_sp]
  cases H.spot hz with
  | i t hy g =>
    have e : S.I.atFrame t (R*g) = R.spin *ᵥ S.I.atFrame t g := S.radialI ..
    have v := H.seenI hy (R*g)
    rw [SeenI, H.spinI hy, e] at v
    have w := H.seenI hy g
    refine ⟨?_, w.spin v⟩
    rw [← e, H.frostI hy, H.frostI hy, div_one, e]
    apply w.toFrameEq.through zero_lt_one
    rw [one_mul]
    exact v.toFrameEq
  | e t hx g =>
    have e := H.radialE hx R g
    have v := H.seenE hx (R*g)
    rw [SeenE, H.spinE hx, e] at v
    have w := H.seenE hx g
    refine ⟨?_, w.spin v⟩
    apply w.toFrameEq.through (div_pos (FrostAPI.pos _) (FrostAPI.pos _))
    have he : frost (R.spin *ᵥ S.E.atFrame t g) / frost (S.E.atFrame t g) *
        S.rE t g = S.rE t (R*g) := by
      rw [← e, rE, mul_left_comm, div_mul_cancel₀ _ (FrostAPI.pos _).ne', rE]
    rw [he]
    exact v.toFrameEq
  | neg h hs =>
    rw [axis hs, div_self (FrostAPI.pos _).ne', one_smul, H.neg_metric h hs, H.axis_root hs]
    exact ⟨(spin_axis R).1, fun _ => rfl⟩
  | pos h hs =>
    rw [axis hs, div_self (FrostAPI.pos _).ne', one_smul, H.pos_metric h hs, H.axis_root hs]
    exact ⟨(spin_axis R).2, fun _ => rfl⟩

/-! ## At the axes

Both caps compare to the flat panel. The I axis is linear-Minkowski in the
Cartesian coordinates up to fixed scaling; the same is true of the E axis
apart from the frost multiplier.
-/

section
omit H [FrostAPI]

private theorem pull_inj {A B C : Mat 4 4} (hd : A.det ≠ 0)
    (e : pull B A = pull C A) : B = C := by
  rw [← pull_pull_inv B hd, e, pull_pull_inv C hd]

private theorem jac_rel {f g : V 4 → V 4} {A : Mat 4 4}
    (he : ∀ᶠ z in 𝓝 u, g z = A *ᵥ f z)
    (hd : DifferentiableAt ℝ f u) :
    jacmat g u = A * jacmat f u := by
  let L := (mulVecLin A).toContinuousLinearMap
  have h := (L.hasFDerivAt.comp u hd.hasFDerivAt).congr_of_eventuallyEq he
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change _ *ᵥ v = _ *ᵥ v
  rw [← mulVec_mulVec, jacmat_mulVec, jacmat_mulVec, h.fderiv]
  rfl

private theorem frame_rel {P Q : Panel} {A : Mat 4 4}
    (he : ∀ᶠ t in 𝓝 t, ∀ g, Q.atFrame t g = A *ᵥ P.atFrame t g)
    (hd : DifferentiableAt ℝ (P.map g) (center4 t)) :
    Q.frame t g = A * P.frame t g := by
  apply jac_rel _ hd
  have ht := (contDiff_head2 (k := 1)).continuous.continuousAt (x := center4 t)
  rw [ContinuousAt, head2_center4] at ht
  filter_upwards [ht.eventually he] with z hz
  exact hz _

private theorem garden_clock {l c : ℝ} (hy : t.2 < -1)
    (hc : exp l * (1 + 1/t.2) = c) (g : SO) :
    garden.atFrame t g =
      c • exp (-(t.1 + l)) • tx 1 ((-t.2-1)⁻¹ • g.ang) := by
  have hn : t.2 ≠ 0 := by rarith [hy]
  have hs : -t.2-1 ≠ 0 := by rarith [hy]
  have e : c * exp (-(t.1 + l)) = exp (-t.1)*(1+1/t.2) := by
    rw [← hc, neg_add_rev, Real.exp_add, Real.exp_neg l]
    field_simp
  rw [smul_smul, e, ← tx_smul, mul_one, smul_smul,
      show exp (-t.1)*(1+1/t.2) * (-t.2-1)⁻¹ = exp (-t.1)/(-t.2) by field_simp; ring]
  rfl

private theorem small_sp {r : ℝ} (hr : rad (sp u) < r) :
    ∀ᶠ v in 𝓝 u, rad (sp v) < r :=
  (continuous_rad.comp ((contDiff_sp (m := 1)).continuous)).continuousAt.eventually
    (gt_mem_nhds hr)

private theorem left_bound : 0.04 ≤ radiusAt (-1/2) :=
  le_trans (by darith) (radiusAt_lower.le.trans (radiusAt_strictMono.monotone (by darith)))

end

section
open SmoothBranching.Extensions
omit [FrostAPI]

theorem mink_core (hr : rad (sp u) < 0.04) : S.mink u = axial S *ᵥ ofI u := by
  rw [ofI_left (hr.le.trans left_bound), axial, mulVec_smul, spaceBlock_mulVec_tx,
    one_mul, smul_mulVec, one_mulVec, mink]
  by_cases hz : sp u = 0
  · simp [hz]
  have hy : S.i.y u = -1 - S.Y / rad (sp u) :=
    H.height_core ⟨rad_pos_iff.mpr hz, hr.le⟩
  rw [hy, dir, smul_smul,
    show (-(-1 - S.Y / rad (sp u)) - 1) = S.Y / rad (sp u) by ring]
  rw [← mul_inv, div_mul_cancel₀ _ (rad_pos_iff.mpr hz).ne']

theorem core_radius : 0.04 < S.radius (-6) := by
  rw [H.lt_radius (by norm_num), H.height_core ⟨by norm_num, le_rfl⟩]
  darith [H.length_large, H.c_pos]

theorem three_le : 3 ≤ ((n+2 : ℕ):ℕ∞ω) := by
  exact_mod_cast show 3 ≤ n+2 from H.order.trans (Nat.le_add_right ..)

theorem mink_cd (hr : rad (sp u) < S.radius (-6)) : ContDiffAt ℝ 3 S.mink u := by
  by_cases hz : sp u = 0
  · have h : ContDiffAt ℝ 3 ofI u := contDiff_ofI.contDiffAt.of_le (by decide)
    apply (contDiffAt_const (c := axial S) |>.matrix_mulVec h).congr_of_eventuallyEq
    filter_upwards [small_sp (show rad (sp u) < 0.04 by rw [hz, rad_zero]; norm_num)]
      with v hv using H.mink_core hv
  have hy : S.i.y u < -6 := (H.lt_radius (rad_pos_iff.mpr hz)).mp hr
  have hs : ContDiffAt ℝ 3 sp u := contDiff_sp.contDiffAt
  have ht : ContDiffAt ℝ 3 S.i.y u :=
    ((H.height_cd (rad_pos_iff.mpr hz)).of_le H.three_le).comp (f := rad ∘ sp) u
      ((contDiffAt_rad hz).comp _ hs)
  have hzero : ContDiffAt ℝ 3 (fun u => u 0) u :=
    (contDiff_apply ℝ ℝ _).contDiffAt
  exact hzero.neg.exp.smul (contDiffAt_const.tx
    (((ht.neg.sub contDiffAt_const).inv (by change -S.i.y u - 1 ≠ 0; rarith [hy])).smul
      ((contDiffAt_dir hz).comp _ hs)))

theorem core_pull (hr : rad (sp u) < 0.04) :
    S.CI^2 • pull (eta 4) (jacmat S.mink u) =
      pull S.axisI (jacmat ofI u) := by
  rw [jac_rel ((small_sp hr).mono fun _ h => H.mink_core h)
    (contDiff_ofI.contDiffAt.differentiableAt (by simp)), pull_mul, axial_block,
    axisI, smul_pull]

private theorem rev_mink (hy : t.2 < -6) (g : SO) :
    garden.atFrame t g = (S.CI • eta 4) *ᵥ S.mink (S.i.panel.atFrame t g) := by
  rw [garden_clock (by rarith [hy]) (H.lagI_core hy.le), mink, smul_mulVec,
    Portal.atFrame_zero, i_σ, i_lag, one_mul, H.sound_i.y_atFrame, H.sound_i.dir_atFrame,
    mulVec_smul, eta_block, spaceBlock_mulVec_tx, one_mulVec, neg_mul_neg, mul_one]

omit H in
private theorem rev_pull : pull (eta 4) (S.CI • eta 4) = S.CI^2 • eta 4 := by
  rw [pull_smul, pull, eta_block, transpose_spaceBlock, transpose_one,
    ← spaceBlock_mul, ← spaceBlock_mul, Matrix.one_mul, Matrix.one_mul, neg_mul_neg,
    one_mul, one_mul]

end

theorem mink_pull (hr : rad (sp u) < S.radius (-6)) :
    pull (met S.g (ofI u)) (jacmat ofI u) =
      S.CI^2 • pull (eta 4) (jacmat S.mink u) := by
  by_cases hz : sp u = 0
  · rw [H.core_pull (by rw [hz, rad_zero]; norm_num)]
    rw [← tx_sp u, hz, ofI_axis, H.neg_metric
      (by rw [tx_zero]; exact neg_neg_of_pos (Real.exp_pos _)) (sp_tx ..)]
  obtain ⟨t, g, rfl⟩ : ∃ t g, S.i.panel.atFrame t g = u :=
    ⟨_, H.sound_i.exists_atFrame hz⟩
  have hy : t.2 < -6 := H.radius_mono.lt_iff_lt.mp
    (by rw [← i_radius, ← H.sound_i.rad_atFrame t g]; exact hr)
  have yu : t.2 < S.Y - S.h := hy.trans (lt_trans (by rarith [H.c_pos]) H.double.c_lt)
  have reg := H.reg_i yu g
  have hd := (H.mink_cd hr).differentiableAt (by decide)
  have ef : garden.frame t g = (S.CI • eta 4) * (S.i.panel.post S.mink).frame t g := by
    apply frame_rel
    · filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hy)] with v hv k
      exact H.rev_mink hv k
    · exact DifferentiableAt.comp (center4 t)
        (by rw [Panel.map_center4]; exact hd) reg.map.differentiableAt_one
  rw [Panel.post_frame reg.map.differentiableAt_one hd] at ef
  apply pull_inj reg.det
  have vc : FrameEq (met S.g (S.I.atFrame t g)) (S.I.frame t g) _ _ :=
    (H.seenI yu g).toFrameEq
  have vg := (view_garden (t := t) (by rarith [hy]) g).eqn
  rw [ef, pull_mul, rev_pull, pull_mul, smul_pull] at vg
  have co := H.double.core _ (show t.2 ≤ -4 by rarith [hy])
  rw [vg, ← pull_mul, ← H.frameI yu, ← atFrameI, vc.eqn,
    show S.qI t.2 = _ from co.q, aI, show S.RI t.2 = _ from co.R]

theorem mink_eq (hr : rad (sp u) < S.radius (-6)) :
    gi S.g u = (S.CI * exp (u 0))^2 • pull (eta 4) (jacmat S.mink u) := by
  rw [gi, back, frame, pull_smul, scaleLog]
  change exp (-(-1 * u 0))^2 • pull (met S.g (ofI u)) (jacmat ofI u) = _
  rw [neg_one_mul, neg_neg, H.mink_pull hr, smul_smul, ← mul_pow,
    _root_.mul_comm _ S.CI]

theorem axisI_open (hr : rad (sp u) < 0.04) : met S.g (ofI u) = S.axisI :=
  pull_inj (show (jacmat ofI u).det ≠ 0 from jac_place_det .i u)
    ((H.mink_pull (hr.trans H.core_radius)).trans (H.core_pull hr))

omit H in
/-- Also used in families: a fixed neighborhood (independent of the stage). -/
theorem axisI_near (hx : x 0 < 0) (hz : sp x = 0) :
    ∀ᶠ z in 𝓝 x, ∀ (S : Stage), S.Ready n →
      met S.g z = S.axisI ∧ S.root z = 0 := by
  have hd : x ∈ domI := .inr hx
  have hr : rad (sp (toI x)) < 0.04 := by
    have he : sp (ofI (toI x)) = 0 := by rwa [ofI_toI hd]
    rw [sp_ofI, smul_eq_zero, or_iff_right (Real.exp_ne_zero _)] at he
    rw [he, rad_zero]
    norm_num
  filter_upwards [isOpen_domI.mem_nhds hd,
    (contDiffAt_toI hd).continuousAt.eventually (small_sp hr)] with z hd hr S H
  rw [← ofI_toI hd]
  exact ⟨H.axisI_open hr, H.root_core
    ((hr.trans H.core_radius).le.trans (H.radius_mono.monotone (by norm_num)))⟩

private def ρD := min (diskRadius 0.22) (min 0.1 (radiusAt (-99*(1/2))))

section
omit [FrostAPI]

omit H in
private theorem small_pos : 0 < ρD :=
  lt_min (diskRadius_pos (by norm_num)) (lt_min (by norm_num) (radiusAt_pos _))

private theorem d_height_end (hr : S.d.radius y < ρD) :
    y = -1 - 1/S.d.radius y := by
  have he : 0.22 ≤ S.e.radius y := by
    by_contra! hn
    have h : diskRadius 0.22 < diskRadius (S.e.radius y) :=
      diskRadius_strictAntiOn (H.sound_e.pos y) (show 0 < (0.22 : ℝ) by norm_num) hn
    have e : S.d.radius y = diskRadius (S.e.radius y) := by
      rw [d_radius, diskSize, diskRadius, _root_.mul_comm]
    exact not_lt_of_ge (e ▸ (hr.le.trans (min_le_left ..))) h
  rw [d_radius, ← H.height_end he]
  exact (H.sound_e.height_radius y).symm

private theorem d_neg (hr : S.d.radius y < ρD) : y < -6 := by
  have hr' : S.d.radius y ≤ 0.1 := hr.le.trans ((min_le_right ..).trans (min_le_left ..))
  rw [H.d_height_end hr]
  have h : 5 < 1/S.d.radius y :=
    (lt_div_iff₀ (H.sound_d.pos y)).mpr (by darith [hr'])
  rarith [h]

private theorem d_zone (hr : S.d.radius y < ρD) : y < S.Y - S.c :=
  lt_trans (H.d_neg hr) (by rarith [H.length_large])

private theorem gardenE (hr : S.d.radius t.2 < ρD) (g : SO) :
    garden.atFrame t g = (S.CE • (1 : Mat 4 4)) *ᵥ S.E.atFrame t g := by
  have hx := H.d_neg hr
  have hd : (-t.2-1)⁻¹ = S.d.radius t.2 := by
    rw [show -t.2-1 = 1/S.d.radius t.2 by rarith [H.d_height_end hr], one_div, inv_inv]
  rw [garden_clock (by rarith [hx]) (H.lagE_end hx.le),
    H.atFrameD (H.d_zone hr), ofD_right, Portal.atFrame_zero, Portal.sp_atFrame, d_σ,
    d_lag, neg_one_mul, hd, smul_mulVec, one_mulVec]
  rw [H.sound_d.rad_atFrame]
  exact hr.le.trans ((min_le_right ..).trans (min_le_right ..))

private theorem gardenFrameE (hr : S.d.radius t.2 < ρD) (g : SO) :
    garden.frame t g = S.CE • S.E.frame t g := by
  have hx := H.d_zone hr
  have hd := (H.ok_d hx).radius.continuousAt
  rw [← one_mul (S.E.frame t g), ← smul_mul_assoc]
  apply frame_rel _ (H.regE hx g).map.differentiableAt_one
  filter_upwards [continuousAt_snd.eventually (hd.eventually (gt_mem_nhds hr))]
    with v hv using H.gardenE hv

end

private theorem metricE (hr : S.d.radius t.2 < ρD) (g : SO) :
    met S.g (S.E.atFrame t g) = frost (S.E.atFrame t g) • S.axisE ∧
    S.root (S.E.atFrame t g) = 0 := by
  have v := H.seenE (H.d_zone hr) g
  have hv : FrameEq (met S.g (S.E.atFrame t g)) (S.E.frame t g) _ _ := v.toFrameEq
  have hx := H.d_neg hr
  refine ⟨pull_inj hv.det ?_, v.dark (fun z _ => H.fE_zero (by darith [hx, H.b_lt]) z)⟩
  have e := (view_garden (t := t) (by rarith [hx]) g).eqn
  rw [H.gardenFrameE hr, pull_smul] at e
  rw [hv.eqn, rE, _root_.mul_comm, axisE, smul_pull, smul_pull, e, smul_smul,
    aE, H.qE_end (by rarith [hx]), H.RE_end (by rarith [hx])]

private theorem coreE (hr : rad (sp u) < ρD) :
    met S.g (ofD u) = frost (ofD u) • S.axisE ∧ S.root (ofD u) = 0 := by
  by_cases hz : sp u = 0
  · have hz' : sp (ofD u) = 0 := by rw [sp_ofD, hz, smul_zero]
    rw [H.axis_root hz', frost_axis hz', one_smul, ← tx_sp u, hz]
    exact ⟨H.axisE_eq _, rfl⟩
  obtain ⟨t, g, rfl⟩ : ∃ t g, S.d.panel.atFrame t g = u :=
    ⟨_, H.sound_d.exists_atFrame hz⟩
  rw [H.sound_d.rad_atFrame] at hr
  rw [← H.atFrameD (H.d_zone hr)]
  exact H.metricE hr g

omit H in
theorem axisE_near (hx : 0 < x 0) (hz : sp x = 0) :
    ∀ᶠ z in 𝓝 x, ∀ (S : Stage), S.Ready n →
      met S.g z = frost z • S.axisE ∧ S.root z = 0 := by
  have hd : x ∈ domD := .inr hx
  have hr : rad (sp (toD x)) < ρD := by
    have he : sp (ofD (toD x)) = 0 := by rwa [ofD_toD hd]
    rw [sp_ofD, smul_eq_zero, or_iff_right (Real.exp_ne_zero _)] at he
    rw [he, rad_zero]
    exact small_pos
  filter_upwards [isOpen_domD.mem_nhds hd,
    (contDiffAt_toD hd).continuousAt.eventually (small_sp hr)] with z hd hr S H
  rw [← ofD_toD hd]
  exact H.coreE hr

theorem witness {a : ℝ} (ha : a < 1) : Render.Witness a S.g := by
  apply FrostAPI.witness ha (pow_pos H.CE_pos 2)
  filter_upwards [axisE_near (n := n) (x := tx 1 0) zero_lt_one (sp_tx ..)] with p hp
  rw [(hp S H).1, axisE, smul_smul, _root_.mul_comm]

end Ready

/-! ## Regularity with parameters -/

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {a : D}
  {X : D → V 4}

section
omit [FrostAPI]

private theorem n_le : (n : ℕ∞ω) ≤ (n+2 : ℕ) := by
  exact_mod_cast Nat.le_add_right n 2

/-- Follow varying coordinates through a smooth panel family. -/
theorem through_panel [CompleteSpace D] {P : D → Panel}
    (h : Panel.SmoothAt (n+2 : ℕ) P a t g.ang)
    (hd : ((P a).frame t g).det ≠ 0)
    (hx : ContDiffAt ℝ n X a)
    (he : (P a).atFrame t g = X a) :
    ∃ T : D → ℝ × ℝ, ∃ G : D → SO, T a = t ∧ ContDiffAt ℝ n T a ∧
      ContDiffAt ℝ n (fun b => (P b).frame (T b) (G b)) a ∧
      ∀ᶠ b in 𝓝 a, (P b).atFrame (T b) (G b) = X b := by
  obtain ⟨J, hj, left, right⟩ := (h.diffeo (by simp) hd).inverse
  have ex : (P a).map g (center4 t) = X a := by rwa [Panel.map_center4]
  dsimp only at hj left right
  have e := left.self_of_nhds
  rw [ex] at e hj right
  let Z (b : D) := (J (b, X b)).2
  have hpair := contDiffAt_id.prodMk hx
  have hz : ContDiffAt ℝ n Z a := ((hj.of_le n_le).comp a hpair).snd
  let T (b : D) := head2 (Z b)
  let G (b : D) := g * SO.r (tail2 (Z b))
  have ht : ContDiffAt ℝ n T a := contDiff_head2.contDiffAt.comp a hz
  have hg : ContDiffAt ℝ n (fun b => (G b).1) a :=
    (Panel.contDiff_section g).contDiffAt.comp a hz
  have ez : Z a = center4 t := congrArg Prod.snd e
  have et : T a = t := by unfold T; rw [ez, head2_center4]
  have eg : G a = g := by simp [G, ez]
  refine ⟨T, G, et, ht, Panel.SmoothAt.frame (a := id) ?_ contDiffAt_id ht hg, ?_⟩
  · rw [et, eg]
    exact h.of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))
  · filter_upwards [hpair.continuousAt.eventually right] with b hb
    change ((J (b, X b)).1, (P (J (b, X b)).1).map g (Z b)) = (b, X b) at hb
    obtain ⟨hb, e⟩ := Prod.mk.inj hb
    rw [hb] at e
    exact e

private theorem radial_density {R : D → Radial} {Y : D → ℝ}
    (h : Radial.RegularAt (n+2) R a (Y a))
    (hy : ContDiffAt ℝ n Y a)
    (hv : ∀ᶠ b in 𝓝 a, (R b).FrozenAt (Y b)) :
    Lamp.Density n (fun b => (R b).f (Y b)) a := by
  refine ⟨fun b u => (R b).pulse.gas ((0, Y b), u), 10000^2, ?_, ?_⟩
  · intro u hu
    exact ((h.rad 2 (by omega) (u a)).of_le n_le).comp a
      (contDiffAt_id.prodMk (hy.prodMk hu))
  · filter_upwards [hv] with b hb
    exact ⟨hb.pulse_support, fun z hz => (R b).f_eq_pulse_gas (0, Y b) hz⟩

end

variable {F : D → Stage} {p : D → V 3}

namespace SoftAt
variable [CompleteSpace D] (h : SoftAt (n+2) F a)
  (hv : ∀ᶠ b in 𝓝 a, (F b).Ready n)
  (hx : ContDiffAt ℝ n X a) (hp : ContDiffAt ℝ n p a)
include h hv hx hp

private theorem softI (hy : t.2 < (F a).Y - (F a).h)
    (he : (F a).I.atFrame t g = X a) :
    Lamp.Soft n (fun b => (F b).lamp (X b)) p a := by
  have v := hv.self_of_nhds
  obtain ⟨T, G, e, ht, hg, hxg⟩ := through_panel (h.panelI hy _) (v.regI hy g).det hx he
  subst t
  have ok : ∀ᶠ b in 𝓝 a, (T b).2 < (F b).Y - (F b).h :=
    ht.snd.continuousAt.eventually_lt (h.Y.continuousAt.sub h.h) hy
  apply Lamp.soft (q := fun b => (F b).qI (T b).2) (r := fun b => (F b).aI (T b))
    (σ := 1) (f := fun b => (F b).fI (T b)) (nat_le_top _) _ hx hp hg
  · exact ((h.qI hy).of_le n_le).comp a (contDiffAt_id.prodMk ht.snd)
  · exact ((h.aI v.toDry hy).of_le n_le).comp a (contDiffAt_id.prodMk ht)
  · exact (radial_density (h.high.I _ hy) ht.snd
      (by filter_upwards [hv, ok] with b hb hy using hb.double.frozenI _ hy)).mul_left ht.fst.neg.exp
  · filter_upwards [hv, ok, hxg] with b hb hy ex
    rw [← ex]
    exact hb.seenI hy _

private theorem softE (hy : t.2 < (F a).Y - (F a).c)
    (he : (F a).E.atFrame t g = X a) :
    Lamp.Soft n (fun b => (F b).lamp (X b)) p a := by
  have v := hv.self_of_nhds
  obtain ⟨T, G, e, ht, hg, hxg⟩ := through_panel (h.panelE hy _) (v.regE hy g).det hx he
  subst t
  have ok : ∀ᶠ b in 𝓝 a, (T b).2 < (F b).Y - (F b).c :=
    ht.snd.continuousAt.eventually_lt (h.Y.continuousAt.sub h.c.continuousAt) hy
  apply Lamp.soft (q := fun b => (F b).qE (T b).2)
    (r := fun b => (F b).aE (T b) * frost (X b)) (σ := -1) (f := fun b => (F b).fE (T b))
    (nat_le_top _) _ hx hp hg
  · exact ((h.qE hy).of_le n_le).comp a (contDiffAt_id.prodMk ht.snd)
  · have ne : X a ≠ 0 := by rw [← he]; exact (F a).atFrameE_ne _ _
    exact (((h.aE v.toDry hy).of_le n_le).comp a (contDiffAt_id.prodMk ht)).mul
      (((FrostAPI.smooth ne).of_le (nat_le_top _)).comp _ hx)
  · rcases lt_or_ge (T a).2 (-1.8*(F a).b) with hl | hl
    · apply Lamp.Density.zero.congr
      have hb : ∀ᶠ b in 𝓝 a, (T b).2 < -1.8*(F b).b :=
        ht.snd.continuousAt.eventually_lt (continuousAt_const.mul h.b.continuousAt) hl
      filter_upwards [hv, hb] with b hv hb using fun z _ => (hv.fE_zero hb.le z).symm
    · have lo : -(2*(F a).b) < (T a).2 := by darith [v.b_pos, hl]
      have hb : ∀ᶠ b in 𝓝 a, -(2*(F b).b) < (T b).2 :=
        (continuousAt_const.mul h.b.continuousAt).neg.eventually_lt ht.snd.continuousAt lo
      have hf : ContDiffAt ℝ n (fun b => (F b).fade (T b).2) a :=
        (Riser.cd_ramp.of_le (nat_le_top _)).contDiffAt.comp _
          (ht.snd.div (h.b.of_le n_le) v.b_pos.ne')
      exact (radial_density (h.high.E _ lo hy) ht.snd
        (by filter_upwards [hv, hb, ok] with b hv hlo hy using hv.double.frozenE _ hlo hy)).mul_left
          (ht.fst.neg.exp.mul hf)
  · filter_upwards [hv, ok, hxg] with b hb hy ex
    rw [← ex]
    exact hb.seenE hy _

private theorem soft_aux (ne : X a ≠ 0) {z : V 4} (e : z = X a) :
    Lamp.Soft n (fun b => (F b).lamp (X b)) p a := by
  have v := hv.self_of_nhds
  have cap (M : D → Mat 4 4) (hm : ContDiffAt ℝ n M a)
      (he : ∀ᶠ b in 𝓝 a, met (F b).g (X b) = M b ∧ (F b).root (X b) = 0) :
      Lamp.Soft n (fun b => (F b).lamp (X b)) p a :=
    ⟨Lamp.cd_metric_iff.mpr (hm.congr_of_eventuallyEq (he.mono fun _ h => h.1)),
      (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (he.mono fun _ h => congrFun h.2 _)⟩
  cases v.spot (x := z) (e ▸ ne) with
  | i t hy g => exact h.softI hv hx hp hy e
  | e t hy g => exact h.softE hv hx hp hy e
  | neg hn hz =>
    subst z
    apply cap (fun b => (F b).axisI)
    · have cb : ContDiff ℝ n (fun M : Mat 3 3 => spaceBlock (-1) M) :=
        contDiff_spaceBlock contDiff_const contDiff_id
      exact ((h.CI.of_le n_le).pow _).smul (cb.contDiffAt.comp _
        ((((h.Y.of_le n_le).pow _).inv (pow_ne_zero 2 v.Y_pos.ne')).smul contDiffAt_const))
    · filter_upwards [hx.continuousAt.eventually (Ready.axisI_near (n := n) hn hz), hv]
        with b hb hv using hb _ hv
  | pos hn hz =>
    subst z
    apply cap (fun b => frost (X b) • (F b).axisE)
    · exact (((FrostAPI.smooth ne).of_le (nat_le_top _)).comp _ hx).smul
        (((h.CE.of_le n_le).pow _).smul contDiffAt_const)
    · filter_upwards [hx.continuousAt.eventually (Ready.axisE_near (n := n) hn hz), hv]
        with b hb hv using hb _ hv

omit hx hp in
theorem smooth : SmoothAt n F a where
  toSoftAt := h
  g {x} hx :=
    ((h.comp (p := Prod.fst) (a := (a, x)) contDiffAt_fst).soft_aux
      ((continuousAt_fst (p := (a, x))).eventually hv) contDiffAt_snd (contDiffAt_const (c := 0)) hx rfl).metric
  root {x} hx p :=
    ((h.comp (p := Prod.fst) (a := (a, x, p)) contDiffAt_fst).soft_aux
      ((continuousAt_fst (p := (a, x, p))).eventually hv) contDiffAt_snd.fst contDiffAt_snd.snd hx rfl).root

end SoftAt
end

namespace Ready
variable (H : S.Ready n)
include H

theorem smooth : SmoothAt n (fun _ : ℝ => S) 0 :=
  H.soft.smooth (.of_forall fun _ => H)

theorem g_cd (hx : x ≠ 0) : ContDiffAt ℝ n S.g x :=
  (H.smooth.g hx).comp (f := fun x => (0, x)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem root_cd (hx : x ≠ 0) (p : V 3) : ContDiffAt ℝ n (Function.uncurry S.root) (x, p) :=
  (H.smooth.root hx p).comp (f := fun z => (0, z)) _ (contDiffAt_const.prodMk contDiffAt_id)

theorem axisI_eq (hr : rad (sp u) ≤ 0.04) : met S.g (ofI u) = S.axisI := by
  have hc := EAlg.mat.continuous.continuousAt.comp (H.g_cd (ofI_ne u)).continuousAt
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[<] 1) (𝓝 u) :=
    (show Tendsto (fun t : ℝ => t • u) (𝓝 1) (𝓝 u) by
      simpa using (continuousAt_id (x := (1 : ℝ))).tendsto.smul (tendsto_const_nhds (x := u)))
      |>.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique ((hc.comp contDiff_ofI.continuous.continuousAt).tendsto.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t h
  symm
  apply H.axisI_open
  rw [sp_smul, rad_smul, abs_of_pos h.1]
  darith [h.2, mul_le_mul_of_nonneg_left hr h.1.le]

/-! ## Physical equations -/

private theorem playsI (hy : t.2 < S.Y - S.h) :
    Lamp.Plays S.lamp S.I S.shot.I.pulse 1 t := by
  obtain ⟨hr, hs, hp⟩ := H.high.pulse_I (by omega) H.double.toFrozen t hy
  refine ⟨hr.toBaseRegular.mono (by omega), hs, hp.R_pos.ne', fun g => ?_⟩
  exact (H.seenI hy g).congr
    (fun z _ => by rw [fI, (H.double.frozenI _ hy).pulse_f])

private theorem playsE (hl : -1.5*S.b < t.2) (hx : t.2 < S.Y - S.c) :
    Lamp.Plays S.lamp S.E S.shot.E.pulse (-1) t := by
  have h0 : -(2*S.b) < t.2 := by darith [H.b_pos, hl]
  obtain ⟨hr, hs, hp⟩ := H.high.pulse_E (by omega) H.double.toFrozen t h0 hx
  refine ⟨hr.toBaseRegular.mono (by omega), hs, hp.R_pos.ne', fun g => ?_⟩
  have v := H.seenE hx g
  rw [SeenE, H.clean_rE ((H.true_range hl).le.trans (by norm_num)), aE,
    H.qE_eq hl hx, H.RE_eq hl hx, H.fE_eq hl.le] at v
  exact v.congr (fun z _ => by rw [(H.double.frozenE _ h0 hx).pulse_f])

omit H [FrostAPI] in
private theorem shell {q e : ℝ} (hq : -1 < q) (he : 1.7 < e) :
    ∃ z > 0, e < z ∧ Radial.energy q z = e := by
  have hd : 0 < e^2 + 2*q := by darith [he, hq, sq_nonneg (e-1.7)]
  have hlt : e < e + √(e^2 + 2*q) := lt_add_of_pos_right _ (Real.sqrt_pos.mpr hd)
  have hp := lt_trans (show 0 < e by darith [he]) hlt
  refine ⟨_, hp, hlt, (div_eq_iff hp.ne').mpr ?_⟩
  rarith [Real.sq_sqrt hd.le]

variable [DisplayAPI]

private theorem playI (hy : t.2 < S.Y - S.h) (g : SO) :
    Lamp.Laws (met S.g) S.root (S.I.atFrame t g) ∧
    (-1 < S.qI t.2 → Coord.ricci (met S.g) (S.I.atFrame t g) ≠ 0) := by
  have hp : ∀ᶠ t in 𝓝 t, Lamp.Plays S.lamp S.I S.shot.I.pulse 1 t := by
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hy)] with v hv using H.playsI hv
  obtain ⟨l, b⟩ := Lamp.play ((H.regularI hy g).of_le H.three_le) hp
  refine ⟨l, fun hq => ?_⟩
  obtain ⟨e, he⟩ := H.double.prim
  obtain ⟨z, hz, _, rfl⟩ := shell hq (H.double.primary he).1
  apply b z
  rw [(H.double.frozenI _ hy).pulse_f]
  exact ((H.double.gasI _ hy z hz).mpr (.inl he)).ne'

private theorem playE (hl : -1.5*S.b < t.2) (hx : t.2 < S.Y - S.c) (g : SO) :
    Lamp.Laws (met S.g) S.root (S.E.atFrame t g) ∧
    Coord.ricci (met S.g) (S.E.atFrame t g) ≠ 0 := by
  have hp : ∀ᶠ t in 𝓝 t, Lamp.Plays S.lamp S.E S.shot.E.pulse (-1) t := by
    filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hl hx)] with v hv
    exact H.playsE hv.1 hv.2
  obtain ⟨l, b⟩ := Lamp.play ((H.regularE hx g).of_le H.three_le) hp
  refine ⟨l, ?_⟩
  obtain ⟨e, he⟩ := H.double.sec
  have h0 : -(2*S.b) < t.2 := by darith [H.b_pos, hl]
  have hq : -1 < S.shot.E.q t.2 := (H.double.qE_bound _ h0 hx).1
  obtain ⟨z, hz, hlt, rfl⟩ := shell hq (lt_trans (by norm_num) (H.double.secondary he).1)
  apply b z
  rw [(H.double.frozenE _ h0 hx).pulse_f]
  exact ((H.double.gasE _ h0 hx z hz).mpr (.inl ⟨he, hlt⟩)).ne'

theorem laws (hx : x ≠ 0) (hl : lat x ≤ cut 0.211) :
    Lamp.Laws (met S.g) S.root x := by
  cases H.spot hx with
  | i t hy g => exact (H.playI hy g).1
  | e t he g =>
    rw [H.latE_le (radiusAt_half.le.trans (by norm_num))] at hl
    exact (H.playE (H.true_zone hl) he g).1
  | neg h hz =>
    have hp := (axisI_near (n := n) h hz).mono fun z he => he S H
    apply Lamp.vacuum (hp.mono fun _ he => he.2)
    have e : met S.g =ᶠ[𝓝 x] fun _ => S.axisI := hp.mono fun _ he => he.1
    rw [Coord.ricci_congr e, Coord.ricci_const]
    rfl
  | pos h hz =>
    rcases mem_domI_of_lat hx (hl.trans_lt (cut_lt_one (by norm_num))) with e | e
    · contradiction
    · exact (lt_asymm h e).elim

theorem bright (hr : rad (sp u) ∈ Icc 0.098 0.211) :
    Coord.ricci (met S.g) (ofI u) ≠ 0 := by
  have hz : sp u ≠ 0 := rad_pos_iff.mp (by darith [hr.1])
  rcases le_or_gt (rad (sp u)) 0.1 with h | h
  · obtain ⟨g, e⟩ := H.sound_i.exists_atFrame hz
    have hy := H.tv_i (y := (S.i.loc u).2)
      ((H.sound_i.radius_y hz).le.trans (h.trans (by norm_num)))
    rw [← e]
    exact (H.playI hy g).2 (H.qI_mark ⟨by darith [hr.1], by darith [h]⟩)
  · have hz' : sp (switch u) ≠ 0 := by rwa [sp_switch]
    obtain ⟨g, e⟩ := H.sound_e.exists_atFrame hz'
    have er : S.e.radius (S.e.loc (switch u)).2 = rad (sp u) := by
      simpa only [Portal.loc, sp_switch] using H.sound_e.radius_y hz'
    rw [← switch_switch u, ← e]
    exact (H.playE (H.true_zone (er.le.trans hr.2)) (H.e_zone.mpr (h.trans_le er.ge)) g).2

theorem valid : S.Valid n where
  toSetUp := H.toSetUp
  g_cd := H.g_cd
  root_cd := H.root_cd
  base := H.base
  g_zero := H.g_zero
  css h x := congrArg Lamp.metric (H.scale h x)
  spin R x := (H.spin R x).1
  witness := H.witness
  axisI_eq := H.axisI_eq
  axisE_eq := H.axisE_eq
  mink_eq := H.mink_eq
  mink_cd := H.mink_cd
  no_frost := no_frost
  viewI hy g := (H.seenI hy g).toView
  viewE hx g := (H.seenE hx g).toView
  root_profile := H.root_profile
  root_nonneg := H.root_nonneg
  root_zero := H.root_zero
  root_css h x := congrArg Lamp.root (H.scale h x)
  root_spin R x := (H.spin R x).2
  root_core := H.root_core
  arcI hy g := (H.seenI hy g).arc
  arcE hl hx g := by rw [← H.fE_eq hl.le]; exact (H.seenE hx g).arc
  transport h hr := (H.laws h hr).transport
  ricci h hr := (H.laws h hr).ricci
  einstein h hr := (H.laws h hr).einstein
  bright := H.bright

end Ready

theorem completes [DisplayAPI] : theater.Completes :=
  fun _ _ _ h hv => ⟨Ready.valid hv.self_of_nhds, h.smooth hv⟩

end Stage

theorem makeStages [Shots] [FrostAPI] [DisplayAPI] : Stages :=
  Stage.Kit.stages Stage.completes

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeStages

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
