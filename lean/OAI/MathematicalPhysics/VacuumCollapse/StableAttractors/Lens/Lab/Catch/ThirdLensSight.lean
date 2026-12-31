module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch.ThirdLensGuide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Capture: screen and separation calculus

A screen readout `view` depends only on `U, Y`. Its derivative is the
map specified by the two screen rows of the inverse design frame, up to small errors. Thus
it detects the screen component of the wall's velocity as it turns.

We fix an auxiliary power `δ` (zoom), much larger than shutter;
we work up to distances `δ²` in time and space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped Dominance EvRW Price

open scoped Accelerate
open Ep _root_.Filter Ribbon Gauge

-- Work in one fixed configuration for uniformity.

set_option linter.unusedSectionVars false

variable [Epoch] [Ladder] [Lab] [Ready]

/-! ## Readout -/

abbrev Screen := X 4 →L[ℝ] X 2

def eyes : Screen :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (tx i)

section
variable [Cur]
def screen : Screen := eyes.comp design.F.inv.clm
/-- Differential from patch coordinates to labels at wall entrance. -/
def A := (jac labels (wall rin)).mm (J rin)
/-- Pull a readout back through this differential. It respects rulings,
so screen components automatically drop the last label. -/
def pick : Screen := eyes.comp A.inv.clm
def view := fun x => pick (labels x)
def dv (x) := pick.comp (fderiv ℝ labels x)
def du (x) := fderiv ℝ U x
end

lemma screen_bd : screen ≲ 1 := by
  refine Dom.of_clm fun v d => ?_
  exact (((Dom.of_ordinary Ready.frame_inv).mv d).clm eyes).trans (by dominance)

lemma screen_F : Ev (∀ v, screen (design.F.mv v) = eyes v) := by
  evt [leg_ok] with h
  intro v
  change eyes (design.F.inv.mv _) = _
  rw [Mat.inv_mv_mv h.det_pos.ne']

lemma eyes_first : eyes (axis (X 4) 0) = 0 := by funext i; fin_cases i <;> rfl

lemma screen_k : Ev (screen k = 0) := by
  evt [screen_F] with e
  have d : k = design.F.mv (axis (X 4) 0) :=
    by symm; exact funext fun i => Mat.mv_axis_apply ..
  rw [d, e, eyes_first]

lemma screen_kick (u : ℋ ℝ) :
    Ev (screen (kick u) = V u • design.turn) := by
  evt [screen_F] with e
  rw [kick, e, yaw, rotation_nose, map_sub, eyes_first, sub_zero]
  exact xx_ixt 1 _ _

variable {x y : ℋ (X 4)}

lemma dlabels (h : Near x) :
    K.g.Sym 1 (fderiv ℝ labels) x (fun _ => 1) 1 :=
  h.labels_low.D_shift (by decide) (fun _ => by dominance)

lemma A_bd : A ≲ 1 := by
  have h : jac labels (wall rin) ≲ 1 := by
    refine Dom.tuple fun i => Dom.tuple fun j => ?_
    exact (((dlabels in_time.wall_near).val.eval (.const (axis (X 4) j))).coord i).trans
      (by dominance)
  exact (h.mm (J_bd in_time)).trans (by dominance)

lemma A_det : K.Mag 0 A.det := by
  have d : K.Mag 0 (jac aim.aim (wall rin - offset)).det :=
    (Ready.focus.aim in_time.wall_near.master).2
  have k : K.Mag 0 (J rin).det := in_time.axis.gc.rank
  unfold A labels
  simp only [Mat.det_mm, jac_eq, fderiv_comp_sub]
  simp only [← jac_eq]
  simpa only [add_zero] using! d.mul k

lemma A_ne : Ev (A.det ≠ 0) := by dominance only [A_det]
lemma A_inv : A.inv ≲ 1 :=
  (A_bd.mat_inv (b := 1) (by dominance only [A_det])).trans (by dominance)
lemma pick_bd : pick ≲ 1 :=
  Dom.of_clm fun v d => ((A_inv.mv d).clm eyes).trans (by dominance)

lemma pick_A : Ev (∀ v, pick (A.mv v) = eyes v) := by
  evt [A_ne] with d; intro v
  change eyes (A.inv.mv _) = _
  rw [Mat.inv_mv_mv d]

lemma sheet_event {s : ℋ ℝ} (ds : Ev (|s| ≤ shutter)) :
    Ev (let z := patch (ixt rin 0 s)
        ∀ i, i ≠ 3 → labels z i = labels (wall rin) i) := by
  have t : tiny s := by pay [ds]
  evt [(Ready.focus.sheet in_time.active).rides _ t, in_time.U_wall] with r w
  dsimp only
  have e : turn aim.O (ixt rin 0 s) = ixt rin 0 s := by
    rw [turn, xx_ixt, Mat.mv_zero, ixt_zero, ixt_last]
  rw [labels, patch, Tube.mapX, e, add_sub_cancel_right]
  intro i h
  cases i using tx_cases with
  | zero => exact r.1.trans w.symm
  | tx j =>
    rw [labels, wall, add_sub_cancel_right]
    exact congrFun r.2.1 j
  | last => exact (h rfl).elim

/-- The ruling vector projects to zero in the first three labels. -/
lemma d_sheet :
    Ev (∀ i, i ≠ 3 → A.mv (axis (X 4) 3) i = 0) := by
  have s : Ev (∀ s, |s| ≤ shutter → ∀ i, i ≠ 3 →
      labels (patch (ixt rin 0 s)) i = labels (wall rin) i) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun h => sheet_event h
  evt [s, in_time.wall_near.labels_low.uc.diff (by decide),
    in_time.axis.gc.uc_patch.diff le_top] with s l p
  have z : ixt rin (0 : X 2) 0 = ax rin := by funext i; fin_cases i <;> rfl
  have d := p.along_path (hasDerivAt_ixt_t rin 0 0) z
  have g := l.along_path d (by rw [z]; rfl)
  intro i h
  rw [A, Mat.mm_mv, J, jac_mv, jac_mv]
  apply (hasDerivAt_pi.mp g i).unique
  apply (hasDerivAt_const 0 (labels (wall rin) i)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) shutter_pos] with t ht
  exact s _ (by simpa using (Metric.mem_ball.mp ht).le) i h

lemma pick_last : Ev (pick (axis (X 4) 3) = 0) := by
  evt [d_sheet, pick_A, A_ne] with h p d
  let v := axis (X 4) 3
  let c := A.mv v 3
  have e : A.mv v = c • v := by
    funext i
    by_cases l : i = 3
    · subst i; simp [v, c]
    · rw [h i l]; simp [v, l]
  have n : c ≠ 0 := by
    intro z
    have t := Mat.inv_mv_mv d v
    rw [e, z, zero_smul, Mat.mv_zero] at t
    simpa [v] using congrFun t 3
  have y := p v
  rw [e, map_smul, show eyes v = 0 by funext i; fin_cases i <;> rfl] at y
  exact (smul_eq_zero.mp y).resolve_left n

lemma dv_bd (a : Near x) : dv x ≲ 1 :=
  Dom.of_clm fun _ d => (pick_bd.eval ((dlabels a).val.eval d)).trans (by dominance)

lemma dv_view (a : Near x) : Ev (HasFDerivAt view (dv x) x) := by
  evt [a.labels_low.uc.diff (by decide)] with d
  exact pick.hasFDerivAt.comp x d.hasFDerivAt

/-- At entrance `dv` on the true frame reads the two screen components
by construction (the zoom changes only longitudinal components).
True frame differs little from design frame, so `dv` matches `screen`. -/
lemma dv_in : dv (wall rin) - screen ≲ shutter := by
  refine Dom.of_clm fun v d => ?_
  let z : ℋ (X 4) := design.F.inv.mv v
  have b : z ≲ 1 := ((Dom.of_ordinary Ready.frame_inv).mv d).trans (by dominance)
  have c := (in_time.axis_frame.symm.mv (.refl b)).diff
  refine (((dv_bd in_time.wall_near).eval c).trans (by dominance)).congr ?_
  evt [leg_ok, V_in, pick_A] with h e p
  have g : ∀ y, dv (wall rin) ((jac patch (ax rin)).mv y) = eyes y := by
    intro y
    have r := p y
    rw [A, Mat.mm_mv, jac_mv] at r
    exact r
  rw [map_sub, e, Leg.frame_zero, Mat.mv_inv_mv h.det_pos.ne', Mat.mm_mv, g, sub_apply]
  congr 1
  change xx ((zoomM _).mv z) = xx z
  funext i
  simp [xx, zoomM, Mat.mv, Mat.one]
  fin_cases i <;> simp [zoom, tx]

/-- At equal U, the readouts are close if the Y labels are. -/
lemma view_pair (h : OpenU (U x)) :
    view x - view (wall (U x)) ≲ ‖sep x‖ := by
  let z : ℋ (X 4) := labels x - labels (wall (U x))
  have d : z - z 3 • axis (X 4) 3 ≲ ‖sep x‖ := by
    have a : Ev (z 0 = 0) := by
      evt [h.U_wall] with e
      exact sub_eq_zero.mpr e.symm
    have b : xx z ≲ ‖sep x‖ :=
      (show sep x ≲ ‖sep x‖ from by dominance).congr (by
        evt []; unfold z; rw [labels, labels, wall, add_sub_cancel_right]; rfl)
    refine Dom.tuple fun i => ?_
    cases i using tx_cases with
    | zero => simp; evrw [a]; dominance
    | tx j => simpa [tx_ne_last] using! b.coord j
    | last => simp; dominance
  refine ((pick_bd.eval d).trans (by dominance)).congr ?_
  evt [pick_last] with e
  rw [map_sub, map_smul, e, smul_zero, sub_zero, view, view, ← map_sub]

/-! ## Local estimates at a slow power scale -/

class Zoom [Epoch] where
  δ : ℋ ℝ
  pos : Ev (0 < δ)
  small : tiny δ
  slow : shutter ≲ δ ^ 8

export Zoom (δ)
variable [Zoom]

scoped macro &"zoom" " [" hs:term,* "]" : tactic =>
  `(tactic| dominance only [Zoom.pos, Zoom.small, Zoom.slow, Ready.price.1, Ready.price.2, $hs,*])

def Spot (x : ℋ (X 4)) := x - bend ≲ δ ^ 2
def Soon (t : ℋ ℝ) := t - design.t ≲ δ ^ 2

lemma spot_wall {u : ℋ ℝ} (h : OpenU u) : Spot (wall u) := by unfold Spot; zoom [h.wall_gap]

variable {s t r : ℋ ℝ}

lemma Soon.close (h : Soon t) : Close t := by
  unfold Soon at h; unfold Close; zoom [h]

lemma spot_track (a : Soon t) : Spot (track t) :=
  (dom_event a (a.close.like here a).pose.diff).via
    (bend_approach.trans (by zoom []))

namespace Spot
variable (a : Spot x)
include a

lemma near : Near x := by unfold Near; unfold Spot at a; zoom [a]
lemma time : Soon (x 0) := (show x - bend ≲ δ ^ 2 from a).coord 0
lemma add (d : y - x ≲ δ ^ 2) : Spot y := d.via a
lemma diff (b : Spot y) : x - y ≲ δ ^ 2 := Dom.via a (Dom.switch b)

lemma du_bd : du x ≲ 1 := a.near.dU_low.val

lemma dlabels_err (d : y - x ≲ r) (small : r ≲ δ ^ 2) :
    fderiv ℝ labels y - fderiv ℝ labels x ≲ r :=
  (mates_one d (fun _ h => dlabels (a.add (h.trans small)).near)).diff

lemma duel (d : y - x ≲ r) (small : r ≲ δ ^ 2) :
    du y - du x ≲ r :=
  (a.near.dU_match (by zoom [small]) d).diff

lemma vision (d : y - x ≲ r) (small : r ≲ δ ^ 2) :
    dv y - dv x ≲ r := by
  refine Dom.of_clm fun v h => ?_
  refine ((pick_bd.eval ((a.dlabels_err d small).eval h)).trans (by dominance)).congr ?_
  evt []; rw [sub_apply, map_sub]; rfl

/-- Derivative accuracy on our zoom. -/
lemma defocus : dv x - screen ≲ δ ^ 2 := by
  have b := spot_wall in_time
  have c : dv x - dv (wall rin) ≲ δ ^ 2 := b.vision (a.diff b) (by dominance)
  have d : dv (wall rin) - screen ≲ δ ^ 2 := dv_in.trans (by zoom [])
  exact c.via d

lemma linear (d : y - x ≲ r) (small : r ≲ δ ^ 2) :
    view y - view x - screen (y - x) ≲ δ ^ 2 * r := by
  refine dom_sub_linear d _ fun z dz => ?_
  have b := a.add (dz.trans small)
  exact ⟨(dv_view b.near).mono fun f => f.differentiableAt,
    b.defocus.congr ((dv_view b.near).mono fun f => by rw [f.fderiv])⟩

lemma U_lip (d : y - x ≲ r) (small : r ≲ δ ^ 2) :
    U y - U x ≲ r :=
  (dom_diff d fun _ h =>
    have b := a.add (h.trans small)
    ⟨b.near.U_low.uc.diff (by decide), b.du_bd⟩).trans (by dominance)

lemma pole_test : du x k - aim.a rin ≲ δ ^ 2 := by
  have b := spot_wall in_time
  have m : K.g.Mates (δ ^ 2) (du x) (du (wall rin)) :=
    ⟨a.du_bd, b.du_bd, b.duel (a.diff b) (by dominance)⟩
  exact (m.apply (runner_in.symm.mono (by zoom []))).diff.congr (by
    evt [in_time.dU_walk] with e; unfold du; rw [runner, map_smul, e]; simp)
end Spot

/-! ## Positivity of the U slope -/

structure Positive (x : ℋ ℝ) : Prop where
  pos : Ev (0 < x)
  mag : K.Mag 0 x

namespace Positive
variable (a : Positive t)
include a

lemma mul (b : Positive s) : Positive (t * s) :=
  ⟨by evt [a.pos, b.pos] with d f; exact mul_pos d f, by dominance only [a.mag, b.mag]⟩
lemma inv : Positive (t⁻¹) :=
  ⟨a.pos.mono fun d => inv_pos.mpr d, by dominance only [a.mag]⟩
lemma ne : Ev (t ≠ 0) := a.pos.mono fun d => d.ne'
lemma shift (d : s - t ≲ r) (small : tiny r) : Positive s := by
  have e : Ev (|s - t| < |t|) := by dominance only [a.mag, d, small]
  exact ⟨by evt [e, a.pos] with g h; price, by dominance only [a.mag, d, small]⟩
lemma congr (d : Ev (t = s)) : Positive s :=
  ⟨by evt [a.pos, d] with p e; rw [← e]; exact p, by evrw [← d]; exact a.mag⟩
end Positive

lemma wall_pos {u : ℋ ℝ} (h : OpenU u) : Positive (aim.a u) := ⟨h.focus.a_pos, h.speed⟩

lemma Spot.du_k (a : Spot x) : Positive (du x k) :=
  (wall_pos in_time).shift a.pole_test (by zoom [])

namespace Soon
variable (a : Soon t)
include a

lemma aff_k : K.g.Mates (δ ^ 2) (laff t) k :=
  ((aff_mate a.close).mono a).trans (lvel_in.mono (by zoom []))
lemma lvel_k : K.g.Mates (δ ^ 2) (lvel t) k :=
  (a.close.like here a).velocity.trans (lvel_in.mono (by zoom []))

lemma du_aff (b : Spot x) : Positive (du x (laff t)) :=
  b.du_k.shift ((Mates.refl b.du_bd).apply a.aff_k).diff (by zoom [])
lemma aff_pos : Positive (laff t 0) :=
  ⟨(sun_good t).mono fun g => g.velocity_pos, a.close.laff_mag⟩
lemma du_speed (b : Spot x) : Positive (du x (speed t)) :=
  (a.aff_pos.inv.mul (a.du_aff b)).congr (by
    evt [speed_aff t, a.aff_pos.ne] with e n
    nth_rw 2 [e]
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ n])

lemma dv_aff (b : Spot x) : dv x (laff t) ≲ δ ^ 2 :=
  have m : K.g.Mates (δ ^ 2) (dv x) screen := ⟨dv_bd b.near, screen_bd, b.defocus⟩
  (m.apply a.aff_k).diff.congr (screen_k.mono fun e => by rw [e, sub_zero])

lemma screen_speed : screen (speed t) ≲ δ ^ 2 := by
  have b : screen (laff t) ≲ δ ^ 2 :=
    ((Mates.refl screen_bd).apply a.aff_k).diff.congr
      (screen_k.mono fun e => by rw [e, sub_zero])
  have d : laff t 0 • screen (speed t) ≲ δ ^ 2 :=
    b.congr ((speed_aff t).mono fun e => by nth_rw 1 [e]; rw [map_smul])
  dominance only [a.aff_pos.mag, d]

lemma between {u : ℋ ℝ} (b : Soon s) (d : Ev (u ∈ Set.uIcc t s)) : Soon u := by
  refine Dom.via ?_ a
  refine ((Dom.via b (Dom.switch a)).mono_left ?_)
  evt [d]; rcases Set.mem_uIcc.mp d with ⟨x, y⟩ | ⟨x, y⟩ <;> price

lemma step (b : Soon s) : track t - track s ≲ t - s :=
  dom_event (by dominance) (a.close.like b.close (by dominance)).pose.diff

lemma step_screen (b : Soon s) :
    screen (track t - track s) ≲ δ ^ 2 * (t - s) := by
  simp only [map_sub]
  refine (dom_interval (r := δ ^ 2) (f := fun v => screen (track v)) ?_).trans ?_
  · intro u d
    exact ⟨_, (track_deriv u).mono (fun p => screen.hasFDerivAt.comp_hasDerivAt _ p),
      (b.between a d).screen_speed⟩
  · dominance
end Soon

lemma mvt (s t : ℋ ℝ) (f f' : ℋ (ℝ → ℝ))
    (h : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) → Ev (HasDerivAt f (f' u) u)) :
    ∃ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) ∧ Ev (f t - f s = f' u * (t - s)) := by
  have d : Ev (∀ u ∈ Set.uIcc s t, HasDerivAt f (f' u) u) := Ev.forall_imp.mpr h
  exact Ev.exists_and.mp (d.mono fun e => mvt_uIcc e)

lemma Soon.step_U (a : Soon t) (b : Soon s) :
    t - s ≲ U (track t) - U (track s) := by
  obtain ⟨u, d, e⟩ := mvt s t (fun v => U (track v)) (fun v => du (track v) (speed v)) (by
    intro u d
    evt [(spot_track (b.between a d)).near.U_low.uc.diff (by decide), track_deriv u] with f g
    exact f.hasFDerivAt.comp_hasDerivAt _ g)
  have z := b.between a d
  dominance only [e, (z.du_speed (spot_track z)).mag]

/-- Comparing two events at equal U, each close to the free trajectory,
possibly at different times. -/
lemma paired (a : Soon t) (b : Soon s)
    (d : x - track t ≲ r) (f : y - track s ≲ r)
    (p : Ev (U x = U y)) (small : r ≲ δ ^ 2) :
    t - s ≲ r ∧ x - y ≲ r := by
  have dt : t - s ≲ r := by
    refine (a.step_U b).trans (((spot_track a).U_lip d small).switch.via ?_)
    evrw [p]; exact (spot_track b).U_lip f small
  exact ⟨dt, d.via (((a.step b).trans dt).via f.switch)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch
