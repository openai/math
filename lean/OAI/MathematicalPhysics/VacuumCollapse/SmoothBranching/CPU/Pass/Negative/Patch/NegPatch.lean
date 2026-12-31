module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.NegBorder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Interpolate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Shrinking the aperture

Before working the critical point estimates (Ci), choose a fixed positive
test aperture and, much smaller, pose-patch radius. Collect estimates
especially for changes of face charts. This is the preparation stage; no
kicks here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Negative.Patch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Param Ch Bichar
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "yc" => Budget.level YY

def pos4 (f : Face) (v : V 4) : V 3 := f.pos (v 0) (sp v)
def jac4 (f : Face) (v : V 4) := jacmat (f.pos (v 0)) (sp v)
def cov4 (f : Face) (v : V 4) := covGrad f (v 0) (sp v)
def mark (f : Face) : Phase := (sp f.center, cov4 f f.center)

structure Warm (f : Hy Face) (v : Hy (V 4)) : Prop where
  jet : JetAt yc J 1 (pos4 f) v
  jac : ‖jac4 f v‖ ≲[yc] 1
  det : (jac4 f v).det ≐[yc] 1
  cov : ‖cov4 f (f.loc v)‖ ≐[yc] 1

lemma norm_blk_le (A : Mat 4 4) : ‖FaceJac.blk A‖ ≤ ‖A‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mpr fun _ _ =>
    Matrix.norm_entry_le_entrywise_sup_norm A

lemma warm {f : Hy Face} (h : SharpFace f) : OnPatch YY 0 (Warm f) := by
  refine (h.pos.and (h.pos_det.and ((h.pull_loc h.covGrad).and
    (h.bound_loc.and h.loc_diff)))).mono ?_
  rintro v ⟨hp, hd, hc, hj, hf⟩
  refine ⟨hp, .norm_of_le ?_ hj, hd, hc⟩
  exact hf.mono fun hi => by rw [jac4, ← f.loc_blk (z := v) hi]; exact norm_blk_le _

section
variable [Scale]

structure Twin (f g : Hy Face) (v w : Hy (V 4)) (ε : Hy ℝ) : Prop where
  pos : ‖pos4 f v - pos4 g w‖ ≲[sub] ε
  jac : ‖jac4 f v - jac4 g w‖ ≲[sub] ε
  cov : ‖cov4 f (f.loc v) - cov4 g (g.loc w)‖ ≲[sub] ε

lemma lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x y : Hy E} {ε : Hy ℝ}
    (h : OnPatch YY x (fun t => JetAt yc 1 1 f t))
    (d : ‖x - y‖ ≲[sub] ε) (tiny : ε ≺[sub] 1) :
    ‖f x - f y‖ ≲[sub] ε := by
  have dy := (d.trans_strict tiny).norm_gap_symm.antitone level_le_sub
  exact ((halo_lipschitz (fun _ => h.halo) (FacePatch.small_self x) dy).mono level_le_sub).trans d
lemma twin {f g : Hy Face} {d : Hy ℝ} (hf : SharpFace f) (hg : SharpFace g)
    (h : NearFace f g d) (tiny : hh ^ d ≺[sub] 1) :
    OnPatch YY 0 (fun v => ∀ (w : Hy (V 4)) (ε : Hy ℝ), hh ^ d ≲[sub] ε →
      ε ≺[sub] 1 → ‖v-w‖ ≲[sub] ε → Twin f g v w ε) := by
  have hk : Ev (1 < J) := (Std.const (k := 0) 1).lt_giant (by decide)
  have cg : OnPatch YY 0 (fun v : Hy (V 4) =>
      OnPatch YY (f.loc v) (fun x => JetAt yc 1 1 (cov4 g) x)) :=
    hf.pull_loc (((hg.covGrad_k hk).of_close (h.center_small tiny)).patch)
  have cs := hf.pull_loc (h.covGrad hf hg tiny)
  have jm := hf.loc_cd1.and hg.loc_cd1
  refine ((cs.and cg).and ((jm.and h.loc).and (hg.shift.patch.and
    ((hg.jac_loc hk).patch.and hg.loc_diff.patch)))).mono ?_
  rintro v ⟨⟨dc, gc⟩, ⟨⟨cf, cgv⟩, dl⟩, gs, gj, gd⟩ w ε dd tt dw
  have loc : ‖f.loc v - g.loc w‖ ≲[sub] ε := by
    refine (dl.val.trans dd).norm_gap_trans ?_
    have hl := lip (gs.mono fun _ u => u.of_le FacePatch.one_le_J) dw tt
    simpa only [Face.shift, sub_sub_sub_cancel_right] using hl
  refine ⟨?_, ?_, (dc.trans dd).norm_gap_trans (without_expected_type lip gc loc tt)⟩
  · refine .norm_of_le (.of_forall ?_) loc
    intro
    rw [pos4, pos4, ← Face.sp_loc, ← Face.sp_loc, ← sp_sub]
    exact norm_sp_le _
  · have jv := (dl.of_le (.of_forall (giant_pos _))).jacmat_sub (k := 0) cf cgv
    refine .norm_of_le ?_ ((jv.val.trans dd).norm_gap_trans (lip gj dw tt))
    have cw := gd.halo ((dw.trans_strict tt).norm_gap_symm.antitone level_le_sub)
    filter_upwards [cf, cw] with i hi hi'
    rw [jac4, jac4, ← f.loc_blk (z := v) (hi.differentiableAt one_ne_zero), ← g.loc_blk hi']
    exact norm_blk_le (jacmat f.loc v - jacmat g.loc w)

omit [Scale] in
lemma normed_close {e f : Hy Phase} (hx : ‖e.1 - f.1‖ ≺[yc] 1)
    (hk : ‖e.2 - f.2‖ ≺[yc] 1) (hf : ‖f.2‖ ≐[yc] 1) :
    ‖normed e - normed f‖ ≺[yc] 1 := by
  have h : ‖e - f‖ ≺[yc] 1 := by
    refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) (hx.add hk)
    exact .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  exact (PhaseGap.of_diff le_rfl hf.2 h
    (.norm_gap_symm (.refl _))).symm.normed_gap.trans_strict h

lemma marks_close {f g : Hy Face} {d : Hy ℝ} (hf : SharpFace f) (hg : SharpFace g)
    (h : NearFace f g d) (tiny : hh ^ d ≺[sub] 1) :
    ‖normed (mark f) - normed (mark g)‖ ≺[yc] 1 :=
  normed_close (FacePatch.small_sp_sub (h.center_small tiny))
    ((((h.covGrad hf hg tiny).center.trans_strict tiny).antitone level_le_sub).norm_gap_trans
      (hg.covGrad_close (h.center_small tiny))) hg.covGrad.center

end

structure Plate (n : ℕ) extends Negative n where
  c : Coeff
  origin : ℝ
  b : Bow
  δ : ℝ
  E : ℝ

abbrev Plate.raw {n : ℕ} (N : Plate n) := N.toNegative

def Plate.Y₀ {n : ℕ} (N : Plate n) (z : W) := N.raw.center z N.b

def in4 (z : W) (u : ℝ) := tx (z (.src 0)) (seat z u)
def out4 (z : W) := tx (z (.dst 0)) (target z)

structure Fixed (a : Hy ℝ) : Prop where
  std : Std YY a
  pos : Ev (0 < a)

section

variable [Scale] [Gait] [Master] {n : Hy ℕ}

abbrev Good (N : Family (Plate n)) :=
  Pre N.raw N.origin N.c

abbrev Clean (N : Family (Plate n)) :=
  Base N.raw N.origin N.c N.b N.δ N.E

abbrev High (N : Family (Plate n)) :=
  Raised N.raw N.origin N.c

structure Panel (N : Family (Plate n)) (a : Hy ℝ) (z : Hy W) : Prop where
  good : Good N
  here : Here a z
  fixed : Fixed a
  cuts : Cuts N.raw N.origin z
  src (u : Hy ℝ) : Ev (|u| ≤ a) → Warm N.src (in4 z u)
  dst : Warm N.dst (out4 z)

structure Taller (N : Family (Plate n)) (a : Hy ℝ) (z : Hy W) : Prop where
  high : High N
  src (u : Hy ℝ) : Ev (|u| ≤ a) → Typed (b0/10) 0 (pos4 N.src) (in4 z u)
  dst : Typed (b0/10) 0 (pos4 N.dst) (out4 z)

structure Trip (N : Family (Plate n)) (a : Hy ℝ) (z : Hy W) : Prop
    extends Panel N a z where
  clean : Clean N
  goal : OnTarget N.b N.δ N.E (pose z)
  stable : ∃ θ : Hy ℝ, Ev (4*a ≤ θ) ∧ Stability N.b (pose z) θ false
  inner : Ev (∀ t ∈ N.b.times (pose z), rad (N.b.path (pose z) t).1 ≤ 0.1289)
  label : Ev (|N.b.u (pose z)| ≤ a/4)
  left : Ev (sightGap N.src (N.b.start (pose z)) ≤ a/4)
  right : Ev (sightGap N.dst (N.b.finish (pose z)) ≤ a/4)

/-- Comparison data sufficient for an encounter; no phase comparison
fact is necessary. -/
structure Edge (M N : Family (Plate n)) (d : Hy ℝ) : Prop where
  medium : MediumNear M.origin (metric M.c) (metric N.c) d
  src : NearFace M.src N.src d
  dst : NearFace M.dst N.dst d
  tick {i : Hy ℕ} : Ev (0 < i ∧ i ≤ n) → M.tick i - N.tick i ≲[sub] hh ^ d
  tiny : hh ^ d ≺[sub] 1

def Plate.castRay {n : ℕ} (M : Plate n) (w : W) (i : ℕ) (e : Phase) :=
  ray (metric M.c) (M.time w i) e (M.time w (i+1))

structure Encounter (M N : Family (Plate n)) (a : Hy ℝ) (w z : Hy W) (γ : Hy ℝ) :
    Prop where
  panel : Panel M a w
  trip : Trip N a z
  tiny : γ ≺[sub] 1
  dist : ‖w - z‖ ≲[sub] γ
  time {i : Hy ℕ} : Ev (i ≤ n+1) → M.time w i - N.time z i ≲[sub] γ
  mark_l : ‖normed (mark M.src) - normed (mark N.src)‖ ≺[yc] 1
  mark_r : ‖normed (mark M.dst) - normed (mark N.dst)‖ ≺[yc] 1
  src {u v ε : Hy ℝ} : ε ≺[sub] 1 → γ ≲[sub] ε → Ev (|u| ≤ a) → u - v ≲[sub] ε →
    Twin M.src N.src (in4 w u) (in4 z v) ε
  dst {ε : Hy ℝ} : γ ≲[sub] ε → Twin M.dst N.dst (out4 w) (out4 z) ε
  move {ε : Hy ℝ} {e f : Hy Phase} {i : Hy ℕ} :
    γ ≲[sub] ε → Ev (i ≤ n) → PhaseGap sub ε e f →
      PhaseGap sub ε (M.castRay w i e) (N.castRay z i f)

end

lemma pose_norm (z : W) : ‖pose z‖ ≤ ‖z‖ := by
  rw [pose, Prod.norm_mk, norm_tx, norm_tx]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (.src i))
    (max_le (norm_le_pi_norm ..) (max_le (norm_le_pi_norm ..) ?_))
  exact (norm_sp_le _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    fun i => norm_le_pi_norm z (.dst i))

lemma pose_diff (w z : W) : ‖pose w - pose z‖ ≤ ‖w-z‖ := by
  rw [← poseL_apply, ← poseL_apply, ← map_sub]
  exact pose_norm _

lemma in_norm {z : W} {u a : ℝ} (hz : ‖pose z‖ ≤ a) (hu : |u| ≤ a) :
    ‖in4 z u‖ ≤ a := by
  have h : ‖(pose z).1‖ ≤ a := (le_max_left _ _).trans hz
  rw [in4, seat, norm_tx, norm_tx]
  exact max_le ((norm_le_pi_norm (pose z).1 0).trans h) (max_le hu ((norm_sp_le _).trans h))

lemma out_eq (z : W) : out4 z = (pose z).2 :=
  tx_sp (pose z).2

lemma out_norm (z : W) : ‖out4 z‖ ≤ ‖pose z‖ := by
  rw [out_eq]
  exact le_max_right _ _

lemma in_sub (w z : W) (u v : ℝ) :
    in4 w u - in4 z v = in4 (w-z) (u-v) := by
  have hp : pose (w-z) = pose w - pose z := map_sub poseL w z
  rw [in4, in4, in4, seat, seat, seat, hp, Prod.fst_sub, sp_sub, tx_sub]
  exact (tx_sub ..).symm

lemma here_in {a u : Hy ℝ} {z : Hy W} (hz : Here a z) (hu : Ev (|u| ≤ a)) :
    Ev (‖in4 z u‖ ≤ a) :=
  filter_all _ => in_norm ¡hz.pose ¡hu

lemma here_out {a : Hy ℝ} {z : Hy W} (hz : Here a z) :
    Ev (‖out4 z‖ ≤ a) :=
  filter_all _ => (out_norm _).trans ¡hz.pose

lemma here_mono {r a : Hy ℝ} {z : Hy W} (hz : Here r z) (hr : Ev (r ≤ a)) :
    Here a z :=
  ⟨filter_all _ => (¡hz.pose).trans ¡hr, hz.pos, hz.q⟩

lemma Fixed.quarter {x : Hy ℝ} (h : Fixed x) : Fixed (x/4) :=
  ⟨h.std.map (·/4), h.pos.mono fun hi => div_pos hi (by norm_num)⟩

lemma Fixed.bounds {x y : Hy ℝ} (h : Fixed x) (hy : y ≺[yc] 1) :
    Ev (y ≤ x) :=
  (OnPatch.small_lt hy h.std h.pos).mono fun hi => hi.le

lemma Fixed.shrink {x : Hy ℝ} (h : Fixed x) :
    ByRadius YY (fun a => Ev (a ≤ x)) :=
  ⟨x, h.std, h.pos, fun _ => id⟩

section

variable [Scale] [Gait]

omit [Scale] [Gait] in
lemma time_jump {n : ℕ} (N : Negative n) (z : W) (i : ℕ) :
    |N.time z i - N.time 0 i| ≤ ‖pose z‖ := by
  simp only [time, Pi.zero_apply, add_zero]
  split
  · rw [add_sub_cancel_left]
    exact (norm_le_pi_norm (pose z).1 0).trans (le_max_left ..)
  split
  · rw [add_sub_cancel_left]
    exact (norm_le_pi_norm (pose z).2 0).trans (le_max_right ..)
  rw [sub_self, abs_zero]
  exact norm_nonneg _

omit [Scale] [Gait] in
lemma grid_mono {n : ℕ} {t : ℕ → ℝ} {r : ℝ}
    (h : ∀ i ≤ n, t (i+1) - t i ∈ Set.Ioc 0 r)
    (i j : ℕ) (ij : i ≤ j) (hj : j ≤ n+1) : t i ≤ t j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj' := Nat.le_of_succ_le_succ hj
    exact (ih (Nat.le_succ_of_le hj')).trans (sub_pos.mp (h j hj').1).le

omit [Scale] [Gait] in
private lemma transfer_add {x y x' y' : ℝ} (hx : |x - x'| ≤ 1)
    (hy : |y - y'| ≤ 1) (h : x ≤ y) :
    |y' - x' + 1| ≤ 3 * |y - x + 1| := by
  rw [abs_of_nonneg (add_nonneg (sub_nonneg.mpr h) zero_le_one)]
  rw [abs_le] at *
  constructor <;> linarith

lemma cuts_patch [Master] {n : Hy ℕ} {N : Family (Plate n)} (h : Good N) :
    ByRadius YY (fun r => ∀ z : Hy W, Ev (‖pose z‖ ≤ r) → Cuts N.raw N.origin z) := by
  let short : Hy (W → Prop) := fun z =>
    ∀ i ≤ n, N.time z (i+1) - N.time z i ∈ Set.Ioc 0 step
  have c₀ := h.cuts 0 (by
    simp only [← poseL_apply, map_zero]
    simpa only [sub_self] using (FacePatch.small_self (b := yc) (0 : Hy Aim)))
  have cp : OnPatch YY 0 (fun w : Hy Aim => Ev (short (repack 0 w))) := by
    refine OnPatch.of_ev (p := fun w => short (repack 0 w)) fun w hw =>
      (h.cuts _ ?_).short
    simpa only [pose_repack, sub_zero] using hw
  obtain ⟨r, hr, hp, c⟩ := (cp.and .one).radius_zero
  refine ⟨r, hr, hp, fun s hs z hz => ?_⟩
  obtain ⟨hs, h1⟩ := c s hs (pose z) hz
  simp only [sub_zero] at h1
  change Ev (short z) at hs
  refine ⟨hs, ?_, ?_⟩
  · intro i j hij
    refine (c₀.sparse i j hij).trans (Budget.of_at _ (Budget.const _ 3) ?_)
    filter_upwards [hs, h1, hij] with u hu h1 hij
    change |N.time 0 j - N.time 0 i + 1| ≤ 3 * |N.time z j - N.time z i + 1|
    exact transfer_add ((time_jump N.raw z i).trans h1) ((time_jump N.raw z j).trans h1)
      (grid_mono hu i j hij.2.1 hij.2.2)
  · intro i hi
    refine (c₀.near hi).trans (NearTime.of_lim h.art.ok ?_)
    exact Budget.Bound.of_abs_le (filter_all _ =>
      (time_jump N.raw z i).trans ((¡h1).trans (le_abs_self _)))

end

section

/-! Two rounds of shrinking: first the test aperture, then the pose radius. -/

def Choose (p : Hy ℝ → Hy ℝ → Prop) :=
  ByRadius YY (fun a => Fixed a → ByRadius YY (p a))

namespace Choose

variable {p q : Hy ℝ → Hy ℝ → Prop}

lemma and (hp : Choose p) (hq : Choose q) : Choose (fun a r => p a r ∧ q a r) := by
  obtain ⟨m, hm, hm', both⟩ := ByRadius.and hp hq
  refine ⟨m, hm, hm', fun a ha fa => ?_⟩
  exact ((both a ha).1 fa).and ((both a ha).2 fa)

lemma mono (hp : Choose p) (h : ∀ a r : Hy ℝ, Fixed a → p a r → q a r) : Choose q := by
  obtain ⟨m, hm, hm', c⟩ := hp
  refine ⟨m, hm, hm', fun a ha fa => ?_⟩
  obtain ⟨r, hr, hr', d⟩ := c a ha fa
  exact ⟨r, hr, hr', fun s hs => h a s fa (d s hs)⟩

lemma first {p : Hy ℝ → Prop} (h : ByRadius YY p) :
    Choose (fun a _ => p a) :=
  let ⟨m, hm, hm', c⟩ := h
  ⟨m, hm, hm', fun a ha fa => ⟨a, fa.std, fa.pos, fun _ _ => c a ha⟩⟩

lemma next (h : ∀ a : Hy ℝ, Fixed a → ByRadius YY (p a)) :
    Choose p :=
  ⟨1, .const _, .of_forall one_pos, fun a _ => h a⟩

lemma smaller : Choose (fun a r => Ev (r ≤ a)) :=
  next fun a ha => ⟨a, ha.std, ha.pos, fun _ => id⟩

lemma out (h : Choose p) :
    ∃ a r : Hy ℝ, Fixed a ∧ Fixed r ∧ Ev (r ≤ a) ∧ p a r :=
  let ⟨a, ha, ha', c⟩ := ByRadius.out (smaller.and h)
  let ⟨r, hr, hr', d⟩ := (c ⟨ha, ha'⟩).out
  ⟨a, r, ⟨ha, ha'⟩, ⟨hr, hr'⟩, d⟩

end Choose

def AtEach (p : Hy ℝ → Hy W → Prop) (a r : Hy ℝ) : Prop :=
  ∀ z : Hy W, Here r z → p a z

variable [Scale] [Gait] [Master] {n : Hy ℕ} {M N : Family (Plate n)}

lemma panels (h : Good N) : Choose (AtEach (Panel N)) := by
  have cuts := Choose.first (cuts_patch h)
  have l := Choose.first (warm h.src).radius_zero
  have r := Choose.first (warm h.dst).radius_zero
  refine ((l.and r).and (cuts.and .smaller)).mono ?_
  rintro a _ ha ⟨⟨hl, hr⟩, hc, hs⟩ z hz
  have hz' := here_mono hz hs
  exact ⟨h, hz', ha, hc z hz'.pose, fun _ hu => hl _ (here_in hz' hu), hr _ (here_out hz')⟩

lemma tall (h : High N) : Choose (AtEach (Taller N)) := by
  let : Fact Scale.Ok := ⟨h.art.ok⟩
  have l := Choose.first h.soft_src.pos.radius_zero
  have r := Choose.first h.soft_dst.pos.radius_zero
  refine ((l.and r).and .smaller).mono ?_
  rintro a _ ha ⟨⟨hl, hr⟩, hs⟩ z hz
  have hz' := here_mono hz hs
  exact ⟨h, fun _ hu => (hl _ (here_in hz' hu)).2, (hr _ (here_out hz')).2⟩

end

lemma overshoot_range : Ev (0 ≤ overshoot ∧ overshoot ≤ 1) := by
  refine .of_forall ?_
  intro
  have h : 1 ≤ Λ := by unfold Λ; exact_mod_cast (show 1 ≤ giant 1120 from giant_pos _)
  have h0 := zero_lt_one.trans_le h
  exact ⟨div_nonneg (by norm_num) h0.le,
    (div_le_one h0).mpr ((by norm_num : (0.05:ℝ) ≤ 1).trans h)⟩

lemma overshoot_tiny [Scale] (ok : Scale.Ok) :
    hh ^ (1 + overshoot) ≺[sub] 1 := by
  have h := ok.rpow_le (overshoot_range.mono fun h => le_add_of_nonneg_right (a := 1) h.1)
  simp only [Real.rpow_one] at h
  exact h.trans_strict ok.strict

/-! ### Ends of the clean family -/

def bearing (f : Face) (v : V 4) := cov4 f (f.loc v)

structure Forward [Scale] (f : Hy Face) (v : Hy (V 4)) (e : Hy Phase) : Prop where
  pos : Ev (e.1 = pos4 f v)
  slope : ‖e.2 - bearing f v‖ ≲[sub] hh ^ (1 + overshoot)

section

variable [Scale] {f : Hy Face} {v : Hy (V 4)} {e : Hy Phase}

lemma Forward.close (h : Forward f v e) (ok : Scale.Ok) :
    ‖e.2 - bearing f v‖ ≺[yc] 1 :=
  (h.slope.trans_strict (overshoot_tiny ok)).antitone level_le_sub

lemma Forward.unit (h : Forward f v e) (ok : Scale.Ok) (w : Warm f v) :
    ‖e.2‖ ≐[yc] 1 :=
  .trans (.norm_of_close ((h.close ok).trans_bound w.cov.2)) w.cov

lemma Forward.stamp (h : Forward f v e) (ok : Scale.Ok) (hf : SharpFace f)
    (hv : ‖v‖ ≺[yc] 1) : sightGap f e ≺[yc] 1 := by
  have hl := hf.loc_small hv
  refine normed_close ?_ ((h.close ok).norm_gap_trans (hf.covGrad_close hl)) hf.covGrad.center
  exact FacePatch.small_congr (FacePatch.small_sp_sub hl) (h.pos.mono fun hi => by
    rw [Face.sp_loc, hi]; rfl)

variable [Gait] [Master] {n : Hy ℕ} {N : Family (Plate n)} {z : Hy W}

abbrev Shot (N : Family (Plate n)) (z : Hy W) :=
  OnTarget N.b N.δ N.E (pose z)

lemma Clean.forward_src (hc : Clean N) (h : Shot N z) :
    Forward N.src (in4 z (N.b.u (pose z))) (N.b.start (pose z)) := by
  have pos : Ev ((N.b.start (pose z)).1 = pos4 N.src (in4 z (N.b.u (pose z)))) := by
    filter_upwards [h.atLeft, hc.bow_src] with i hi he
    rw [hi, Bow.inPos, he, pos4, in4, tx_zero, sp_tx]
    rfl
  refine ⟨pos, .trans (.norm_ev_eq ?_) h.left⟩
  filter_upwards [pos, hc.bow_src] with i hi he
  rw [bearing, cov4, Face.time_loc, Face.sp_loc, hi, Bow.l, he]
  rfl

lemma Clean.forward_dst (hc : Clean N) (h : Shot N z) :
    Forward N.dst (out4 z) (N.b.finish (pose z)) := by
  have pos : Ev ((N.b.finish (pose z)).1 = pos4 N.dst (out4 z)) := by
    filter_upwards [h.atRight, hc.bow_dst] with i hi he
    rw [hi, Bow.outPos, he, pos4, out_eq]
  refine ⟨pos, .trans (.norm_ev_eq ?_) h.right⟩
  filter_upwards [pos, hc.bow_dst] with i hi he
  rw [bearing, cov4, Face.time_loc, Face.sp_loc, hi, Bow.r, he]
  rfl

lemma Clean.small (hc : Clean N) (h : Shot N z) (hz : ‖pose z‖ ≺[yc] 1) :
    (|N.b.u (pose z)| ≺[yc] 1) ∧
    (sightGap N.src (N.b.start (pose z)) ≺[yc] 1) ∧
    (sightGap N.dst (N.b.finish (pose z)) ≺[yc] 1) := by
  have ok := hc.art.ok
  have hv : sp (pose z).2 0 ≺[yc] 1 := by
    refine Budget.Bound.trans_strict (.of_abs_le (.of_forall ?_)) hz
    exact ((norm_le_pi_norm _ 0).trans (norm_sp_le _)).trans
      ((le_max_right ‖(pose z).1‖ _).trans (le_abs_self _))
  have hu : |N.b.u (pose z)| ≺[yc] 1 := by
    have hu0 := ((h.label.trans_strict (overshoot_tiny ok)).antitone level_le_sub).add
      (hv.add hc.delta)
    simp only [sub_add_cancel] at hu0
    exact Budget.Bound.trans_strict (.of_abs_le (.of_forall (abs_abs _).le)) hu0
  refine ⟨hu, (hc.forward_src h).stamp ok hc.src ?_, (hc.forward_dst h).stamp ok hc.dst ?_⟩
  · refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) (hz.add hu)
    exact .of_forall (in_norm (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  · exact Budget.Bound.trans_strict
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (out_norm _))) hz

def Small {n : ℕ} (N : Plate n) (a : ℝ) (x : Aim) : Prop :=
  |N.b.u x| ≤ a/4 ∧ sightGap N.src (N.b.start x) ≤ a/4 ∧
    sightGap N.dst (N.b.finish x) ≤ a/4

lemma small_patch (h : Clean N) {a : Hy ℝ} (ha : Fixed a) :
    OnPatch YY 0 (fun x : Hy Aim => Ev (Small N a x)) := by
  obtain ⟨θ, hθ, hp, p⟩ := h.full
  refine OnPatch.of_ev (p := Small N a) fun x hx => ?_
  have hz : ‖pose (repack 0 x)‖ ≺[yc] 1 := by simpa only [pose_repack, sub_zero] using hx
  obtain ⟨hl, h1, h2⟩ := h.small
    (p _ ((show Fixed θ from ⟨hθ, hp⟩).bounds hz)).1 hz
  simp only [pose_repack] at hl h1 h2
  exact (ha.quarter.bounds hl).and ((ha.quarter.bounds h1).and (ha.quarter.bounds h2))

lemma trips (h : Clean N) : Choose (AtEach (Trip N)) := by
  obtain ⟨θ, hθ, hp, p⟩ := h.full
  obtain ⟨s, hs, hs'⟩ := h.inner
  have ft : Fixed θ := ⟨hθ, hp⟩
  have fs : Fixed s := ⟨hs, hs'.left⟩
  have b := Choose.first ((ft.shrink.and ft.quarter.shrink).and fs.shrink)
  have c : Choose (fun a r => ∀ y : Hy Aim, Ev (‖y‖ ≤ r) → Ev (Small N a y)) :=
    Choose.next fun a ha => (small_patch h ha).radius_zero
  refine ((panels h.toPre).and (b.and c)).mono ?_
  rintro a r ha ⟨l, ⟨⟨aθ, aθ'⟩, aS⟩, d⟩ z hz
  have hz' := (l z hz).here
  obtain ⟨target', stable⟩ := p _ (here_mono hz' aθ).pose
  have small := d _ hz.pose
  refine ⟨l z hz, h, target', ⟨θ, ?_, stable⟩, ?_,
    small.left, small.right.left, small.right.right⟩
  · exact aθ'.mono fun hi => by linarith only [hi]
  · filter_upwards [hs', (here_mono hz' aS).pose] with i hs hi using hs.2 _ hi

end

lemma coord_le {ι : Type} [Fintype ι] {x y : Hy (ι → ℝ)} {b : Budget} {d : Hy ℝ}
    (h : ‖x-y‖ ≲[b] d) (i : Hy ι) :
    x i - y i ≲[b] d :=
  .trans (.of_abs_le (.of_forall ((norm_le_pi_norm (x-y) i).trans (le_abs_self _)))) h

lemma le_more {n i : Hy ℕ} (hi : Ev (i ≤ n)) : Ev (i ≤ n+1) :=
  hi.mono fun h => Nat.le_succ_of_le h

lemma succ_more {n i : Hy ℕ} (hi : Ev (i ≤ n)) : Ev (i+1 ≤ n+1) :=
  hi.mono fun h => Nat.succ_le_succ h

/-! ### Pair estimates -/

section

variable [Scale] {n : Hy ℕ} {M N : Family (Plate n)} {a d γ : Hy ℝ}
  {w z : Hy W}

lemma Edge.refl (tiny : hh ^ d ≺[sub] 1) : Edge N N d where
  medium := by
    constructor
    · intros
      simp only [sub_self, norm_zero, zero_div]
      exact .zero
    · intros
      simp only [phaseErr, sub_self, norm_zero, zero_div, add_zero]
      exact .zero
  src := NearFace.refl ..
  dst := NearFace.refl ..
  tick _ := .gap_self ..
  tiny := tiny

lemma Edge.time (h : Edge M N d)
    (hd : hh ^ d ≲[sub] γ) (hw : ‖w-z‖ ≲[sub] γ)
    {i : Hy ℕ} (hi : Ev (i ≤ n+1)) :
    M.time w i - N.time z i ≲[sub] γ := by
  have cases' : Ev (i = 0 ∨ i = n+1 ∨ (0 < i ∧ i ≤ n)) := hi.mono fun _ => by omega
  simp only [ev_or] at cases'
  rcases cases' with c|c|c
  · refine .trans (.of_ev_eq ?_)
      (((coord_le h.src.center 0).trans hd).add (coord_le hw (.src 0)))
    exact c.mono fun hi => by rw [hi, time_zero, time_zero, add_sub_add_comm]
  · refine .trans (.of_ev_eq ?_)
      (((coord_le h.dst.center 0).trans hd).add (coord_le hw (.dst 0)))
    exact c.mono fun hi => by rw [hi, time_last, time_last, add_sub_add_comm]
  · refine .trans (.of_ev_eq ?_) ((h.tick c).trans hd)
    exact c.mono fun hi => by rw [time_mid _ _ hi.1 hi.2, time_mid _ _ hi.1 hi.2]

variable [Gait] [Master]

lemma Panel.span (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    Ev (|M.time w (i+1) - M.time w i| ≤ step) := by
  filter_upwards [p.cuts.short, hi] with j h hi
  obtain ⟨hp, hs⟩ := h i hi
  rw [abs_of_pos hp]
  exact hs

lemma Panel.span_lim [Tempo] (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    Lim (M.time w (i+1) - M.time w i) :=
  Budget.Bound.of_abs_le (filter_all _ =>
    ((¡(p.span hi)).trans ¡step_le_one).trans (le_abs_self _))

variable [Tempo]

lemma Edge.move (h : Edge M N d) (p : Panel M a w) (q : Panel N a z)
    (hd : hh ^ d ≲[sub] γ) (tiny : γ ≺[sub] 1) (hw : ‖w-z‖ ≲[sub] γ)
    {i : Hy ℕ} (hi : Ev (i ≤ n)) {ε : Hy ℝ} (he : γ ≲[sub] ε)
    {e f : Hy Phase} (g : PhaseGap sub ε e f) :
    PhaseGap sub ε (M.castRay w i e) (N.castRay z i f) := by
  have m := p.good.art.medium
  have hs := p.cuts.near (le_more hi)
  have ds := h.time hd hw (le_more hi)
  have dt := h.time hd hw (succ_more hi)
  have dlim := ((ds.gap_symm.trans_strict tiny).antitone level_le_sub).bound
  have hs' := hs.trans (NearTime.of_lim m.ok dlim)
  have l := q.span_lim hi
  have g₁ := m.gap_times hs (p.span_lim hi) dlim l (ds.trans he) (dt.trans he) g
  have fr := m.freq hs' l g.right
  have g₂ := PhaseGap.of_err_at level_le_sub g₁.right h.tiny g.symm.left_pos
    (fr.2.mono level_le_sub) (h.medium.ray hs' l g.right)
  exact g₁.trans (g₂.mono (hd.trans he))

def Field (M N : Family (Plate n)) (d a r : Hy ℝ) : Prop :=
  ∀ w z : Hy W, Here r w → Here r z →
    ∀ γ : Hy ℝ, hh ^ d ≲[sub] γ → γ ≺[sub] 1 → ‖w-z‖ ≲[sub] γ →
      Encounter M N a w z γ

lemma encounters (hl : Good M) (hr : Clean N) (h : Edge M N d) :
    Choose (Field M N d) := by
  have c₁ := Choose.first (twin hl.src hr.src h.src h.tiny).radius_zero
  have c₂ := Choose.first (twin hl.dst hr.dst h.dst h.tiny).radius_zero
  refine (((panels hl).and (trips hr)).and (c₁.and c₂)).mono ?_
  rintro a r ha ⟨⟨p, t⟩, left, right⟩ w z hw hz γ hd tiny dw
  specialize p w hw
  specialize t z hz
  refine ⟨p, t, tiny, dw, h.time hd dw, marks_close hl.src hr.src h.src h.tiny,
    marks_close hl.dst hr.dst h.dst h.tiny, ?_, ?_,
    fun he hi => h.move p t.toPanel hd tiny dw hi he⟩
  · intro u v ε small he hu diff
    refine left _ (here_in p.here hu) _ _ (hd.trans he) small
      (.norm_of_le (.of_forall ?_) ((dw.trans he).add diff.abs))
    intro
    rw [in_sub]
    exact in_norm ((pose_norm _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (le_add_of_nonneg_left (norm_nonneg _))
  · intro ε he
    obtain ⟨b, j, c⟩ := right _ (here_out p.here) (out4 z) γ hd tiny
      (.norm_of_le (.of_forall (by
        intro
        change ‖out4 w - out4 z‖ ≤ _
        rw [out_eq, out_eq, ← Prod.snd_sub]
        exact (le_max_right ..).trans (pose_diff _ _))) dw)
    exact ⟨b.trans he, j.trans he, c.trans he⟩

end

/-! ### Local differential estimates -/

lemma pen_std : Std YY penOrd := (std_giant (by decide)).mono (by decide)

lemma pen_le : Ev (penOrd ≤ J) :=
  ((std_giant (k := 1420) (by decide)).lt_giant (l := 1800) (by decide)).mono fun h => h.le

lemma pen_two : Ev (2 ≤ penOrd) :=
  (Std.const (k := 0) 1).lt_giant (by decide)

lemma fee_pos : 0 < penFee := by unfold penFee b0; positivity

section

variable [Scale] [Fact Scale.Ok] {f : Hy Face} {v : Hy (V 4)}

lemma Warm.jet_low (h : Warm f v) : LocalJet penOrd 0 (pos4 f) v :=
  (XJet.zero_zero.mpr ((h.jet.of_le pen_le).mono_budget level_le_sub).vJet).center

lemma Warm.jet_high (h : Warm f v) {k : Hy ℕ} (hk : Std YY k)
    (hi : Typed (b0/10) 0 (pos4 f) v) :
    LocalJet k penFee (pos4 f) v := by
  have lo : XJet 2 0 0 (pos4 f) v :=
    XJet.zero_zero.mpr (((h.jet.of_le pen_le).of_le pen_two).mono_budget level_le_sub).vJet
  have hp : Ev (0 ≤ penFee / 2) := .of_forall (half_pos fee_pos).le
  have cmp : b0/10 ≤ penFee/2 := by rw [penFee, b0]; norm_num
  have gain := XJet.gain_center hp lo ((hi.jet hk).xJet.mono (.of_forall cmp)
    (hp.mono fun h => neg_nonpos.mpr h))
  simpa only [LocalJet, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using gain

lemma chart_uncurry {k : Hy ℕ} {p : Hy ℝ} {t : Hy ℝ} {x : Hy (V 3)}
    (h : LocalJet k p (pos4 f) (tx t x)) (hk : Std YY k) :
    LocalJet k p (Function.uncurry f.pos) (t,x) := by
  have hf : LocalJet k p (fun q : ℝ × V 3 => tx q.1 q.2) (t,x) :=
    LocalJet.id.fixed (txCLE 3).toContinuousLinearMap
  refine (LocalJet.comp (x := (t,x))
    (f := fun q : ℝ × V 3 => tx q.1 q.2) h hf hk).congr (.of_forall ?_)
  intro
  funext q
  simp [pos4, Function.uncurry]

end

section

variable [Scale] [Gait] [Master] {n : Hy ℕ} {M : Family (Plate n)}
  {a : Hy ℝ} {w : Hy W} {y : Family (Y n)}

structure Clear (M : Family (Plate n)) (a : Hy ℝ) (w : Hy W) (y : Family (Y n)) :
    Prop where
  panel : Panel M a w
  label : Ev (|y .u| ≤ a)
  inner : Ev (∀ i ≤ n+1, rad (M.x w y i) ≤ 0.12891)
  freq {i : Hy ℕ} : Ev (i ≤ n) → ‖y.k i‖ ≐[sub] 1

lemma Panel.size (p : Panel M a w) :
    ↑(n+1) ≲[sub] 1 := by
  have s := (p.cuts.sparse 0 (n+1) (.of_forall ⟨le_rfl, Nat.zero_le _, le_rfl⟩)).mono level_le_sub
  have l := p.cuts.near (i := 0) (.of_forall (Nat.zero_le _))
  have r := p.cuts.near (.of_forall le_rfl)
  exact s.trans (((l.symm.trans r).bound p.good.art.ok).add (.refl _))

lemma Panel.slot (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n))
    {x k : Hy (V 3)} (hx : Lim ‖x‖) (hk : ‖k‖ ≐[sub] 1) :
    Jet penOrd 0 0 (Band.all M.S) (M.time w i, M.time w (i+1), x, k) :=
  (p.good.art.phase_jet (p.cuts.near (le_more hi)) ⟨p.span hi, hx, hk⟩).congr
    (p.good.front.mono fun h => by rw [h])

namespace Clear

variable (h : Clear M a w y)
include h

lemma x {i : Hy ℕ} (hi : Ev (i ≤ n+1)) : Lim ‖M.x w y i‖ :=
  Budget.Bound.of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
    (norm_le_rad _).trans (((¡h.inner) i ¡hi).trans (by norm_num)))

lemma src : Warm M.src (in4 w (y .u)) :=
  h.panel.src _ h.label

lemma low : Slots M.raw penOrd 0 w y := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  refine ⟨pen_std, .of_forall le_rfl, h.panel.size,
    chart_uncurry h.src.jet_low pen_std, chart_uncurry h.panel.dst.jet_low pen_std,
    fun hi => h.panel.slot hi (h.x (succ_more hi)) (h.freq hi),
    fun hi => (h.x hi).mono level_le_sub, fun hi => (h.freq hi).1,
    (h.panel.here.q.1.abs.mono level_le_sub), ?_⟩
  exact .norm_of_le h.label ((Budget.bound_one _).mpr (h.panel.fixed.std.subpow_ok _))

lemma high (t : Taller M a w) {k : Hy ℕ} (hk : Std YY k) :
    Slots M.raw k penFee w y := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  refine { h.low with
    order := hk
    pos := .of_forall fee_pos.le
    src := chart_uncurry (h.src.jet_high hk (t.src _ h.label)) hk
    dst := chart_uncurry (h.panel.dst.jet_high hk t.dst) hk
    slot := ?_ }
  intro i hi
  exact ((t.high.typed (h.panel.cuts.near (le_more hi))
    ⟨h.panel.span hi, h.x (succ_more hi), h.freq hi⟩).jet hk).congr
      (h.panel.good.front.mono fun h => by rw [h])

lemma regular : Ev (M.Regular w y) := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  exact h.low.regular pen_two

lemma symm : Ev (M.H w y).IsSymm := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  exact h.low.symm pen_two

lemma grad_lo {k : Hy ℕ} (hk : Std YY k) (le : Ev (k+1 ≤ penOrd)) :
    XJet k 0 0 (Function.uncurry M.raw.grad) (w, y) := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  simpa only [neg_zero] using grad_jet hk (h.low.phase.of_le le)

lemma grad_hi (t : Taller M a w) {k : Hy ℕ} (hk : Std YY k) :
    XJet k penFee (-penFee) (Function.uncurry M.raw.grad) (w, y) := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  exact grad_jet hk (h.high t (hk.map (·+1))).phase

end Clear
end

/-! Reading and writing the coordinates -/

structure Writes {n : ℕ} (y : Y n) (u : ℝ) (k x : ℕ → V 3) : Prop where
  atU : y .u = u
  atK (i : Fin (n+1)) : k i = fun a => y (.k i a)
  atX (i : Fin n) : x i = fun a => y (.x i a)

namespace Writes

section
variable {n : ℕ} {y : Y n} {u : ℝ} {k x : ℕ → V 3} (h : Writes y u k x)
include h

lemma witness :
    ‖y‖ ≤ |u| ∨ (∃ i ≤ n, ‖y‖ ≤ ‖k i‖) ∨ (∃ i < n, ‖y‖ ≤ ‖x i‖) := by
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => ‖y j‖) ⟨.u, Finset.mem_univ _⟩
  have e : ‖y‖ ≤ ‖y j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ i)
  clear hj
  revert e
  refine Ix.cases j ?_ (fun i a e => .inr (.inl ⟨i, Nat.lt_succ_iff.mp i.isLt, e.trans ?_⟩))
    (fun i a e => .inr (.inr ⟨i, i.isLt, e.trans ?_⟩))
  · rw [h.atU]; exact fun e => .inl e
  · rw [h.atK]; exact norm_le_pi_norm (fun a => y (.k i a)) a
  · rw [h.atX]; exact norm_le_pi_norm (fun a => y (.x i a)) a

lemma u_le : |u| ≤ ‖y‖ := by
  rw [← h.atU]; exact norm_le_pi_norm y .u

lemma k_le (i : ℕ) (hi : i ≤ n) : ‖k i‖ ≤ ‖y‖ :=
  calc
    _ = ‖fun a => y (.k ⟨i, Nat.lt_succ_of_le hi⟩ a)‖ :=
      congrArg _ (h.atK ⟨i, Nat.lt_succ_of_le hi⟩)
    _ ≤ _ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm _ _

lemma x_le (i : ℕ) (hi : i < n) : ‖x i‖ ≤ ‖y‖ :=
  calc
    _ = ‖fun a => y (.x ⟨i, hi⟩ a)‖ := congrArg _ (h.atX ⟨i, hi⟩)
    _ ≤ _ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm _ _

end

section

variable {n : Hy ℕ} {y : Family (Y n)} {u : Hy ℝ} {k x : Hy (ℕ → V 3)}
  {b : Budget} {ε : Hy ℝ}

lemma bound (h : Ev (Writes y u k x)) (hu : u ≲[b] ε)
    (hk : ∀ i : Hy ℕ, Ev (i ≤ n) → ‖k i‖ ≲[b] ε)
    (hx : ∀ i : Hy ℕ, Ev (i < n) → ‖x i‖ ≲[b] ε) :
    ‖y‖ ≲[b] ε := by
  have hw := h.mono fun hi => hi.witness
  simp only [ev_or, ev_exists, ev_and] at hw
  rcases hw with hz | ⟨i, hi, hz⟩ | ⟨i, hi, hz⟩
  · exact .norm_of_le hz hu.abs
  · exact .norm_of_le hz (hk i hi)
  · exact .norm_of_le hz (hx i hi)

end
end Writes

section

variable {n : ℕ} (M N : Plate n) (w z : W) (y v : Y n)

lemma writes : Writes y (y .u) y.k (fun i => M.x w y (i+1)) :=
  ⟨rfl, y.k_idx, M.x_idx w y⟩

lemma writes_sub :
    Writes (y-v) (y .u - v .u) (fun i => y.k i - v.k i)
      (fun i => M.x w y (i+1) - N.x z v (i+1)) :=
  ⟨rfl, fun _ => by rw [Y.k_idx, Y.k_idx]; rfl, fun _ => by rw [x_idx, x_idx]; rfl⟩

lemma k_gap (i : ℕ) (hi : i ≤ n) : ‖y.k i - v.k i‖ ≤ ‖y-v‖ := by
  let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  change ‖y.k j - v.k j‖ ≤ _
  rw [Y.k_idx, Y.k_idx]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    norm_le_pi_norm (y-v) (.k j a)

lemma writes_grad (h : M.Regular w y) :
    Writes (M.grad w y) (M.leftErr w y) (fun i => M.pred w y i - M.x w y i)
      (fun i => M.p w y i - y.k (i+1)) := by
  rw [h.grad, leftErr, ← h.lip_zero]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

end

lemma lower_nz {E : Type} [NormedAddCommGroup E] {x : Hy E} {b : Budget}
    (h : 1 ≲[b] ‖x‖) : Ev (x ≠ 0) :=
  (h.nz (.of_forall one_ne_zero)).mono fun hi => norm_ne_zero_iff.mp hi

lemma Warm.diff_pos {f : Hy Face} {t : Hy ℝ} {x : Hy (V 3)}
    (h : Warm f (tx t x)) : Ev (DifferentiableAt ℝ (f.pos t) x) := by
  filter_upwards [(h.jet.of_le FacePatch.one_le_J).cd] with i di
  have dx : DifferentiableAt ℝ (tx t) x :=
    (txCLE 3).differentiableAt.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [show f.pos t = pos4 f ∘ tx t from funext fun v => by simp [pos4]]
  exact (di.differentiableAt (by simp)).comp x dx

section

variable [Scale] [Gait] [Master] {n : Hy ℕ} {M : Family (Plate n)}
  {a : Hy ℝ} {w : Hy W} {y : Family (Y n)}

lemma Panel.leftErr (p : Panel M a w) (hy : Ev (|y .u| ≤ a)) :
    Ev (M.leftErr w y = w .q - M.lip w y 0) :=
  (p.src _ hy).diff_pos.mono fun hi => by
    rw [Regular.lip_zero_of hi]; rfl

namespace Clear

variable (h : Clear M a w y)
include h

lemma size : ‖y‖ ≲[sub] 1 := by
  refine Writes.bound (.of_forall (writes M w y)) ?_
    (fun _ hi => (h.freq hi).1) ?_
  · exact .trans (.of_abs_le (.of_forall (abs_abs _).symm.le)) h.low.u
  · exact fun _ hi => h.low.x (le_more hi)

lemma nz {i : Hy ℕ} (hi : Ev (i ≤ n)) : Ev (y.k i ≠ 0) :=
  lower_nz (h.freq hi).2

lemma bound_grad {ε : Hy ℝ} (r : Residual M.raw a w y ε) :
    ‖M.grad w y‖ ≲[sub] ε :=
  Writes.bound (h.regular.mono fun hi => writes_grad M w y hi) r.left
    (fun _ => r.pred)
    (fun _ hi => (r.link hi).trans (.mul_right .rfl ((h.freq (hi.mono fun hi => hi.le)).1)))

end Clear

structure Settle (M : Family (Plate n)) (a : Hy ℝ) (w : Hy W) (y : Family (Y n)) :
    Prop extends Clear M a w y where
  enter : Ev (M.enter w y ≤ a)
  leave : Ev (M.leave w y ≤ a)
  first : ‖y.k 0‖ ≐[yc] 1

lemma Settle.residual (h : Settle M a w y) {ε : Hy ℝ} (tiny : ε ≺[sub] 1)
    (grad : ‖M.grad w y‖ ≲[sub] ε) : Residual M.raw a w y ε := by
  have g := h.regular.mono fun hi => writes_grad M w y hi
  refine ⟨tiny, h.label, h.enter, h.leave, h.inner.mono (fun h i hi => (h i hi).trans ?_),
    ev_forall.mpr (fun _ => ev_imp.mpr h.nz), h.first, ?_, ?_, ?_⟩
  · norm_num
  · exact .trans (.of_abs_le (g.mono fun hg => hg.u_le.trans (le_abs_self _))) grad
  · intro i hi
    exact .norm_of_le (filter_all _ => (¡g).k_le i ¡hi) grad
  · intro i hi
    have u := h.freq (hi.mono fun hi => hi.le)
    have cost := (Budget.Bound.refl ε).mul u.2
    simp only [mul_one] at cost
    exact .norm_of_le (filter_all _ => (¡g).x_le i ¡hi) (grad.trans cost)

/-! Exact propagation at a single step -/

lemma Panel.arrival (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n))
    (hk : Ev (y.k i ≠ 0)) :
    Ev (M.castRay w i (M.pred w y i, y.k i) = (M.x w y (i+1), M.p w y i)) := by
  have arr := p.good.art.generates (x := M.x w y (i+1)) (p.cuts.near (le_more hi)) (p.span hi) hk
  filter_upwards [arr, p.good.front] with j hj he
  rw [← he] at hj
  exact hj.arrival

def Plate.aimed {n : ℕ} (M : Plate n) (w : W) (i : ℕ) (k x : V 3) : Phase :=
  (Band.y M.S (M.time w i) (M.time w (i+1)) x k,
   Band.p M.S (M.time w i) (M.time w (i+1)) x k)

lemma Panel.recovery (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n))
    {e e' : Hy Phase} (hk : Ev (e.2 ≠ 0)) (cast : Ev (M.castRay w i e = e')) :
    Ev (M.aimed w i e.2 e'.1 = (e.1, e'.2)) := by
  have hs := p.cuts.near (le_more hi)
  have r := p.good.art.recovery hs (p.span hi) hk
  have g := p.good.art.generates (x := e'.1) hs (p.span hi) hk
  filter_upwards [r, g, p.good.front, cast] with j r g he hc
  unfold Plate.castRay at hc
  rw [hc] at r
  have a := g.arrival
  rw [r, Prod.mk.eta, hc] at a
  rw [Plate.aimed, he]
  exact Prod.ext r (without_expected_type congrArg Prod.snd a.symm)

lemma Panel.slot_zero (p : Panel M a w) {i : Hy ℕ} (hi : Ev (i ≤ n))
    (hk : Ev (y.k i ≠ 0)) (eq : Ev (M.pred w y i = M.x w y i)) :
    Ev (M.slot w i y = 0) := by
  have r := p.good.art.phase_eq (x := M.x w y (i+1)) (p.cuts.near (le_more hi)) (p.span hi) hk
  filter_upwards [r, eq, p.good.front] with j r hj he
  unfold Negative.slot
  apply sub_eq_zero.mpr
  rw [← hj]
  unfold pred read
  rw [he]
  exact r

lemma Clear.cast_error (h : Clear M a w y) {i : Hy ℕ} (hi : Ev (i ≤ n))
    {ε : Hy ℝ} (tiny : ε ≺[sub] 1) {e : Hy Phase}
    (cast : Ev (M.castRay w i (M.x w y i, y.k i) = e))
    (gap : ‖e.1 - M.x w y (i+1)‖ ≲[sub] ε) :
    (‖M.pred w y i - M.x w y i‖ ≲[sub] ε) ∧ (‖M.p w y i - e.2‖ ≲[sub] ε) := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  have r := h.panel.recovery hi (e := (M.x w y i, y.k i)) (h.nz hi) cast
  have lx : ∀ v : Hy (V 3), ‖v - M.x w y (i+1)‖ ≺[sub] 1 → Lim ‖v‖ := by
    intro v hv
    have lv := ((hv.antitone level_le_sub).bound).norm_add (h.x (succ_more hi))
    simpa only [sub_add_cancel] using lv
  obtain ⟨dy, dp⟩ := slot_lip
    (fun v hv => (h.panel.slot hi (lx v hv) (h.freq hi)).of_le pen_two)
    (gap.trans_strict tiny)
  refine ⟨.trans (.norm_ev_eq ?_) (dy.trans gap).norm_gap_symm,
          .trans (.norm_ev_eq ?_) (dp.trans gap).norm_gap_symm⟩
  · exact r.mono fun e => congrArg (_ - ·) (without_expected_type congrArg Prod.fst e.symm)
  · exact r.mono fun e => congrArg (_ - ·) (without_expected_type congrArg Prod.snd e.symm)

/-- A clear critical point passing both aperture checks. -/
structure Hit (M : Family (Plate n)) (a : Hy ℝ) (w : Hy W) (y : Family (Y n)) :
    Prop extends Settle M a w y where
  grad : Ev (M.grad w y = 0)

namespace Hit

variable (h : Hit M a w y)
include h

lemma residual_any {ε : Hy ℝ} (tiny : ε ≺[sub] 1) :
    Residual M.raw a w y ε :=
  h.residual tiny (.trans (.of_ev_eq (h.grad.mono fun h => norm_eq_zero.mpr h)) .zero)

lemma temp : Ev (M.temperature w y = 0) :=
  filter_all _ => (¡h.regular).grad.symm.trans ¡h.grad

lemma left : Ev (M.leftErr w y = 0) :=
  filter_all _ => ((writes_grad M w y ¡h.regular).atU.symm).trans
    (without_expected_type congrFun ¡h.grad .u)

lemma preds : Ev (∀ i ≤ n, M.pred w y i = M.x w y i) := by
  filter_upwards [h.regular, h.grad] with j hr hg i hi
  have e := (writes_grad M w y hr).atK ⟨i, Nat.lt_succ_of_le hi⟩
  rw [hg] at e
  exact sub_eq_zero.mp e

lemma links : Ev (∀ i < n, M.p w y i = y.k (i+1)) := by
  filter_upwards [h.regular, h.grad] with j hr hg i hi
  have e := (writes_grad M w y hr).atX ⟨i, hi⟩
  rw [hg] at e
  exact sub_eq_zero.mp e

lemma phase : Ev (M.phase w y = w .q * y .u) := by
  have s : Ev (∀ i ≤ n, M.slot w i y = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
      h.panel.slot_zero hi (h.nz hi) (filter_all _ => (¡h.preds) _ ¡hi)
  filter_upwards [s] with j s
  rw [Negative.phase, Finset.sum_eq_zero, add_zero]
  exact fun i hi => s i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end Hit
end

/-! ### Threading the clean negative -/

lemma smul_unit {b : Budget} {q : Hy ℝ} {x : Hy (V 3)}
    (hq : q ≐[b] 1) (hx : ‖x‖ ≐[b] 1) : ‖q • x‖ ≐[b] 1 := by
  simpa only [norm_smul, Real.norm_eq_abs, mul_one] using
    ((Budget.SameOrder.abs_self _).trans hq).mul hx

def Plate.ref {n : ℕ} (N : Plate n) (z : W) (i : ℕ) : Phase :=
  rescale (z .q) (N.b.path (pose z) (N.time z i))

namespace Trip

variable [Scale] [Gait] [Master] {n : Hy ℕ} {N : Family (Plate n)}
  {a : Hy ℝ} {z : Hy W} (h : Trip N a z)

include h

lemma first : Ev (N.time z 0 = N.b.l (pose z)) := by
  filter_upwards [h.clean.bow_src] with _ he
  rw [time_zero, Bow.l, he]; rfl

lemma last : Ev (N.time z (n+1) = N.b.r (pose z)) := by
  filter_upwards [h.clean.bow_dst] with _ he
  rw [time_last, Bow.r, he]; rfl

lemma times : Ev (∀ i ≤ n+1, N.time z i ∈ N.b.times (pose z)) := by
  filter_upwards [h.cuts.short, h.first, h.last] with _ s l r i hi
  rw [Bow.times, ← l, ← r]
  exact ⟨grid_mono s _ _ (Nat.zero_le _) hi, grid_mono s _ _ hi le_rfl⟩

lemma ref_l : Ev (N.ref z 0 = rescale (z .q) (N.b.start (pose z))) :=
  h.first.mono fun hf => by rw [Plate.ref, hf, Bow.path, ray_self]

lemma ref_r : Ev (N.ref z (n+1) = rescale (z .q) (N.b.finish (pose z))) :=
  h.last.mono fun hf => by rw [Plate.ref, hf]; rfl

lemma ref_freq {i : Hy ℕ} (hi : Ev (i ≤ n+1)) :
    ‖(N.ref z i).2‖ ≐[sub] 1 :=
  smul_unit (h.here.q.mono level_le_sub) (h.goal.freq _ (filter_all _ => (¡h.times) _ ¡hi))

lemma ref_inner : Ev (∀ i ≤ n+1, rad (N.ref z i).1 ≤ 0.1289) :=
  filter_all _ => fun i hi => (¡h.inner) _ ((¡h.times) i hi)

lemma cast : Ev (∀ i ≤ n, N.castRay z i (N.ref z i) = N.ref z (i+1)) := by
  filter_upwards [h.times, h.goal.lives, h.clean.metric, h.here.pos] with j t l m hp i hi
  have l₁ := l.sub (Set.Icc_subset_uIcc (t i (Nat.le_succ_of_le hi)))
  have l₂ := l.sub (Set.Icc_subset_uIcc (t _ (Nat.succ_le_succ hi)))
  rw [Plate.castRay, Plate.ref, Plate.ref, ← m, ray_rescale hp, Bow.path, l₁.comp l₂]

lemma x : Ev (∀ i ≤ n+1, N.x z (N.Y₀ z) i = (N.ref z i).1) := by
  filter_upwards [h.ref_l, h.ref_r, h.goal.atLeft, h.goal.atRight, h.clean.bow_src,
    h.clean.bow_dst] with j l r L R s d i hi
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [x_zero, l]
    rw [Bow.inPos, s] at L
    exact L.symm
  rcases lt_or_eq_of_le hi with hi|rfl
  · rw [Plate.Y₀, center, x_tab _ _ pos (Nat.lt_succ_iff.mp hi)]; rfl
  · rw [x_last, r]
    rw [Bow.outPos, d] at R
    exact R.symm

omit h in
lemma k (_h : Trip N a z) : Ev (∀ i ≤ n, (N.Y₀ z).k i = (N.ref z i).2) := by
  refine .of_forall fun i hi => ?_
  rw [Plate.Y₀, center, Y.k_tab hi]; rfl

lemma clear : Clear N a z (N.Y₀ z) where
  panel := h.toPanel
  label := filter_all _ => (¡h.label).trans (div_le_self (¡h.fixed.pos).le (by norm_num))
  inner := by
    filter_upwards [h.x, h.ref_inner] with _ hx hi i le
    rw [hx i le]
    exact (hi i le).trans (by norm_num)
  freq hi :=
    .trans (.of_ev_eq (filter_all _ => congrArg _ ((¡h.k) _ ¡hi))) (h.ref_freq (le_more hi))

lemma recovered : Ev (∀ i ≤ n, N.pred z (N.Y₀ z) i = N.x z (N.Y₀ z) i ∧
    N.p z (N.Y₀ z) i = (N.ref z (i+1)).2) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  have r := h.toPanel.recovery hi (lower_nz (h.ref_freq (le_more hi)).2)
    (filter_all _ => (¡h.cast) _ ¡hi)
  filter_upwards [r, h.k, h.x, hi] with j r k x hi
  simp only [pred, Negative.p, read, k i hi, x (i+1) (Nat.succ_le_succ hi),
    x i (Nat.le_succ_of_le hi)]
  exact Prod.mk.inj r

lemma leftErr : Ev (N.leftErr z (N.Y₀ z) = 0) := by
  filter_upwards [h.toPanel.leftErr h.clear.label, h.clean.bow_src, h.goal.unit] with j r s u
  rw [r, Plate.Y₀, lip_center s, Pi.smul_apply, u, smul_eq_mul, mul_one, sub_self]

lemma grad : Ev (N.grad z (N.Y₀ z) = 0) := by
  filter_upwards [h.clear.regular, h.leftErr, h.k, h.recovered] with j hg hl hk hr
  have g := writes_grad _ _ _ hg
  funext a
  refine Ix.cases a (g.atU.trans hl) (fun i a => ?_) (fun i a => ?_)
  · exact congrFun ((g.atK i).symm.trans (sub_eq_zero.mpr (hr _ (Nat.lt_succ_iff.mp i.isLt)).1)) a
  · exact congrFun ((g.atX i).symm.trans
      (sub_eq_zero.mpr ((hr _ i.isLt.le).2.trans (hk _ i.isLt).symm))) a

lemma ref_entrance : ‖(N.ref z 0).2‖ ≐[yc] 1 := by
  have l := h.clean.forward_src h.goal
  refine .trans (.of_ev_eq ?_) (smul_unit h.here.q (l.unit h.good.art.ok h.clear.src))
  exact h.ref_l.mono fun h => by rw [h]; rfl

lemma ref_exit : ‖(N.ref z (n+1)).2‖ ≐[yc] 1 := by
  have r := h.clean.forward_dst h.goal
  refine .trans (.of_ev_eq ?_) (smul_unit h.here.q (r.unit h.good.art.ok h.dst))
  exact h.ref_r.mono fun h => by rw [h]; rfl

lemma normed_l : Ev (normed (N.ref z 0) = normed (N.b.start (pose z))) :=
  filter_all _ => by rw [¡h.ref_l, normed_rescale ¡h.here.pos]

lemma normed_r : Ev (normed (N.ref z (n+1)) = normed (N.b.finish (pose z))) :=
  filter_all _ => by rw [¡h.ref_r, normed_rescale ¡h.here.pos]

lemma hit : Hit N a z (N.Y₀ z) where
  toClear := h.clear
  grad := h.grad
  first :=
    .trans (.of_ev_eq (h.k.mono fun hk => congrArg _ (hk 0 (Nat.zero_le _)))) h.ref_entrance
  enter := by
    filter_upwards [h.x, h.k, h.normed_l, h.left, h.fixed.pos] with i x k l s hp
    rw [enter, sightGap, x 0 (Nat.zero_le _), k 0 (Nat.zero_le _), Prod.mk.eta, l]
    exact s.trans (div_le_self hp.le (by norm_num))
  leave := by
    filter_upwards [h.x, h.recovered, h.normed_r, h.right, h.fixed.pos] with i x k r s hp
    rw [leave, sightGap, x _ le_rfl, (k _ le_rfl).2, Prod.mk.eta, r]
    exact s.trans (div_le_self hp.le (by norm_num))

end Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Negative.Patch
