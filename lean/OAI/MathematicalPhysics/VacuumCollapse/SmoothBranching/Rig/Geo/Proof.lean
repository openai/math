module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightIncidence

/-!
# Cartesian cones through paired chambers

Proof of `Geo.API`, transferring no-meeting and no-focus properties
of track launches all the way through spacetime.

Split at physical clock zero: along each leg we can use a single shrinking
chart (there's also an overlap around zero). Thus we always compare
incidences with those at finite times or asymptotic labels, already
understood in chamber coordinates.

* `home_line`, `away_line`: send through the two charts; agree
  by composition of conformal changes on the overlap.
* `cover`: from deep along either leg up to reaching radius .139,
  the physical clock (signed!) sweeps out all of (-∞,0] and more.
  `unique`: thus finite clashes excluded by PRS through-ray geometry.
* `Screen` packages either leg as a family at a fixed chamber
  slice; the vertical rank hypotheses follow from Track (for
  unnormalized covectors too by homogeneity).
* `screen_lens`, `screen_tail`: transfer rank from either leg.
  With respect to initial momentum, physical endpoint rank equals
  chamber endpoint rank modulo the ray tangent (`slip` for the
  reparametrization, `transverse` for applying the chart Jacobian).
  On a tail, the entry agrees locally with the actual endpoint in
  chamber coordinates, so label ranks carry over directly.

Here "home" is the chamber of emission, "away" is the other chamber.
Tail slices are deep to the *past* in the respective shrinking charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions PRS.Flight.Extensions

open _root_.Set _root_.Filter Real
open Cyl hiding face
open Bichar PRS
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances

open Geometry Stab.Port
open PRS.Flight hiding Cast
open Geometry.Sheet

variable {n k : ℕ} {g : Fabric} {b : Bool} {u v : Sky} {q s t : ℝ}

theorem Cast.as_cast (h : Cast n k g b u) : PRS.Flight.Cast n k g b u :=
  ⟨⟨h.toBasic, h.track⟩, h.ne⟩

theorem Cast.start (h : Cast n k g b u) : Start n k g b u :=
  h.as_cast.start

/-- Same physical light ray. -/
structure Line (g : Fabric) (v w : Sky) : Prop where
  leg : through g v w.t
  eq : atQ g v w.t = w

theorem Line.trans {w : Sky} (h : Line g u v) (k : Line g v w) : Line g u w := by
  have h1 : u.ThroughTo (met g) X v.t := h.leg
  have he : u.atTime (met g) v.t = v := h.eq
  have h2 : u.ThroughTo (met g) X w.t := h1.trans (by rw [he]; exact k.leg)
  exact ⟨h2, (h1.livesTo.comp h2.livesTo).symm.trans (by rw [he]; exact k.eq)⟩

theorem flip (b) : (send (!b)).σ = -(send b).σ := by
  cases b <;> simp [send, mirror]

section
variable (H : Course.Basic n k g)
include H

variable [ChangeAPI]

theorem germ (b) : ∀ x ∈ disk, (send b).At (shrink b g) (met g) x :=
  fun _ hx => send_at (course_live H) ((H.base b).tau _ (le_of_lt (disk_subset hx)))

theorem home_line (hs : goes g b u s) :
    Line g (toCart g b u) (toCart g b (home g b u s)) := by
  obtain ⟨ht, he⟩ := onSky_ray hs (germ H b)
  exact ⟨ht.raw.mono (image_subset_iff.mpr fun _ _ => into_ne b _), he⟩

open _root_.Matrix in
theorem across_cart (hu : rpos u.1 ∈ collar) :
    toCart g (!b) (acrossSky g b u) = toCart g b u := by
  have he : into (!b) ∘ swap.f =ᶠ[𝓝 u.1] into b := swap_into_near b hu
  have hj : (send b).jac u.1 = (send (!b)).jac (swap.f u.1) * swap.jac u.1 :=
    he.symm.jacmat_eq.trans (jacmat_comp ((contDiff_into _).differentiable (by decide) _)
      ((cd_swap hu).differentiableAt (by decide)))
  refine Prod.ext he.self_of_nhds ?_
  change (send (!b)).push _ (swap.f _) (swap.push _ _ _) = (send b).push _ _ _
  rw [Change.push, (H.swapAt b hu).wav_push, mulVec_smul, mulVec_mulVec, flip, smul_smul,
    show swap.σ = -1 from rfl, mul_neg_one, neg_neg,
    Change.push, hj, Matrix.mul_inv_rev, transpose_mul]

end

theorem away_line [BasinAPI] [ChangeAPI] (H : Start n k g b u)
    (hs : s ≤ (seat g b u).t) :
    Line g (toCart g b u) (toCart g (!b) (away g b u s)) := by
  refine Line.trans ?_ (home_line H.toBasic (H.away_goes hs))
  rw [seat, across_cart H.toBasic (H.at_collar enter_mem)]
  exact home_line H.toBasic (H.home_iff.mpr (H.pass_le enter_mem))

/-! ### Clock coverage -/

theorem signed (g b u) : (send b).σ * (toCart g b u).t = ofI u.1 0 := by
  change _ * turn b (ofI _) 0 = _
  rw [mirror_time, ← mul_assoc]
  change (send b).σ * (send b).σ * _ = _
  rw [← sq, send_sign, one_mul]

theorem small_iff (g b u) :
    (send b).σ * (toCart g b u).t ≤ 0 ↔ rpos u.1 ≤ 0.125 := by
  rw [signed]
  exact (ofI_sign _).1

theorem bay (g b) (hu : rpos u.1 < 0.114) :
    (send b).σ * (toCart g b u).t = qTime u.t := by
  rw [signed]
  exact inside_time (inside_117 (hu.le.trans (by norm_num)))

def clock (g b u s) := (send b).σ * (toCart g b (home g b u s)).t

theorem cont (hs : goes g b u s) : ContinuousAt (clock g b u) s :=
  continuousAt_const.mul ((continuous_apply 0).continuousAt.comp
    ((contDiff_into b).continuous.continuousAt.comp (d_event hs.livesTo).continuousAt))

section
variable [BasinAPI] (H : Course.Basic n k g)
include H

theorem late (hs : goes g b u s) {a c : ℝ} (hc : a < c) (ha : ∀ t x, (sheet g b).r t x < a) :
    ∀ᶠ t in atBot, rpos (home g b u t).1 < c := by
  have h := H.approaches (b := b) hs.start hs.livesTo.start.2
  filter_upwards [h.defect.fst_nhds.eventually (gt_mem_nhds (sub_pos.mpr hc))] with t ht
  change rad (sp (tx t _)) < c
  rw [sp_tx]
  exact lt_of_not_ge fun h => ht.not_ge (sub_le_sub h (ha t _).le)

theorem in_bay (hs : goes g b u s) :
    ∀ᶠ t in atBot, rpos (home g b u t).1 < 0.114 :=
  late H hs (by norm_num) (H.small b)

/-- On either branch, one leg covers the whole half-line. -/
theorem cover (hf : ∀ t ≤ s, goes g b u t)
    (hr : rpos (home g b u s).1 = radius) (hq : (send b).σ * q ≤ 0) :
    ∃ t < s, (toCart g b (home g b u t)).t = q := by
  have hq' : (send b).σ * q < clock g b u s := lt_of_le_of_lt hq (lt_of_not_ge (by
    unfold clock; rw [small_iff, hr]; norm_num [radius]))
  have hc : Tendsto (clock g b u) atBot atBot := by
    have ht : Tendsto qTime atBot atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    exact ht.congr' ((in_bay H (hf s le_rfl)).mono fun t ht => (bay g b ht).symm)
  obtain ⟨w, hw, hl⟩ := ((eventually_le_atBot s).and (hc.eventually (eventually_le_atBot
    ((send b).σ * q)))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hw
    (fun _ ht => (cont (hf _ ht.2)).continuousWithinAt) ⟨hl, hq'.le⟩
  refine ⟨t, ht.2.lt_of_ne ?_, mul_left_cancel₀ (send_sign_ne b) he⟩
  rintro rfl
  exact hq'.ne' he

end

section
variable [BasinAPI] (H : Cast n k g b u)
include H

theorem reach (hq : (send b).σ * q ≤ 0) :
    ∃ s, goes g b u s ∧ (toCart g b (home g b u s)).t = q := by
  obtain ⟨s, hs, he⟩ := cover H.toBasic (fun _ ht => H.start.home_iff.mpr ht)
    (H.start.crossed radius_mem).rad hq
  exact ⟨s, H.start.home_iff.mpr hs.le, he⟩

theorem reach_away [ChangeAPI] (hq : 0 ≤ (send b).σ * q) :
    ∃ s < (seat g b u).t, (toCart g (!b) (away g b u s)).t = q :=
  cover H.toBasic (fun _ ht => H.start.away_goes ht)
    (by rw [home_self]; exact H.start.seat_rad) (by rw [flip, neg_mul]; exact neg_nonpos.mpr hq)

omit [BasinAPI] in
theorem emits (hs : goes g b u s) (hq : (send b).σ * (toCart g b (home g b u s)).t ≤ 0) :
    Emits g b u s :=
  (confined (H.base b) (by constructor <;> norm_num) hs.livesTo
    (H.start.small_launch.le.trans (by norm_num)) ((small_iff ..).mp hq)).mono
    fun _ hy => ⟨rad_nonneg _, le_trans hy (by norm_num [Sector.R])⟩

end

/-! ### No clashes -/

section
variable [ChangeAPI]

theorem mono (H : Course.Basic n k g) (hs : goes g b u s) :
    StrictMonoOn (clock g b u) (uIcc u.t s) :=
  hs.raw.strictMono_time (germ H b)

variable {d : ℝ}

theorem inc (H : Course.Basic n k g) (hs : goes g b u s)
    (hp : 0 < d * ((toCart g b (home g b u s)).t - (toCart g b u).t)) :
    Inc g b ((send b).σ * d) u (home g b u s).1 := by
  have hk : 0 < ((send b).σ * d) * (clock g b u s - clock g b u u.t) := by
    rw [clock, clock, home_self, ← mul_sub, mul_mul_mul_comm, ← sq, send_sign, one_mul]
    exact hp
  refine incidence_aux hs ?_
  have hm := mono H hs
  rcases mul_pos_iff.mp hk with h | h
  · exact (mul_pos h.1 (sub_pos.mpr ((hm.lt_iff_lt left_mem_uIcc
      right_mem_uIcc).mp (sub_pos.mp h.2)))).le
  · exact (mul_pos_of_neg_of_neg h.1 (sub_neg.mpr ((hm.lt_iff_lt right_mem_uIcc
      left_mem_uIcc).mp (sub_neg.mp h.2)))).le

variable [BasinAPI] [ArenaAPI]

theorem unique (H : Cast n k g b u) (K : Cast n k g b v)
    (hc : u.1 = v.1 ∨ Earlier g b u.1 v.1) (hd : |d| = 1)
    (hu : 0 < d * (q - (toCart g b u).t)) (hv : 0 < d * (q - (toCart g b v).t))
    (he : (atQ g (toCart g b u) q).1 = (atQ g (toCart g b v) q).1) :
    (toCart g b u).1 = (toCart g b v).1 ∧ dir (toCart g b u).2 = dir (toCart g b v).2 := by
  have hc : u.1 = v.1 ∨ Chrono g b u.1 v.1 := hc.imp_right fun h =>
    h.mono fun _ hx => ⟨hx.1, hx.2.trans (by norm_num [radius, Sector.R])⟩
  suffices h : Linked u v by
    obtain ⟨r, hr, rfl⟩ := h.dilate H.ne K.ne
    refine ⟨rfl, ?_⟩
    symm
    change dir ((send b).push _ u.1 (r • u.2)) = _
    rw [(germ H.toBasic b _ H.start.hd).push_smul hr.le, dir_smul hr]
    rfl
  rcases le_total ((send b).σ * q) 0 with hq | hq
  · obtain ⟨s, hs, rfl⟩ := reach H hq
    obtain ⟨t, ht, et⟩ := reach K hq
    rw [(home_line H.toBasic hs).eq, ← et, (home_line H.toBasic ht).eq] at he
    have hm : (home g b u s).1 = (home g b v t).1 := into_injective b he
    obtain rfl : s = t := congrFun hm 0
    rcases hc with hc | hc
    · refine H.as_cast.unique_home hs ht hc hm ?_
      rintro rfl
      simp [home_self] at hu
    rw [← et] at hv
    have hd' : |(send b).σ * d| = 1 := by cases b <;> simpa [send, mirror]
    exact ((H.ha b).exclusive H.track.rail K.track.rail hc ((abs_eq zero_le_one).mp hd')
      (inc H.toBasic hs hu) (hm.symm ▸ inc H.toBasic ht hv)).elim
  · obtain ⟨s, hs, rfl⟩ := reach_away H hq
    obtain ⟨t, ht, et⟩ := reach_away K hq
    rw [(away_line H.start hs.le).eq, ← et, (away_line K.start ht.le).eq] at he
    have hm : (away g b u s).1 = (away g b v t).1 := into_injective (!b) he
    obtain rfl : s = t := congrFun hm 0
    rcases hc with hc | hc
    · exact H.as_cast.unique_away K.as_cast hc hs.le ht.le hm
    · exact (H.as_cast.away_exclusive K.as_cast hc hs.le ht.le hm).elim

end

/-! ### No focus

We work with the projective sky at a vertex. No focus says that the
map to a receiver slice (at either end this can also be a label)
is an immersion there. Explicitly, the vertical kernel must consist
only of radial variations.
-/

def Full (p : V 3) (f : V 3 → V 3) : Prop :=
  ∀ w, fderiv ℝ f p w = 0 → ∃ d : ℝ, w = d • p

theorem full_of_unit {p : V 3} {f : V 3 → V 3} (hp : p ≠ 0)
    (hg : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    (hd : DifferentiableAt ℝ f (dir p))
    (hk : ∀ w, dir p ⬝ᵥ w = 0 → fderiv ℝ f (dir p) w = 0 → w = 0) :
    Full p f := by
  have he : f =ᶠ[𝓝 p] f ∘ dir :=
    (eventually_ne_nhds hp).mono fun _ hx => (hg _ (inv_pos.mpr (rad_pos_iff.mpr hx)) _).symm
  intro w hw
  rw [he.fderiv_eq, fderiv_comp p hd ((contDiffAt_dir hp).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply] at hw
  have ho : dir p ⬝ᵥ fderiv ℝ dir p w = 0 := by
    rw [fderiv_dir hp, dotProduct_smul, dotProduct_sub, dotProduct_smul, ← rad_sq,
      rad_dir hp, one_pow, smul_eq_mul (dir p ⬝ᵥ w), mul_one, sub_self, smul_zero]
  have hz := hk _ ho hw
  rw [fderiv_dir hp, smul_eq_zero_iff_right (by have := rad_pos_iff.mpr hp; positivity),
    sub_eq_zero] at hz
  rw [dir, smul_smul] at hz
  exact ⟨_, hz⟩

theorem full_congr {p} {f h : V 3 → V 3} (he : f =ᶠ[𝓝 p] h) (hk : Full p h) :
    Full p f := by
  rw [Full, he.fderiv_eq]; exact hk

/-- Reading on a slice in either chamber. -/
structure Screen (g : Fabric) (b : Bool) (u : Sky) (c : Bool) (s : ℝ)
    (E : V 3 → Sky) : Prop where
  time (p) : (E p).t = s
  diff : DifferentiableAt ℝ E u.2
  hd : (E u.2).1 ∈ disk
  ne : (E u.2).2 ≠ 0
  line : ∀ᶠ p in 𝓝 u.2, Line g (toCart g b (u.1,p)) (toCart g c (E p))
  lens : (toCart g c (E u.2)).t ≠ (toCart g b u).t →
    Full u.2 fun p => sp (E p).1
  rank : Full u.2 fun p => stamp g c (E p) u.t

theorem vertical {F : Sky → ℝ → Sky} {k : ℕ∞ω} (hk : k ≠ 0)
    (hd : ContDiffAt ℝ k (fun x : Sky × ℝ => F x.1 x.2) (u,s)) :
    DifferentiableAt ℝ (fun p => F (u.1,p) s) u.2 := by
  have h : DifferentiableAt ℝ (fun p => ((u.1,p),s)) u.2 :=
    ((differentiableAt_const _).prodMk differentiableAt_id).prodMk (differentiableAt_const _)
  exact h.afterCdD hd hk

theorem spot_diff {F : Sky → ℝ → Sky} {k : ℕ∞ω} (hk : k ≠ 0)
    (hd : ContDiffAt ℝ k (fun x : Sky × ℝ => F x.1 x.2) (u,s)) :
    DifferentiableAt ℝ (fun p => sp (F (u.1,p) s).1) u.2 :=
  (vertical hk hd).fst.afterCdD contDiff_sp.contDiffAt one_ne_zero

section
variable [BasinAPI] [RayAPI] [LabelAPI] (H : Cast n k g b u)
include H

omit [RayAPI] in
theorem label_diff (c) (hv : v.1 ∈ disk) (hn : v.2 ≠ 0) :
    DifferentiableAt ℝ ((sheet g c).label (shrink c g) v.t) v.phase := by
  have h := (H.ha c).labeling.label_cd (H.approaches (b := c) hv hn)
  exact (h.differentiableAt one_ne_zero).comp _ ((differentiableAt_const _).prodMk
    differentiableAt_id)

omit [RayAPI] in
theorem full_label : Full u.2 (fun p => (sheet g b).label (shrink b g) u.t (sp u.1,p)) := by
  have hp := rad_dir H.ne
  have hd := (label_diff H b (v := (u.1, dir u.2)) H.start.hd (unit_ne hp)).hasFDerivAt.comp
    (dir u.2) (f := fun p => (sp u.1,p))
      ((hasFDerivAt_const (sp u.1) (dir u.2)).prodMk (hasFDerivAt_id _))
  refine full_of_unit H.ne (fun _ hr p => LabelAPI.label_rescale _ _ _ (sp u.1,p) hr)
    hd.differentiableAt fun w hw he => H.as_cast.vertex.rank _ hp w hw ?_
  exact (DFunLike.congr_fun hd.fderiv.symm w).trans he

variable [ChangeAPI]

theorem screen_home [LensAPI] (hs : goes g b u s) (hr : rpos (home g b u s).1 < radius) :
    Screen g b u b s (fun p => home g b (u.1,p) s) := by
  have ht := ((H.start.crossed radius_mem).lt hs.livesTo).mp hr
  have hn : ∀ᶠ p in 𝓝 u.2, goes g b (u.1,p) s := by
    have hp : Tendsto (fun p => (u.1,p)) (𝓝 u.2) (𝓝 u) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have hc := ((H.static.passC H.start radius_mem).contDiffAt.continuousAt.tendsto).comp
      (hp.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hp.eventually H.start.near, hc.eventually (le_mem_nhds ht)]
      with p h ht using h.home_iff.mpr ht
  refine ⟨fun _ => rfl, ?_, hs.finish, hs.livesTo.finish.2,
    hn.mono (fun _ hp => home_line H.toBasic hp), ?_, ?_⟩
  · exact vertical one_ne_zero hs.livesTo.cd1
  · intro he
    have hs' := through_normed.mpr (goes_shell hs)
    have tn : s ≠ u.t := by rintro rfl; exact he (by rw [Prod.mk.eta, home_self])
    have hl := hs'.lives.lens_fderiv_iff.mp
      (H.as_cast.vertex.lens _ (rad_dir H.ne) s tn hs')
    have hf : (fun p => sp (home g b (u.1,p) s).1) =
        (fun p => (ray (shrink b g) u.t (sp u.1,p) s).1) := funext fun _ => sp_tx ..
    refine full_of_unit H.ne (fun r hr p =>
      (congrArg (fun v : Sky => sp v.1) (home_dilate hr g b (u.1,p) s)).trans rfl) ?_ ?_
    · exact spot_diff (u := (u.1,dir u.2)) one_ne_zero (Sky.LivesTo.cd1 hs'.lives)
    · rw [hf]; exact hl
  · refine full_congr ?_ (full_label H)
    filter_upwards [hn] with p hp
    rw [H.stamp_home hp.start hp.livesTo, stamp, labelAt]
    have hp' := H.approaches (b := b) hp.start hp.livesTo.start.2
    exact ((H.valid b).raw.step_self ..).trans (angle_eq ((H.ha b).labeling.label_unit hp'))

theorem screen_away (hs : s < (seat g b u).t) :
    Screen g b u (!b) s (fun p => away g b (u.1,p) s) := by
  have hv : Cast n k g b (u.1, dir u.2) := ⟨H.toBasic, H.track, unit_ne (rad_dir H.ne)⟩
  have hv' := hv.as_cast.view (rad_dir H.ne)
  have ht : s ≤ (seat g b (u.1, dir u.2)).t := by
    change s ≤ (seat g b (u.dilate _)).t
    rw [seat_dilate (inv_pos.mpr (rad_pos_iff.mpr H.ne))]
    exact hs.le
  have hn : ∀ᶠ p in 𝓝 u.2, Start n k g b (u.1,p) ∧ s ≤ (seat g b (u.1,p)).t := by
    have hp : Tendsto (fun p => (u.1,p)) (𝓝 u.2) (𝓝 u) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hp.eventually (H.start.near.and
      ((Sky.continuous_t.continuousAt.comp H.start.cd_seat.continuousAt).eventually
        (le_mem_nhds hs)))
  have ha := H.start.away_goes hs.le
  refine ⟨fun _ => rfl, vertical (by decide) (H.start.cd_away hs.le),
    ha.finish, ha.livesTo.finish.2, hn.mono (fun _ hp => away_line hp.1 hp.2), ?_, ?_⟩
  · intro _
    exact full_of_unit H.ne (fun _ hr p =>
      (congrArg (fun v : Sky => sp v.1) (away_dilate hr g b (u.1,p) s)).trans rfl)
      (spot_diff (by decide) (hv.start.cd_away ht)) (hv'.lens s ht)
  · refine full_congr (h := mark g b u.1 u.t) ?_ ?_
    · filter_upwards [hn] with p hp
      exact congrFun (hp.1.stamp_away (hp.1.away_goes hp.2).livesTo) _
    · exact full_of_unit H.ne (fun _ hr p => congrFun (awayLabel_dilate hr g b (u.1,p)) u.t)
        ((hv.start.cd_mark _).differentiableAt one_ne_zero) hv'.rank

end

def push (g : Fabric) (b : Bool) (u : Sky) (p : V 3) := (toCart g b (u.1,p)).2

section
variable [ChangeAPI] (H : Cast n k g b u)
include H

theorem push_diff : DifferentiableAt ℝ (push g b u) u.2 := by
  have h := germ H.toBasic b _ H.start.hd
  exact ((h.cd_push (k := 1) h.cd ((H.cd5 b).of_le (by decide)).contDiffAt H.ne).differentiableAt
    one_ne_zero).comp _ (f := fun p => (u.1,p))
      ((differentiableAt_const _).prodMk differentiableAt_id)

/-- Test a transverse launch variation by a chamber variation. -/
theorem test (w) (ho : (toCart g b u).2 ⬝ᵥ w = 0)
    (hf : ∀ v, fderiv ℝ (push g b u) u.2 v = w → ∃ d : ℝ, v = d • u.2) : w = 0 := by
  have h := germ H.toBasic b _ H.start.hd
  let q := (toCart g b u).2
  let back := (send b).back (met g) u.1
  have hb : DifferentiableAt ℝ back q :=
    ((h.cd_back (k := 1) h.cd (h.target.cd.of_le (by decide))
      (h.push_ne H.ne)).differentiableAt one_ne_zero).comp q (f := fun p => (u.1,p))
        ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : fderiv ℝ (push g b u) u.2 (fderiv ℝ back q w) = w := by
    have e : back q = u.2 := h.back_push _
    have d : DifferentiableAt ℝ (push g b u) (back q) := e.symm ▸ push_diff H
    rw [← e, ← ContinuousLinearMap.comp_apply, ← fderiv_comp q d hb,
      show push g b u ∘ back = id from funext h.push_back, fderiv_id]
    rfl
  obtain ⟨d, hd⟩ := hf _ he
  have ray (p : V 3) : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
  have pe : fderiv ℝ (push g b u) u.2 u.2 = q := by
    have dh : HasFDerivAt (push g b u) (fderiv ℝ (push g b u) u.2) ((1 : ℝ) • u.2) := by
      rw [one_smul]; exact (push_diff H).hasFDerivAt
    have du := dh.comp_hasDerivAt (1 : ℝ) (ray u.2)
    exact du.unique ((ray q).congr_of_eventuallyEq
      ((le_mem_nhds zero_lt_one).mono fun _ hr => h.push_smul hr u.2))
  rw [hd, map_smul, pe] at he
  apply dotProduct_self_eq_zero.mp
  calc
    _ = (d • q) ⬝ᵥ w := by rw [he]
    _ = 0 := by rw [smul_dotProduct, show q ⬝ᵥ w = 0 from ho, smul_zero]

end

/-- Allow the ending time to vary. If the fixed-time derivative
vanishes the new derivative is a multiple of the ray tangent. -/
theorem slip {p v : V 3} {P : V 3 → V 3} {T : V 3 → ℝ} {r : V 3 × ℝ → V 4}
    (hr : DifferentiableAt ℝ r (P p, T p)) (hp : DifferentiableAt ℝ P p)
    (ht : DifferentiableAt ℝ T p)
    (hz : fderiv ℝ (fun w => r (w, T p)) (P p) (fderiv ℝ P p v) = 0)
    {k} (hk : HasDerivAt (fun t => r (P p, t)) k (T p)) :
    fderiv ℝ (fun x => r (P x, T x)) p v = (fderiv ℝ T p v) • k := by
  have hl := hr.hasFDerivAt.comp (P p) (f := fun w => (w, T p))
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have e : fderiv ℝ r (P p, T p) (fderiv ℝ P p v,0) = 0 :=
    (DFunLike.congr_fun hl.fderiv.symm _).trans hz
  have ek : fderiv ℝ r (P p, T p) (0,1) = k :=
    (hr.hasFDerivAt.comp_hasDerivAt (T p)
      ((hasDerivAt_const _ (P p)).prodMk (hasDerivAt_id _))).unique hk
  have hc := hr.hasFDerivAt.comp p (f := fun x => (P x, T x))
    (hp.hasFDerivAt.prodMk ht.hasFDerivAt)
  refine (DFunLike.congr_fun hc.fderiv v).trans ?_
  change fderiv ℝ r (P p, T p) (fderiv ℝ P p v, fderiv ℝ T p v) = _
  rw [show (fderiv ℝ P p v, fderiv ℝ T p v) =
      (fderiv ℝ P p v, 0) + fderiv ℝ T p v • (0,1) by simp,
    map_add, e, zero_add, map_smul, ek]

theorem tx_var {f : V 3 → V 3} {p} (hf : DifferentiableAt ℝ f p) (s v) :
    fderiv ℝ (fun x => tx s (f x)) p v = tx 0 (fderiv ℝ f p v) := by
  have d : Differentiable ℝ (tx s : V 3 → V 4) :=
    (contDiff_const.tx contDiff_id).differentiable one_ne_zero
  change fderiv ℝ (tx s ∘ f) _ _ = _
  rw [fderiv_comp p (d _) hf, ContinuousLinearMap.comp_apply, ← jacmat_mulVec, jacmat_tx_mulVec]

section
open PRS.Extensions
variable [ChangeAPI] (H : Cast n k g b u)
include H

theorem transverse {c} (hd : v.1 ∈ disk) (hn : v.2 ≠ 0) {y : V 4} (hy : y 0 = 0) {d : ℝ}
    (he : fderiv ℝ (into c) v.1 y = d • heading (met g) (toCart g c v)) : y = 0 := by
  let J := (send c).jac v.1
  let k := heading (shrink c g) v
  let a := (J *ᵥ k) 0
  have gj := germ H.toBasic c _ hd
  have hi : Function.Injective J.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr gj.jac_unit)
  have hk : J *ᵥ k = a • heading (met g) (toCart g c v) := gj.tang_push hn
  rw [← jacmat_mulVec] at he
  change J *ᵥ y = _ at he
  have h : d • k = a • y := by
    apply hi
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, he, hk, smul_comm d]
  have h0 : d * 1 = a * y 0 := congrFun h 0
  rw [mul_one, hy, mul_zero] at h0
  apply hi
  rw [he, h0, zero_smul, Matrix.mulVec_zero]

variable {c : Bool} {E : V 3 → Sky}

@[elab_without_expected_type]
theorem screen_lens [LensAPI] (W : Screen g b u c s E)
    (ht : (toCart g c (E u.2)).t ≠ (toCart g b u).t) :
    Lens (met g) (toCart g b u).t (toCart g b u).phase (toCart g c (E u.2)).t := by
  let v := toCart g b u
  let F p := (E p).1
  let T p := (toCart g c (E p)).t
  let r (x : V 3 × ℝ) := (atQ g (v.1,x.1) x.2).1
  have hw := W.line.self_of_nhds
  have hl : v.LivesTo (met g) (T u.2) := hw.leg.lives
  have dr : DifferentiableAt ℝ r (v.2,T u.2) := by
    have d : DifferentiableAt ℝ (fun x : V 3 × ℝ => ((v.1,x.1),x.2)) (v.2,T u.2) :=
      ((differentiableAt_const _).prodMk differentiableAt_fst).prodMk differentiableAt_snd
    exact (d.afterCdD hl.cd1 one_ne_zero).fst
  have de := (contDiff_into c).differentiable (by decide) (F u.2)
  have dt : DifferentiableAt ℝ T u.2 :=
    ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).differentiableAt).comp _ (f := into c ∘ F)
      (de.comp _ W.diff.fst)
  refine hl.raw.lens_fderiv_iff.mpr fun w ho hz => test H w ho fun z zw => W.lens ht z ?_
  let a (p : V 3) := (ray (met g) v.t (v.phase.1,p) (T u.2)).1
  have da : DifferentiableAt ℝ a v.2 := by
    rw [show a = fun p => sp (atQ g (v.1,p) (T u.2)).1 from (funext fun _ => sp_tx ..).symm]
    exact spot_diff one_ne_zero hl.cd1
  have j : fderiv ℝ (fun p => r (push g b u p, T p)) u.2 z =
      fderiv ℝ T u.2 z • heading (met g) (atQ g v (T u.2)) := by
    refine slip (P := push g b u) (p := u.2) (T := T) (r := r) dr (push_diff H) dt ?_
      (d_event (u := v) hl)
    rw [zw]
    change fderiv ℝ a v.2 w = 0 at hz
    exact (tx_var da _ w).trans (by rw [hz, tx_zero_zero])
  have he : (fun p => r (push g b u p, T p)) =ᶠ[𝓝 u.2] into c ∘ F :=
    W.line.mono fun _ h => congrArg Prod.fst h.eq
  have he' : atQ g v (T u.2) = toCart g c (E u.2) := hw.eq
  rw [he', he.fderiv_eq, fderiv_comp _ de W.diff.fst, ContinuousLinearMap.comp_apply] at j

  let spot (p : V 3) := sp (F p)
  have ds : DifferentiableAt ℝ spot u.2 :=
    W.diff.fst.afterCdD contDiff_sp.contDiffAt one_ne_zero
  have ef : F = fun p => tx s (spot p) := by
    funext p; rw [← W.time p]; exact (tx_sp _).symm
  have ej : fderiv ℝ F u.2 z = tx 0 (fderiv ℝ spot u.2 z) :=
    (ef ▸ tx_var ds s z)
  have k := transverse H W.hd W.ne (by rw [ej]; rfl) j
  rw [ej] at k
  exact (sp_tx ..).symm.trans (congrArg sp k)

variable [BasinAPI] [RayAPI] [LabelAPI]

@[elab_without_expected_type]
theorem screen_tail (W : Screen g b u c s E)
    {d : ℝ} (hs : rpos (E u.2).1 < min d 0.114) :
    rad (entry g (toCart g b u) c s).1 < d ∧
    (sheet g c).Approaches (shrink c g) s (entry g (toCart g b u) c s) ∧
    tailRank g (toCart g b u) c s := by
  let v := toCart g b u
  let e p := entry g (v.1,p) c s
  have hu := inside_117 ((lt_min_iff.mp hs).2.le.trans (by norm_num))
  have he : ∀ᶠ p in 𝓝 u.2, e (push g b u p) = (E p).phase := by
    filter_upwards [W.line, W.diff.fst.continuousAt.eventually (inside_open.eventually_mem hu)]
      with p hw hp
    have h := entry_eq (course_live H.toBasic false) (course_live H.toBasic c) hp hw.eq
    rw [W.time] at h
    exact h
  have eu : e v.2 = (E u.2).phase := he.self_of_nhds
  have ha : (sheet g c).Approaches (shrink c g) s (e v.2) := by
    rw [eu]
    simpa only [W.time] using H.approaches (b := c) W.hd W.ne
  refine ⟨?_, ha, ?_⟩
  · change rad (e v.2).1 < d
    rw [eu]
    exact (lt_min_iff.mp hs).1
  have hl := W.line.self_of_nhds.leg
  rw [time_inside _ _ hu, W.time] at hl
  let L := (sheet g c).label (shrink c g) s
  let S x := (sheet g c).step (shrink c g) s x u.t
  have de : DifferentiableAt ℝ e v.2 := diff_entry hl
  have dl : DifferentiableAt ℝ L (e v.2) := by
    rw [eu]
    simpa only [W.time] using label_diff H c W.hd W.ne
  have hs : ContDiffAt ℝ 1 S (L (e v.2)) :=
    ((contDiffAt_const (c := s)).prodMk
      ((contDiffAt_id (x := L (e v.2))).prodMk (contDiffAt_const (c := u.t)))).andThenCd
      ((H.valid c).raw.cd_step s ((H.ha c).labeling.label_unit ha) u.t)
  have hcomp : (fun p => stamp g c (E p) u.t) =ᶠ[𝓝 u.2] (S ∘ (L ∘ e)) ∘ push g b u := by
    filter_upwards [he] with p hp
    rw [stamp, W.time, labelAt, ← hp]
    rfl
  intro w ho hz
  refine test H w ho fun z zw => W.rank z ?_
  change fderiv ℝ L (e v.2) (fderiv ℝ e v.2 w) = 0 at hz
  have ds := hs.differentiableAt one_ne_zero
  rw [hcomp.fderiv_eq, fderiv_comp u.2 (ds.comp v.2 (dl.comp v.2 de)) (push_diff H),
    ContinuousLinearMap.comp_apply, zw]
  rw [show push g b u u.2 = v.2 from rfl,
    fderiv_comp v.2 ds (dl.comp v.2 de), fderiv_comp v.2 dl de,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hz, map_zero]

end

/-! ### Collecting the readouts -/

variable [RayAPI] [ChangeAPI] [BasinAPI] [LabelAPI] [LensAPI]

theorem picture (H : Cast n k g b u) : Picture g b u (toCart g b u) where
  through q := by
    rcases le_total ((send b).σ * q) 0 with hq | hq
    · obtain ⟨s, hs, rfl⟩ := reach H hq
      exact (home_line H.toBasic hs).leg
    · obtain ⟨s, hs, rfl⟩ := reach_away H hq
      exact (away_line H.start hs.le).leg
  home q hq := by
    obtain ⟨s, hs, rfl⟩ := reach H hq
    exact ⟨s, emits H hs hq, (home_line H.toBasic hs).eq.symm⟩
  away q hq := by
    obtain ⟨s, hs, rfl⟩ := reach_away H hq
    exact ⟨s, hs.le, H.as_cast.outside hs.le,
      (small_iff g (!b) _).mp (by rw [flip, neg_mul]; exact neg_nonpos.mpr hq),
      (away_line H.start hs.le).eq.symm⟩
  lens q := by
    rcases le_total ((send b).σ * q) 0 with hq | hq
    · obtain ⟨s, hs, rfl⟩ := reach H hq
      exact screen_lens H (screen_home H hs
        (((small_iff ..).mp hq).trans_lt (by norm_num [radius])))
    · obtain ⟨s, hs, rfl⟩ := reach_away H hq
      exact screen_lens H (screen_away H hs)
  tail c := by
    intro a d hd ha
    have : c = b ∨ c = !b := by cases b <;> cases c <;> decide
    rcases this with hc | hc <;> subst c
    · have h := H.start.goes_past le_rfl
      filter_upwards [eventually_le_atBot u.t, late H.toBasic h hd ha, in_bay H.toBasic h]
        with s hs hd hr
      exact screen_tail H (screen_home H (H.start.goes_past hs)
        (hr.trans (by norm_num [radius]))) (lt_min hd hr)
    · have h := H.start.away_goes le_rfl
      filter_upwards [eventually_lt_atBot (seat g b u).t, late H.toBasic h hd ha,
        in_bay H.toBasic h] with s hs hd hr
      exact screen_tail H (screen_away H hs) (lt_min hd hr)

/-! ### Sector consequence -/

variable [ArenaAPI]

theorem cone {rho cap : ℝ} (H : Course.Basic n k g)
    (ht : ∀ x, rad x ≤ rho → Track g false x)
    (ha : ∀ s x, (sheet g true).r s x < 0.104)
    (hr : rho < 0.001) (hc : cap ∈ Icc 0.193 0.202) :
    Sector.Cone rho (fun _ _ => 1) ∅ cap g := by
  have path {q e} (hv : Sector.Allowed rho (fun _ _ => 1) q e) :
      ∃ u, Cast n k g false u ∧ u.1 = toI (tx q e.1) ∧
        toCart g false u = Sky.ofPhase q e :=
    tube_cast (v := Sky.ofPhase q e) H ht hr hv.mem hv.ne
  constructor
  · intro q e hv
    obtain ⟨u, K, -, he⟩ := path hv
    have P := picture K
    rw [he] at P
    have G : Sector.Gate cap g := (H.base false).gate (course_live H false)
      ⟨le_trans (by norm_num) hc.1, hc.2.trans (by norm_num)⟩
    have h := P.spill ha (d := cap) ⟨lt_of_lt_of_le (by norm_num) hc.1, hc.2.trans (by norm_num)⟩
    obtain ⟨s, hs, hq⟩ := (h.and (slice_true.eventually (eventually_ge_atTop q))).exists
    have hp := P.through (slice true s)
    unfold atQ Sky.atTime at hs; unfold through at hp
    rw [Sky.phase_ofPhase] at hs hp
    exact G.exit hp hq (Sector.tube_before G.large
      (hr.trans_le (le_trans (by norm_num) hc.1)) hv.mem) hs.le
  · intro q e hv t hq _
    obtain ⟨u, K, -, he⟩ := path hv
    have h := (picture K).lens t
    rw [he, Sky.phase_ofPhase] at h
    exact h hq.ne'
  · intro q e _ t _ _ hz; exact hz.2
  · intro q e f hv hw he t hq _ _ heq
    obtain ⟨u, K, hu, h1⟩ := path hv
    obtain ⟨v, J, hv, h2⟩ := path hw
    have h := unique (q := t) K J (.inl (by rw [hu,hv,he])) (abs_one (α := ℝ))
    rw [h1,h2,one_mul,one_mul] at h
    refine (h (sub_pos.mpr hq) (sub_pos.mpr hq) ?_).2
    unfold atQ Sky.atTime
    rw [Sky.phase_ofPhase, Sky.phase_ofPhase]
    exact congrArg (tx t) heq

public theorem makeAPI : API where
  picture := picture
  unique := unique
  cone := cone

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Geo.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo
