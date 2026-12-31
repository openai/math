module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.ConnectingTrajectories
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.AsymptoticField.Transport


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Compensation (pullback through a postmap)

We ultimately need to retain a strip going backwards through playback;
we'll know how to do that at motor level by elementary arguments.
So we need to pull approximate trajectories back to motor level.
The forward maps are the postmaps.
We don't estimate their ranges beforehand;
instead we directly construct lifts by Peano, a Jacobian-inverted
correction to the ideal velocity compensating for velocity errors.
See `Post.pull`.
-/

namespace HarmonicTransfer.TwoRegionControl.Kick

open Analysis.AsymptoticField Set Metric Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {p : AsymptoticVector3} {r d : ℝ}

/-- Ball radius `d`; start inside; on any trajectory prefix in the
ball, speed ≤ `r < d` outside radius `r`. Then through to the end. -/
lemma through {f : Wind} {a b : 𝓡} {x₀}
    (hab : uIcc a b ⊆ I)
    (hn : NearlyInternalOn (uncurry f) (I ×ˢ closedBall p d))
    (hx : x₀ ∈ ball p d)
    (hr : 0 ≤ r) (hd : r < d)
    (slow : ∀ t ∈ uIcc a b, ∀ x, CTraj f x (uIcc a t) → x a = x₀ →
      MapsTo x (uIcc a t) (ball p d) →
      ∀ t' ∈ uIcc a t, r < ‖x t' - p‖ → ‖f t' (x t')‖ ≤ r) :
    ∃ x, CTraj f x (uIcc a b) ∧ x a = x₀ ∧ MapsTo x (uIcc a b) (ball p d) := by
  -- Extend via a ball clip.
  obtain ⟨z, zr, zm, zid⟩ := exists_ballClip p (hr.trans_lt hd)
  let g t x := f t (z x)
  have gn : NearlyInternalOn (uncurry g) (uIcc a b ×ˢ univ) :=
    hn.comp (.prod (.fst .id) (zr.ni.after (.snd .id))) (fun _ h => ⟨hab h.1, zm _⟩)
  have recover {t x} (h : CTraj g x (uIcc a t)) (hm : MapsTo x (uIcc a t) (ball p d)) :
      CTraj f x (uIcc a t) :=
    h.congr_field (fun u hu => congrArg (f u) (zid _ (hm hu)).symm)

  -- Bootstrap on an intermediate ball.
  obtain ⟨s, hs, sd⟩ := exists_between (max_lt hd (mem_ball_iff_norm.mp hx))
  obtain ⟨rs, xs⟩ := max_lt_iff.mp hs
  have prior t (ht : t ∈ uIcc a b) x (h : CTraj g x (uIcc a t)) (ha : x a = x₀) :
      MapsTo x (uIcc a t) (ball p d) := by
    suffices ∀ u ∈ uIcc a t, ‖x u - p‖ < s from
      fun u hu => mem_ball_iff_norm.mpr ((this u hu).trans sd)
    refine (h.ni.sub (.const _)).bootstrap (by rw [ha]; exact xs.le) ?_
    intro u hu hm
    have hu' := uIcc_subset_uIcc_left ht hu
    have maps : MapsTo x (uIcc a u) (ball p d) :=
      fun w hw => mem_ball_iff_norm.mpr ((hm w hw).trans_lt sd)
    have tx := recover (h.mono (uIcc_subset_uIcc_left hu)) maps
    by_contra! big
    -- If reaching radius s, can't have come from inside: stay near x u back to a.
    obtain ⟨c, rc, cs⟩ := exists_between rs
    have short : ‖a - u‖ * r < c := by
      have small {z} (hz : z ∈ I) : ‖z‖ ≤ 1 := (norm_mono hz.1 hz.2).trans_eq norm_one
      trop [small (hab left_mem_uIcc), small (hab hu'), hr, rc]
    have rev := (uIcc_comm u a).subset
    have far {w} (near : ‖x w - x u‖ ≤ c) : s ≤ ‖x w - p‖ := by
      by_contra! small
      apply big.not_gt
      rw [← sub_sub_sub_cancel_left _ _ (x w)]
      trop [near, small, cs]
    have tail : ‖x a - x u‖ < c := by
      refine tx.ni.stay tx.deriv rev (hr.trans rc.le) short ?_
      exact fun w hw near => slow u hu' x tx ha maps w (rev hw) (rs.trans_le (far near))
    exact (far tail.le).not_gt (ha.symm ▸ xs)

  have ex : ∃ x, CTraj g x (uIcc a b) ∧ x a = x₀ :=
    NearlyInternalOn.exists_traj_of_bound gn fun t ht x h ha =>
      (norm_le_norm_sub_add _ p).trans (add_le_add
        (mem_ball_iff_norm.mp (prior t ht x h ha right_mem_uIcc)).le le_rfl)
  obtain ⟨x, h, ha⟩ := ex
  have maps := prior b right_mem_uIcc x h ha
  exact ⟨x, recover h maps, ha, maps⟩

variable {v w P : Wind} {U : Set AsymptoticVector3} {R : ℝ}
variable (hp : Post v w P U R)
variable (hs : closedBall p d ⊆ U) (hr : 0 ≤ r) (hd : r < d)
variable (hv : NearlyInternalOn (uncurry v) (I ×ˢ closedBall p d))
variable (supp : ∀ ⦃t x⦄, v t x ≠ 0 → ‖x - p‖ ≤ r)

include hp hs hr hd hv supp in
/-- Chain rule in the open ball. Obtain the "time part" by comparing
at the point of contact with an exact solution. -/
lemma derive (diff : CNIDiff P I (closedBall p d))
    {a b} (hab : uIcc a b ⊆ I)
    {x : 𝓡 → AsymptoticVector3} {t} (ht : t ∈ uIcc a b) (hx : x t ∈ ball p d)
    {u} (hu : HasDerivWithinAt x u (uIcc a b) t) :
    HasDerivWithinAt (fun s => P s (x s))
      (dirDerivWithin univ (u - v t (x t)) (P t) (x t) + w t (P t (x t))) (uIcc a b) t := by
  have side {s} (h : s ∈ uIcc a b) :
      HasDerivWithinAt (fun q => P q (x q))
        (dirDerivWithin univ (u - v t (x t)) (P t) (x t) + w t (P t (x t))) (uIcc t s) t := by
    have sub := uIcc_subset_uIcc ht h
    obtain ⟨z, tz, eq, maps⟩ := through (sub.trans hab) hv hx hr hd (by
      intro _ _ y _ _ _ t _ h
      simp [show v t (y t) = 0 from by_contradiction fun a => h.not_ge (supp a), hr])
    have tz' := hp.tracks (sub.trans hab) ordConnected_uIcc z
      (maps.mono_right (ball_subset_closedBall.trans hs)) tz
    have dz := tz.deriv t left_mem_uIcc
    have dz' := tz'.deriv t left_mem_uIcc
    rw [eq] at dz dz'
    have delta := diff.deriv_touch left_mem_uIcc (sub.trans hab)
      (closedBall_mem_nhds_of_mem hx) dz.continuousWithinAt eq ((hu.mono sub).sub dz)
    exact (delta.add dz').congr (fun _ _ => (sub_add_cancel ..).symm) ((sub_add_cancel ..).symm)
  refine ((side left_mem_uIcc).union (side right_mem_uIcc)).mono ?_
  rw [uIcc_comm t a]
  exact uIcc_subset_uIcc_union_uIcc

include hp hs hr hd hv supp in
/-- Pull an approximate trajectory `y` back through a postmap,
starting at the final time in a ball of radius `d` where the postmap
acts and outside a smaller ball of radius `r` the ideal field vanishes.
We need the residual bound only when in range of the postmap.
Then we can follow the ideal field backwards approximately, with
the *same* endpoints as `y`. -/
theorem Post.pull (hR : 0 < R)
    (hw : NearlyInternalOn (fun z => w z.1 (P z.1 z.2)) (I ×ˢ U))
    {y : CCurve AsymptoticVector3} (hy : y.Reg I) (endpt : y 1 ∈ ball p d)
    {ε} (he : ∀ t ∈ I, y t ∈ P t '' U → ‖y.d t - w t (y t)‖ ≤ ε)
    (small : R ^ 2 * ε ≤ r) :
    ∃ x : CCurve AsymptoticVector3, x.Tracks I (R ^ 2 * ε) v ∧ x 0 = y 0 ∧ x 1 = y 1 := by
  have bi := ball_subset_closedBall.trans hs
  have nd : CNIDiff P I (closedBall p d) := .of_cjet
    (hp.ni.mono (prod_mono Subset.rfl hs))
    (fun t ht => (hp.reg t ht).mono hs)
    (closedBall_mem_nhds _ (lt_min (hr.trans_lt hd) (inv_pos.mpr hR)))
    (fun x hx v hv => JetThick.closedBall p d x hx v
      ((mem_closedBall_zero_iff.mp hv).trans (min_le_left ..)))
    (fun t ht x hx =>
      (hp.jet t ht x (hs hx)).mono_set (closedBall_subset_closedBall (min_le_right ..)))

  let j t := jacobianWithin univ (P t)
  have nj : NearlyInternalOn (uncurry j) (I ×ˢ closedBall p d) := nd.ni_jacobian
  let f t z := v t z + (j t z).adjugate *ᵥ (y.d t - w t (P t z))
  have hn : NearlyInternalOn (uncurry f) (I ×ˢ closedBall p d) :=
    hv.add (nj.adjugate.mulVec
      ((hy.ni_d.comp (.fst .id) (fun _ h => h.1)).sub (hw.mono (prod_mono Subset.rfl hs))))

  have win : uIcc 1 0 = I := uIcc_of_ge zero_le_one
  have key s (h : s ∈ uIcc 1 0) x (xt : CTraj f x (uIcc 1 s)) (xa : x 1 = y 1)
      (maps : MapsTo x (uIcc 1 s) (ball p d)) :
      (∀ t ∈ uIcc 1 s, y t = P t (x t)) ∧
      ∀ t ∈ uIcc 1 s, ‖f t (x t) - v t (x t)‖ ≤ R ^ 2 * ε := by
    have sub := (uIcc_subset_uIcc_left h).trans win.subset
    have xm := maps.mono_right bi
    -- Exact alignment by equality of derivatives.
    have diff t (ht : t ∈ uIcc 1 s) :
        HasDerivWithinAt (fun u => P u (x u)) (y.d t) (uIcc 1 s) t := by
      have g := derive hp hs hr hd hv supp nd sub ht (maps ht) (xt.deriv t ht)
      have det : (j t (x t)).det = 1 := hp.det _ (sub ht) _ (xm ht)
      unfold f at g
      rw [add_sub_cancel_left, ← jacobianWithin_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, det, one_smul, Matrix.one_mulVec, sub_add_cancel] at g
      exact g
    have ni : NearlyInternalOn (fun t => y t - P t (x t)) (uIcc 1 s) :=
      (hy.ni.mono sub).sub (hp.ni.comp (.prod .id xt.ni) (fun _ ht => ⟨sub ht, xm ht⟩))
    have aligned t (ht : t ∈ uIcc 1 s) : y t = P t (x t) := by
      have eq := ni.eq_of_deriv_zero_of_mem (fun u hu => by
        have := ((hy.deriv u (sub hu)).mono sub).sub (diff u hu)
        rw [sub_self] at this
        exact this) ht
      simpa [xa, hp.finish (bi endpt), sub_eq_zero] using eq
    -- So the residual hypothesis applies, and transfers at cost R^2.
    refine ⟨aligned, fun t ht => ?_⟩
    have err := he t (sub ht) ⟨_, xm ht, (aligned t ht).symm⟩
    have njt : ‖j t (x t)‖ ≤ R := by
      unfold j
      simpa using! ((hp.jet t (sub ht) _ (xm ht)).cjac (inv_pos.mpr hR) Subset.rfl).norm
    rw [aligned t ht] at err
    unfold f
    rw [add_sub_cancel_left]
    refine (norm_mulVec_le ..).trans (mul_le_mul ((norm_adjugate_le _).trans ?_) err
      (norm_nonneg _) (sq_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) njt 2

  obtain ⟨x, xt, xa, xm⟩ := through win.subset hn endpt hr hd (by
    intro s h x xt xa xm t ht big
    have est := ((key s h x xt xa xm).2 t ht).trans small
    rwa [show v t (x t) = 0 from by_contradiction fun e => big.not_ge (supp e), sub_zero] at est)
  obtain ⟨eq, err⟩ := key 0 right_mem_uIcc x xt xa xm
  have left := (eq 0 right_mem_uIcc).trans (hp.start (bi (xm right_mem_uIcc)))
  rw [win] at err xt xm
  exact ⟨⟨x, fun t => f t (x t)⟩, ⟨⟨xt.ni, hn.comp (.prod .id xt.ni)
    (fun _ ht => ⟨ht, ball_subset_closedBall (xm ht)⟩), xt.deriv⟩, err⟩, left.symm, xa⟩

end HarmonicTransfer.TwoRegionControl.Kick

namespace HarmonicTransfer.TwoRegionControl
open Analysis.AsymptoticField Return Set Metric Kick
open scoped FastCol

variable [Scale] [Params] {v w : Wind} {l : Shore}

/-! ## Stationary at motor level

* Main (large main ball) through load to end of dwell;
* reserve through incoming;
* target (at its source position) until placement.

For all three, the path is **stationary** on ideal motors, so
postmaps immediately yield the desired charts. For actual placement
of the target we'll use alignment.
-/

namespace Assembly

/-- Positions to be held stationary. -/
structure Station (L : Set AsymptoticVector3) (f : Frame) : Prop where
  reg : RegularOn f L
  jet : Affordable L (fee 274) f
  away : ∀ x ∈ L, wi 0.92 < ‖f x‖

def Holds (v : Wind) (L room : Set AsymptoticVector3) (a z : 𝓡) (f : Frame) : Prop :=
  ∃ p : Bridge (single v) L room a z f f, p.Cost (fee 279) ∧
    ∀ t ∈ Icc a z, ∀ x ∈ L, ∀ y ∈ L,
      ‖f x - f y‖ ≤ e 181 * ‖p.path t x - p.path t y‖

variable {L U room : Set AsymptoticVector3} {a b z : 𝓡} {f : Frame} {R : ℝ}

theorem Holds.join (h : Holds v L room a b f) (k : Holds v L room b z f) :
    Holds v L room a z f := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  exact ⟨p.join q, hp.join hq, p.join_prop q (P := fun _ F =>
    ∀ x ∈ L, ∀ y ∈ L, ‖f x - f y‖ ≤ e 181 * ‖F x - F y‖) hp' hq'⟩

variable [FarApart]

theorem Station.holds (s : Station L f) (k : Clip a z v w U room R) (hm : MapsTo f L U)
    (h : ∀ x ∈ L, ∀ t ∈ I, v t (f x) = 0) :
    Holds w L room a z f := by
  let p := Bridge.still zero_le_one s.reg hm h
  refine ⟨k.play p, k.play_cost (fun _ _ => s.jet) (by trop []) (by trop []), ?_⟩
  intro t ht x hx y hy
  exact (k.post.co _ (untick_mem k.lt ht) (hm hx) (hm hy)).trans
    (mul_le_mul_of_nonneg_right k.price.2 (norm_nonneg _))

theorem Station.stays (s : Station L f) (k : Clip a z v w U room R) (hm : MapsTo f L U)
    {A} (hv : Layout.Maneuver v A) :
    Holds w L room a z f :=
  s.holds k hm fun x hx _ _ => by_contradiction fun h => (s.away x hx).not_ge (hv.supp h)

theorem Station.rests (s : Station L f) (k : Clip a z 0 w U room R)
    (hm : MapsTo f L U) :
    Holds w L room a z f :=
  s.holds k hm fun _ _ _ _ => rfl

lemma charge280 : Charge (fee 279) (fee 280) :=
  ⟨le_rfl, by trop []⟩

/-! ### Transit -/

omit [FarApart] in
theorem regular_toSide : Regular toSide :=
  (RegularOn.const rSide⁻¹).smul (RegularOn.id.sub (RegularOn.const pSide))

lemma map_main : MapsTo toSide mainRoom Dwell.mainBall := by
  have H : toSide 0 = Pi.single 2 (-1) := by
    rw [toSide, zero_sub, pSide, smul_neg, ← Pi.single_smul, smul_eq_mul,
      inv_mul_cancel₀ rSide_ne, Pi.single_neg]
  intro x hx
  rw [Dwell.mainBall, ← H, Metric.mem_closedBall, dist_eq_norm_sub, dist_to, sub_zero]
  trop [mem_closedBall_zero_iff.mp hx]

lemma station_main : Station mainRoom toSide where
  reg := regular_toSide.mono (subset_univ _)
  jet x hx := by
    have j : JetBound (closedBall 0 (fee 274)⁻¹) id x ‖rSide‖ :=
      JetBound.id ((mem_closedBall_zero_iff.mp hx).trans (by trop []))
        (fun _ h => (mem_closedBall_zero_iff.mp h).trans (by trop []))
    exact ((JetBound.const rSide⁻¹).smul (j.sub (JetBound.const pSide))).mono (by trop [norm_pSide])
  away _ hx := by rw [rim_main (map_main hx)]; trop []

section
variable [Capacity]

public theorem Show.transit [HarmCol] (j : Show) :
    ∃ F, Transit j.u F := by
  have h₁ := station_main.stays j.reel.loadOuter map_main j.correct.load
  have h₂ := station_main.stays j.reel.approachOuter map_main j.correct.approach
  have h₃ := station_main.rests j.pauseOuter map_main
  obtain ⟨p, hp, hc⟩ := (h₁.join h₂).join h₃
  refine ⟨slot pSide p.path, ?_⟩
  refine {
    toRides := rides_command j.active hp charge280 pSide norm_pSide.le
      (fun _ h => le_of_eq h) Subset.rfl
      (fun _ hx => p.traj hx)
    start := fun x hx => (congrArg ofSide (p.start hx)).trans (of_to x)
    finish := fun x hx => (congrArg ofSide (p.finish hx)).trans (of_to x)
    loc := ?_
    co := ?_
  }
  · intro t ht x hx
    change ‖toSide (ofSide _)‖ = 1
    rw [to_of]
    exact p.loc t ht hx
  · intro t ht x y hx hy
    change _ ≤ _ * ‖ofSide _ - ofSide _‖
    rw [dist_of]
    trop [hc t ht x hx y hy, dist_to x y]

omit [FarApart] in
public theorem transit_switch {u u' : Program.Wave degree} {F} (h : Transit u F)
    (e : EqOn u' u preTime) : Transit u' F where
  __ := h
  toRides := h.toRides.switch (by trop []) (fun _ ht _ _ => by rw [command, command, e ht])

end

/-! ### For the reserve paths -/

theorem station_reserve : Station reserve id where
  reg := RegularOn.id
  jet := Affordable.id (by trop []) (fun _ hx => by trop [reserve_norm hx])
  away x hx := by rw [id_eq, reserve_norm hx]; trop []

theorem station_target (hl : l.Good) : Station l.target l.fromSub where
  reg := hl.regular_fromSub.mono (subset_univ _)
  jet := fun _ hx => ((hl.jet_fromSub hx).mono (by trop [])).mono_set
    (closedBall_subset_closedBall (by trop []))
  away x hx := by rw [hl.fromSub_norm hx]; trop []

variable [Capacity]

theorem Show.until_placement (j : Show) (hl : l.Good) :
    ∃ p : Bridge j.sched l.target nook tLoad tPlace l.fromSub l.fromSub, p.Cost (fee 279) := by
  have hm : MapsTo l.fromSub l.target plusBall := fun _ hx =>
    mem_closedBall_zero_iff.mpr ((hl.fromSub_norm hx).le.trans (by trop []))
  have hd : MapsTo l.fromSub l.target Dwell.sideBall := fun _ hx =>
    mem_closedBall_zero_iff.mpr ((hl.fromSub_norm hx).le.trans (by trop []))
  have hs : MapsTo l.fromSub l.target Shear.tube := by
    intro x hx
    have e : l.fromSub x 2 = l.flat x 2 := by simp [Shore.fromSub, toSub]
    exact ⟨(hl.fromSub_norm hx).le.trans (by trop []), by rw [e]; trop [hx.2]⟩
  have s := station_target hl
  have a := s.stays j.reel.load hm j.correct.load
  have b := s.stays j.reel.approach hm j.correct.approach
  have c := s.rests j.pause hd
  have d := s.rests j.scan hs
  have e := s.stays j.reel.depart hm j.correct.depart
  have k := s.stays j.reel.pack hm j.correct.pack
  obtain ⟨p, hp, -⟩ := (a.join b).join c
  obtain ⟨q, hq, -⟩ := (d.join e).join k
  refine ⟨(p.pre le_rfl).join (q.sw le_rfl), ?_⟩
  apply Bridge.Cost.join
  · exact hp
  · exact hq

end Assembly

/-!
## Strip retention, motor level

Consider approximate trajectories in motor variables
(in particular **normalized** time).
For localization while retaining the strip going backwards,
use a barrier argument: speed is small (in appropriate
coordinates) outside the strip, at least in its vicinity.
For departure we separately retain thinness by the normal
non-compression condition.
-/

namespace Assembly.Retention

variable [FarApart]

abbrev noise := (e 100)⁻¹

/-- If speed is tiny outside a strip, while in its vicinity,
we stay in the strip going backwards from it. -/
theorem barrier {r} (lo : noise < r) (hi : r ≤ wi 0.92)
    {y dy : 𝓡 → AsymptoticVector3} (hn : NearlyInternalOn y I)
    (hd : ∀ t ∈ I, HasDerivWithinAt y (dy t) I t)
    (slow : ∀ t ∈ I, ‖y t‖ ≤ wi 0.76 → ¬ IsStrip r (y t) → ‖dy t‖ ≤ noise)
    (h : IsStrip r (y 1)) : IsStrip r (y 0) := by
  by_contra h₀
  have hI : (1 : 𝓡) ∈ I := ⟨zero_le_one, le_rfl⟩
  have bound {z} (hz : IsStrip r z) : ‖z‖ < wi 0.76 :=
    (hz.norm_le (by trop [hi])).trans_lt (by trop [])
  -- Find a point outside but in the vicinity.
  obtain ⟨t, ht, hm, hmt⟩ : ∃ t ∈ I, ‖y t‖ ≤ wi 0.76 ∧ ¬ IsStrip r (y t) := by
    rcases le_total ‖y 0‖ (wi 0.76) with h' | h'
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h', h₀⟩
    have e : uIcc 1 0 = I := uIcc_of_ge zero_le_one
    rw [← e] at hn ⊢
    obtain ⟨t, ht, he, -⟩ := hn.norm_hit (bound h).le h'
    exact ⟨t, ht, he.le, fun hs => (bound hs).ne he⟩

  -- Going forward from t, can't move distance r to get to strip.
  have sub := uIcc_subset_Icc ht hI
  have short : ‖1 - t‖ * noise < r := by trop [lo, norm_mono ht.1 ht.2]
  refine hmt (h.shift hi (hn.stay hd sub (by trop [lo]) short ?_).le)
  intro s hs hnear
  exact slow s (sub hs) (by trop [hm, hnear, hi]) fun h => hmt (h.shift hi hnear)

variable {x : CCurve AsymptoticVector3}

theorem support {r} (lo : noise < r) (hi : r ≤ wi 0.92)
    (hs : ∀ {t y}, v t y ≠ 0 → IsStrip r y)
    (hx : x.Tracks I noise v) :
    IsStrip r (x 1) → IsStrip r (x 0) := by
  refine barrier lo hi hx.ni hx.deriv ?_
  intro t ht _ hout
  have hv : v t (x t) = 0 := by by_contra h; exact hout (hs h)
  simpa only [hv, sub_zero] using hx.err t ht

theorem compact (hs : ∀ {t y}, v t y ≠ 0 → ‖y‖ ≤ wi 0.92)
    (hx : x.Tracks I noise v) :
    retained (x 1) → retained (x 0) :=
  support (by trop []) le_rfl (fun h => IsStrip.retained_of_small (hs h)) hx

theorem narrow (hs : ∀ {t y}, v t y ≠ 0 → ‖y‖ ≤ wi 0.92)
    (hs' : ∀ {t y}, v t y ≠ 0 → ‖y 2‖ ≤ (e 194.5)⁻¹)
    (hx : x.Tracks I noise v) :
    thin (x 1) → thin (x 0) :=
  support (by trop []) (by trop [])
    (fun h => (IsStrip.retained_of_small (hs h)).change (hs' h)) hx

/-! ### Departure: one-sided preservation of thinness

Even if the velocity doesn't vanish off the thin strip, suppose
it hardly compresses the normal coordinate. On an approximate
trajectory, weight the squared normal coordinate by `1 + t` to
get a quantity whose derivative is at least minus a constant times
squared normal velocity error. Thus thinness preserved backwards
by the mean value theorem.
-/

omit [Params] [FarApart] in
lemma loss {y v t : 𝓡} (ht : t ∈ I) (h : -(y ^ 2) / 8 ≤ y * v) (dy) :
    -(8 * (dy - v) ^ 2) ≤ y ^ 2 + (1 + t) * (2 * y * dy) := by
  have := ht.1
  linear_combination
    (1 + t) * (2 * h + sq_nonneg (y / 2 + 2 * (dy - v))) +
    (y ^ 2 / 2 + 4 * (dy - v) ^ 2) * ht.2

omit [Params] [FarApart] in
lemma thinness {y dy v : 𝓡 → 𝓡} (hn : NearlyInternalOn y I)
    (hd : ∀ t ∈ I, HasDerivWithinAt y (dy t) I t)
    (hv : ∀ t ∈ I, -(y t ^ 2) / 8 ≤ y t * v t)
    {δ} (he : ∀ t ∈ I, ‖dy t - v t‖ ≤ δ) (hy : ‖y 1‖ ≤ δ) :
    ‖y 0‖ ≤ δ := by
  have f : NearlyInternalOn (fun t => (1 + t) * y t ^ 2) I :=
    ((NearlyInternalOn.const _).add NearlyInternalOn.id).mul (hn.pow 2)
  have d (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => (1 + s) * y s ^ 2)
        (y t ^ 2 + (1 + t) * (2 * y t * dy t)) I t := by
    simpa using! ((hasDerivAt_id' t).hasDerivWithinAt.const_add 1).mul ((hd t ht).fun_pow 2)
  obtain ⟨t, ht', hm⟩ := f.mvtWithin_Icc zero_le_one d
  have hs : y 0 ^ 2 ≤ 2 * y 1 ^ 2 + 8 * (dy t - v t) ^ 2 := by
    rw [sub_zero, mul_one, add_zero, one_mul, one_add_one_eq_two] at hm
    rw [← add_neg_le_iff_le_add, ← le_sub_iff_add_le', hm]
    exact loss ht' (hv t ht') (dy t)
  trop [norm_mono (sq_nonneg _) hs, he t ht', hy]

theorem departure (hs : ∀ {t y}, v t y ≠ 0 → ‖y‖ ≤ wi 0.92)
    (hv : ∀ t ∈ I, ∀ y : AsymptoticVector3, -(y 2 ^ 2) / 8 ≤ y 2 * v t y 2)
    (hx : x.Tracks I noise v) (h : thin (x 1)) :
    thin (x 0) := by
  have h' := compact hs hx h.retained_of_thin
  let L : AsymptoticVector3 →L[𝓡] 𝓡 := .proj 2
  apply h'.change
  exact thinness (hx.ni.clm L)
    (fun t ht => L.hasFDerivAt.comp_hasDerivWithinAt _ (hx.deriv t ht))
    (fun t ht => hv t ht (x t))
    (fun t ht => (norm_le_pi_norm _ 2).trans ((hx.err t ht).trans (by trop [])))
    h.last

/-! ### Placement: strip moves with the graph -/

theorem placement (hl : l.Good)
    {c} (hg : Align.Restrained l v c)
    (hx : x.Tracks I noise v) (hp : x 1 ∈ l.patch) :
    thin (x 0) := by
  let f (t) := l.g (plane (x t))
  let y (t) := x t - vertical (c t * f t)
  let D (t) := fderiv 𝓡 l.g (plane (x t))
  let df (t) := D t (plane (x.d t))
  let dy (t) := x.d t - vertical (deriv c t * f t + c t * df t)
  have hd (t) : HasFDerivAt l.g (D t) (plane (x t)) :=
    (hl.reg.regAt Filter.univ_mem).diff.hasFDerivAt
  have e (t) : f t = l.g (x t) := hl.plane_eq _
  have still {t} (ht : c t = 0) : y t = x t := by
    unfold y; rw [ht, zero_mul, vertical.map_zero, sub_zero]
  rw [← still hg.start]
  refine barrier (by trop []) (by trop []) (dy := dy) ?_ ?_ ?_ ?_
  · have h : NearlyInternalOn f I := hl.reg.ni.comp (hx.ni.clm planeL) fun _ _ => trivial
    exact hx.ni.sub (((hg.reg.ni.mono (subset_univ I)).mul h).clm vertical)
  · intro t ht
    have dg := planeL.hasFDerivAt.comp_hasDerivWithinAt _ (hx.deriv t ht)
    have h : HasDerivWithinAt f (df t) I t := (hd t).comp_hasDerivWithinAt t dg
    have dc : HasDerivWithinAt c (deriv c t) I t :=
      (hg.reg.regAt Filter.univ_mem).diff.hasDerivAt.hasDerivWithinAt
    exact (hx.deriv t ht).sub (vertical.hasFDerivAt.comp_hasDerivWithinAt _ (dc.mul h))
  · intro t ht hnear hout
    unfold y at hnear
    have hc := hg.bound t ht
    rw [e, hl.norm_drop_scaled _ hc] at hnear
    have hv : v t (x t) = vertical (deriv c t * f t) := by
      rw [e]
      rcases hg.supp t ht _ hnear with h | ⟨hz, h⟩
      · exact h
      · exact (hout ((still hz).symm ▸ h)).elim
    -- So the tangential velocity is tiny.
    have htiny : ‖plane (x.d t)‖ ≤ noise := by
      rw [← plane_drop _ (deriv c t * f t), ← hv]
      exact (norm_plane_le _).trans (hx.err t ht)
    have nD : ‖D t‖ ≤ 1 := (hd t).le_of_lip' zero_le_one
      (Filter.Eventually.of_forall fun _ => by rw [one_mul]; exact hl.lip _ _)
    unfold dy df
    rw [vertical.map_add, ← hv, ← sub_sub]
    trop [hx.err t ht, htiny, nD, norm_vertical_le, hc]
  · have he : y 1 = l.flat (x 1) := by dsimp [y]; rw [e, hg.finish, one_mul]; rfl
    rw [he]
    exact IsStrip.small (by rw [hl.norm_flat]; trop [hl.patch_norm hp])
      (hp.2.trans (by trop []))

end Assembly.Retention

/-!
## Retention through the outgoing path

Use compensation to pull back through each postmap; then
it suffices to retain for approximate trajectories of the
normalized motors, as done in `Retention`.
-/

namespace Assembly
open Retention Function

/-- Hypotheses on an approximate trajectory, side units and slot time. -/
structure Follows (w : Wind) (S : Set 𝓡) (x : CCurve AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (uncurry w) (S ×ˢ swBall)
  reg : x.Reg S
  err (t) (ht : t ∈ S) (h : x t ∈ nook) :
    ‖x.d t - w t (x t)‖ ≤ (fee 288)⁻¹

variable {S : Set 𝓡} {x : CCurve AsymptoticVector3}

/-- Convert to side units. -/
def localize (x : CCurve AsymptoticVector3) : CCurve AsymptoticVector3 where
  val t := toSide (x t)
  d t := rSide⁻¹ • x.d t

variable [FarApart]

theorem follows_localize (hx : x.Reg S) (h : followsNear x S v)
    (hw : NearlyInternalOn (uncurry w) (S ×ˢ swBall))
    (hw' : ∀ t y, v t (ofSide y) = rSide • w t y) :
    Follows w S (localize x) where
  ni := hw
  reg := {
    ni := regular_toSide.ni.after hx.ni
    ni_d := (NearlyInternalOn.const _).smul hx.ni_d
    deriv t ht := ((hx.deriv t ht).sub_const pSide).const_smul rSide⁻¹
  }
  err t ht hnear := by
    have hnear' : ‖toSide (x t)‖ ≤ wi 0.005 := le_trans hnear (by trop [])
    have e := hw' t (toSide (x t))
    rw [of_to] at e
    change ‖rSide⁻¹ • x.d t - w t (toSide (x t))‖ ≤ _
    rw [← inv_smul_smul₀ rSide_ne (w t _), ← e, ← smul_sub]
    trop [h t ht hnear']

namespace Clip

variable {a z : 𝓡} {U : Set AsymptoticVector3} {R : ℝ}

/-- Pull through one clip, with a ball chosen to allow compensation. -/
theorem pull (k : Clip a z v w U nook R)
    (h : Follows w S x) (hs : Icc a z ⊆ S)
    (hv : NearlyInternal (uncurry v))
    {r d : ℝ} {p : AsymptoticVector3} (hr : noise ≤ r) (hd : r < d)
    (hU : closedBall p d ⊆ U)
    (hsupp : ∀ ⦃t u⦄, v t u ≠ 0 → ‖u - p‖ ≤ r)
    (hz : ‖x z - p‖ ≤ r) :
    ∃ y : CCurve AsymptoticVector3, y.Tracks I noise v ∧ y 0 = x a ∧ y 1 = x z := by
  let c := tick a z
  have cm : MapsTo c I S := fun _ ht => hs (tick_mem k.lt.le ht)
  have cn : NearlyInternalOn c I := (ni_tick a z).mono (subset_univ _)
  let xc : CCurve AsymptoticVector3 := ⟨x ∘ c, fun t => (z - a) • x.d (c t)⟩
  have hx : xc.Reg I := {
    ni := h.reg.ni.comp cn cm
    ni_d := (NearlyInternalOn.const _).smul (h.reg.ni_d.comp cn cm)
    deriv t ht := (h.reg.deriv _ (cm ht)).scomp t (deriv_tick a z t).hasDerivWithinAt cm
  }
  have left : xc 0 = x a := congrArg x.val (tick_zero a z)
  have right : xc 1 = x z := congrArg x.val (tick_one a z)
  have endpt : xc 1 ∈ ball p d := by
    rw [right, mem_ball_iff_norm]
    exact hz.trans_lt hd
  have gain : R ^ 2 * (fee 288)⁻¹ ≤ noise := by trop [k.price.1, k.price.2]
  refine (k.post.pull hU ((norm_nonneg _).trans hz) hd (hv.mono (subset_univ _)) hsupp
    (zero_lt_one.trans_le k.price.1) ?_ hx endpt ?_ (gain.trans hr)).elim ?_
  · exact (NearlyInternalOn.const (z - a)).smul (h.ni.comp
      ((cn.comp NearlyInternalOn.id.fst fun _ h => h.1).prod k.post.ni)
      (fun _ hx => ⟨cm hx.1, mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (k.loc _ hx.1 hx.2) (by trop []))⟩))
  · intro t ht hw
    have hn : x (c t) ∈ nook := (k.loc _ ht).image_subset hw
    change ‖(z - a) • x.d (c t) - (z - a) • w (c t) (x (c t))‖ ≤ _
    rw [← smul_sub]
    trop [k.short, h.err _ (cm ht) hn]
  · rintro y ⟨hy, e₀, e₁⟩
    exact ⟨y, hy.weaken gain, e₀.trans left, e₁.trans right⟩

theorem keep (k : Core a z v w R) (h : Follows w S x) (hs : Icc a z ⊆ S)
    {L A} (hm : Motor v L A)
    {P Q : AsymptoticVector3 → Prop}
    (hq : ∀ {u}, Q u → ‖u‖ ≤ wi 0.82)
    (hk : ∀ {y : CCurve AsymptoticVector3}, y.Tracks I noise v → Q (y 1) → P (y 0))
    (hz : Q (x z)) :
    P (x a) := by
  obtain ⟨y, hy, e₀, e₁⟩ := k.pull h hs hm.reg.ni (r := wi 0.5)
    (by trop []) (show wi 0.5 < wi 0.4 by trop []) Subset.rfl
    (fun _ _ hu => by rw [sub_zero]; exact (hm.supp hu).2)
    (by rw [sub_zero]; exact (hq hz).trans (by trop []))
  rw [← e₀]
  exact hk hy (by rw [e₁]; exact hz)

/-- For a static ideal (shearing window or dwell), we only
need a tiny ball about the end position. -/
theorem keep_static (k : Clip a z 0 w U nook R)
    (h : Follows w S x) (hs : Icc a z ⊆ S)
    (hU : closedBall (x z) (e 194.5)⁻¹ ⊆ U)
    (hz : retained (x z)) :
    retained (x a) := by
  obtain ⟨y, hy, e₀, e₁⟩ := k.pull h hs (NearlyInternalOn.const 0) le_rfl
    (by trop []) hU (fun _ _ hu => (hu rfl).elim)
    (by rw [sub_self, norm_zero]; trop [])
  rw [← e₀]
  exact compact (fun hu => (hu rfl).elim) hy (by rw [e₁]; exact hz)

end Clip

namespace Show

variable [Capacity] (j : Show)

theorem strip_pre (h : Follows (stream j.u) preTime x)
    (hend : retained (x tTurn)) :
    retained (x tLoad) := by
  have h₁ := load_lt_approach.le
  have h₂ := approach_lt_dwell.le
  have h₃ := dwell_lt_turn.le
  have dwell : retained (x tDwell) := by
    refine j.pause.keep_static h (Icc_subset_Icc (h₁.trans h₂) le_rfl) ?_ hend
    intro y hy
    exact mem_closedBall_zero_iff.mpr (by trop [hend.retained_norm, mem_closedBall.mp hy])
  have approach : retained (x tApproach) :=
    j.reel.approach.keep h (Icc_subset_Icc h₁ h₃) j.correct.approach.motor
      IsStrip.retained_norm (compact j.correct.approach.supp) dwell
  exact j.reel.load.keep h (Icc_subset_Icc le_rfl (h₂.trans h₃)) j.correct.load.motor
    IsStrip.retained_norm (compact j.correct.load.supp) approach

variable {B : ReturnData}

theorem strip_sw (hl : l.Good) (succ : Align.Success l B j.placing j.entry)
    (h : Follows (stream j.u + j.b) swTime x) (hend : x tBack ∈ l.patch) :
    retained (x tTurn) := by
  have h₁ := shearShort.lt.le
  have h₂ := depart_lt_pack.le
  have h₃ := pack_lt_place.le
  have h₄ := place_lt_back.le

  obtain ⟨c, hc⟩ := succ.restrains
  have place : thin (x tPlace) :=
    j.reel.place.keep h (Icc_subset_Icc ((h₁.trans h₂).trans h₃) le_rfl)
      j.placingMotor (Q := fun y => y ∈ l.patch)
      (fun h => (hl.patch_norm h).trans (by trop [])) (placement hl hc) hend
  have pack : thin (x tPack) :=
    j.reel.pack.keep h (Icc_subset_Icc (h₁.trans h₂) h₄) j.correct.pack.motor
      IsStrip.thin_norm (narrow j.correct.pack.supp j.correct.pack_thin) place
  have depart : thin (x tDepart) :=
    j.reel.depart.keep h (Icc_subset_Icc h₁ (h₃.trans h₄)) j.correct.depart.motor
      IsStrip.thin_norm
      (departure j.correct.depart.supp j.correct.depart_noncompression) pack
  -- Have made it back to the end of reset, still thin:
  -- can now fit in the tube.
  refine j.scan.keep_static h (Icc_subset_Icc le_rfl ((h₂.trans h₃).trans h₄)) ?_
    depart.retained_of_thin
  intro y hy
  have hy' : thin y := depart.shift (by trop []) (by
    rw [norm_sub_rev, ← dist_eq_norm_sub]; exact hy)
  exact ⟨hy'.thin_norm.trans (by trop []), by trop [hy'.last]⟩

/-! ## Conclude protection -/

public theorem protect [HarmCol] (hl : l.Good) (h : Align.Success l B j.placing j.entry) :
    Protect j.u l j.b where
  arrival := by
    have hm : MapsTo id reserve plusBall := by
      intro x hx
      rw [id_eq, plusBall, mem_closedBall_zero_iff, reserve_norm hx]
      trop []
    have a := station_reserve.holds j.reel.enter hm (fun x hx t ht => h.clears t ht x hx)
    have b := station_reserve.stays j.reel.unpack hm j.correct.unpack
    obtain ⟨p, hp, -⟩ := a.join b
    refine ⟨_, j.inbound hp charge280, fun x hx => ?_⟩
    simp only [slot, zero_add, p.start hx, p.finish hx, id_eq, and_self]
  send := by
    obtain ⟨p, hp⟩ := j.until_placement hl
    obtain ⟨_, r, h₀, h₁⟩ := h.target
    let q := drive r h₀ h₁
    have hq : q.Cost (fee 274) := r.jet
    let f := p.join ((j.reel.place.play q).sw watch.turn_place.le)
    have hf : f.Cost (fee 279) := by
      apply hp.join
      exact j.reel.place.play_cost hq (by trop []) (by trop [])
    exact ⟨_, j.outbound hf charge280, fun _ hx =>
      ⟨congrArg ofSide (f.start hx), congrArg ofSide (f.finish hx)⟩⟩
  strip_pre y hx hp := j.strip_pre (x := localize y) (follows_localize hx hp
    (sound_pre j.active).ni (fun t y => by rw [stream, smul_inv_smul₀ rSide_ne]))
  strip_sw y hx hs := j.strip_sw (x := localize y) hl h (follows_localize hx hs
    (sound_sw j.active j.breeze).ni (blown_ofSide _ _))

end Show
end Assembly
end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
