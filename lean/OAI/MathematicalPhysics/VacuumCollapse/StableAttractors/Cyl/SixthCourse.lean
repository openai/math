module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonRegion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleTransfer
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment

/-!
# Geometry through Course

Accepts inputs tailored to pre-Stow continuations. At this point
there is still good weak ray comparison on the exterior, handled by
the general transfer results. Main new issue: interior comparison
is very low order near beams. Frequency bounds from ray optics on
a working region are extended to whole cylinder using an exit hat.
We then construct the marked ray in a narrow tube where high order
comparison is available.

Proof of marking:
* Exhibit a scaled approximate trajectory whose defect is little-o
  of the tube radius (`Spot`, an input here).
* If we start with little-o error in direction space, we stay in
  the tube on bounded backward steps by elementary ODE stability.
* On such steps, linearized ray maps converge to those at a fixed
  marked ray, and thus are contractive (for long finite durations).
* So on a suitable smaller radius (overspill), we propagate a
  contraction to arbitrarily long steps, giving a periodic point
  (the solution period need not have a finite limit).
* Both forward and backward derivative bounds and the redshift rate
  follow by transfer from finite windows along this trajectory.

Finally we combine these parts, including curvature and visibility
tests based on earlier transfer results. Key outs:
`ExitHat.freq`, `Spot.trace`, `StationGeo.course`; applied in `Stowed`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open Set Ray

open scoped Accelerate FastAdditive
open _root_.Filter Topology Tether
open Real (exp log)

/-! ### Hat height and frequency -/

/-- Outside the working tube W, a periodic temporal height;
the annulus is transient. -/
def ExitHat (g : GField) (L : ℝ) (W : Set (X 4)) : Prop :=
  ∃ f : X 4 → ℝ, Periodic f L ∧ Continuous f ∧
    ∀ x ∈ tube 1, (f x ≤ 0 → x ∈ W) ∧
      (0 ≤ f x → CAt 1 f x ∧ IsTime (g x) dtCov (fun i => pd i f x))

section

variable {g : GField} {L : ℝ} {z : Phase 3} {a : ℝ}

theorem height_compact {S : Set ℝ}
    (lim : ∀ x : ℋ ℝ, Ev (x ∈ S) → ∃ t ∈ S, Cv x t) : IsCompact S := by
  refine isCompact_iff_isSeqCompact.mpr fun u m => ?_
  obtain ⟨n, h, hn⟩ := exists_follows (l := atTop) (Eventually.of_forall m).frequently
  obtain ⟨t, mt, ht⟩ := lim (u n) hn
  exact ⟨t, mt, MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.mpr
    fun _ l => h.frequently (ht.ev l).frequently)⟩

theorem Trapped.start (tr : Trapped g a z) : event a z ∈ tube 1 :=
  (tr.2 a).start

theorem Trapped.shift (tr : Trapped g a z) (b) : Trapped g b (dflow g a b z) :=
  ⟨(tr.2 b).1.freq_dflow, fun c => (seg_dir ((tr.2 b).change (tr.2 c))).2⟩

theorem Trapped.max {f : X 4 → ℝ} (per : Periodic g L) (pos : 0 < L)
    (good : GoodSide 2 .inner g) (pf : Periodic f L) (cont : Continuous f)
    (tr : Trapped g a z) :
    ∃ b v, Trapped g b v ∧ ∀ c w, Trapped g c w → f (event c w) ≤ f (event b v) := by
  let S := {u | ∃ c w, Trapped g c w ∧ f (event c w) = u}
  have lim (u : ℋ ℝ) (m : Ev (u ∈ S)) : ∃ t ∈ S, Cv u t := by
    obtain ⟨c, m⟩ := Ev.exists_iff.mp m
    obtain ⟨w, m⟩ := Ev.exists_iff.mp m
    obtain ⟨k, b, hb⟩ := exists_cv_mod c pos
    obtain ⟨v, ok, hv⟩ := (per.ray good k).trapped hb (z := w)
      (fun _ => m.mono fun h => ⟨h.1.1, h.1.2 _⟩)
    refine ⟨_, ⟨_, _, ok, rfl⟩, ?_⟩
    have he : Cv (event (c-k*L) w) (event b v) := hb.xcons hv.fst_nhds
    refine (he.post cont.continuousAt).congr_ev (m.mono fun h => ?_)
    exact ((pf.int_mul k).neg.cons c _).trans h.2
  obtain ⟨_, ⟨b, v, t, rfl⟩, top⟩ := (height_compact lim).exists_isGreatest ⟨_, _, _, tr, rfl⟩
  exact ⟨_, _, t, fun _ _ h => top ⟨_, _, h, rfl⟩⟩

variable {W : Set (X 4)}

/-- The exit hat cannot have positive height on a trapped trajectory:
at the maximum (on the trapped set modulo periods) the derivative along that
trajectory must vanish, contradicting temporality. Thus trapped rays stay in W. -/
theorem Trapped.hat (per : Periodic g L) (pos : 0 < L)
    (good : GoodSide 2 .inner g) (hat : ExitHat g L W) (tr : Trapped g a z) :
    event a z ∈ W := by
  obtain ⟨f, pf, cont, use⟩ := hat
  obtain ⟨b, v, t, top⟩ := tr.max per pos good pf cont
  refine (use _ tr.start).1 ((top _ _ tr).trans ?_)
  by_contra! bad
  let p := point g b v
  have f₀ := (t.2 b).1
  have e : p b = event b v := congrArg (event b) flow_self
  rw [← e] at bad top
  obtain ⟨d, h⟩ := (use _ (t.2 b).mem).2 bad.le
  have mx : IsLocalMax (f ∘ p) b :=
    Eventually.of_forall fun c => top c (dflow g b c v) (t.shift c)
  let w := event 1 (rhs g 0 b (flow g 0 b b v))
  have hw : w ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have vz : fderiv ℝ f (p b) w = 0 := mx.hasDerivAt_eq_zero
    (d.diff1.hasFDerivAt.comp_hasDerivAt _ (point_deriv f₀))
  have o : Oriented (g (p b)) dtCov := f₀.good.metric.eventually_temporal.self_of_nhds
  have hv := (o.oriented h).dot_pos ((o.future_iff h).mp (f₀.good.future_base le_rfl)) hw
  apply hv.ne'
  rw [fderiv_eq_sum] at vz
  rw [dotProduct_comm]
  exact vz

theorem Trapped.in_hat (per : Periodic g L) (pos : 0 < L)
    (good : GoodSide 2 .inner g) (hat : ExitHat g L W) (tr : Trapped g a z) (b) :
    Segment g a b z W :=
  ⟨(tr.2 b).1, fun c _ => show event c (dflow g a c z) ∈ W from (tr.shift c).hat per pos good hat⟩

/-- Bounds for frequency over some step within W imply strict rates
throughout the tube, by the trapped-ray criterion (`Rate`) and the hat. -/
theorem ExitHat.freq {lo hi : ℝ} (per : Periodic g L) (pos : 0 < L)
    (good : GoodSide 2 .inner g) (hat : ExitHat g L W)
    {T : ℝ} (posT : 0 < T)
    (step : ∀ a z, Segment g a (a+T) z W →
      log (factor g a (a+T) z) ∈ Ioo (lo*T) (hi*T)) :
    Freq g (tube 1) lo hi := by
  apply freq_of_trapped pos per good
  intro a z tr
  refine ⟨a+T, lt_add_of_pos_right _ posT, ?_⟩
  simpa only [add_sub_cancel_left] using step a z (tr.in_hat per pos good hat _)

end

/-! ### Stability on shrinking tubes -/

/-- Elementary ODE fence. Want ≤ εr at b, tracking backwards from a,
with a Lipschitz estimate (plus error) only in radius r. Compare in reversed
time against B, an exponential fence up to εr, with initial error and forcing
scale both chosen below the minimum of B. Then at a contact the derivative
is smaller than that of the fence. -/
theorem fence {a b N C r ε : ℝ} {F F' : ℝ → Phase 3}
    (ba : b ≤ a) (len : N ≤ b-a) (cp : 0 ≤ C) (rp : 0 < r)
    (ep : 0 < ε) (es : ε ≤ 1)
    (der : ∀ t ∈ Icc b a, HasDerivAt F (F' t) t)
    (init : ‖F a‖ ≤ exp ((C+1)*N) * ε * r)
    (est : ∀ t ∈ Icc b a, ‖F t‖ ≤ r →
      ‖F' t‖ < C * ‖F t‖ + exp ((C+1)*N) * ε * r) :
    ‖F b‖ ≤ ε*r := by
  have cp' := add_nonneg cp zero_le_one
  let B := fun t => exp ((C+1)*(t- -b)) * ε * r
  have d (t) (h : t ∈ Icc (-a) (-b)) :
      HasDerivAt (fun s => F (-s)) (-(F' (-t))) t := by
    simpa using! (der _ ⟨le_neg.mp h.2, neg_le.mp h.1⟩).scomp t (hasDerivAt_neg t)
  have lb (t) (ht : -a ≤ t) : exp ((C+1)*N) * ε * r ≤ B t := by
    have h := len.trans ((neg_sub_neg a b) ▸ sub_le_sub_right ht (-b))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h cp')) ep.le) rp.le
  suffices h : ‖F (- -b)‖ ≤ B (-b) by simpa [B] using h
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ (B' := fun t => (C+1)*B t) ?_ ?_ (right_mem_Icc.mpr (neg_le_neg ba))
  · simpa only [neg_neg] using init.trans (lb _ le_rfl)
  · intro t
    simpa only [B, mul_assoc] using ((exponent_der (C+1) (-b) t).mul_const ε).mul_const r
  · intro t ht he
    have ex := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos cp' (sub_nonpos.mpr ht.2.le))
    have br : B t ≤ r := mul_le_of_le_one_left rp.le ((mul_le_of_le_one_left ep.le ex).trans es)
    rw [norm_neg, add_mul, one_mul, ← he]
    exact (est _ ⟨le_neg.mp ht.2.le, neg_le.mp ht.1⟩ (he.le.trans br)).trans_le
      (add_le_add le_rfl ((lb t ht.1).trans he.ge))

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem tight_cv {r : ℋ ℝ} {x y : ℋ E} {z : E}
    (hr : Cv r 0) (h : Ev (dist x y ≤ r)) (hy : Cv y z) : Cv x z :=
  hy.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun d => (dist_comm y x).trans_le d) hr)

omit [NormedSpace ℝ E] in
theorem Tether.Tighter.one {r : ℋ ℝ} {x y : ℋ E} (h : Tighter r x y) :
    Ev (dist x y ≤ r) := by simpa only [one_mul] using h 1 zero_lt_one

theorem Tether.Tighter.map {r : ℋ ℝ} {x y : ℋ E} {z : E} {f : E → F}
    (h : Tighter r x y) (hr : Cv r 0) (hy : Cv y z) (hf : CAt ⊤ f z) :
    Tighter r (f x) (f y) := by
  obtain ⟨K, S, m, d⟩ := ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (hf.lower le_top)
  intro ε ep
  have hx := tight_cv hr h.one hy
  have kp : (0 : ℝ) < K+1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  evt [hx.ev m, hy.ev m, h (ε/(K+1)) (div_pos ep kp)] with ha hb hc
  exact (d.dist_le_mul x ha y hb).trans
    ((mul_le_mul (le_add_of_nonneg_right zero_le_one) hc dist_nonneg kp.le).trans
      (by rw [← mul_assoc, mul_div_cancel₀ _ kp.ne']))

end

def Clear (z : Phase 3) := z.2 ≠ 0 ∧ rad (event 0 z) ∈ Ioo 0.2 0.3

/-- Focus on the nominal marked ray at a shrinking spatial resolution r,
on which the scaled trajectory z is highly accurate (defect o(r)).

As seen at standard scales in any window modulo Δ, z is close to
the fixed mark m (for the limiting metric). And throughout the shrinking
tube of radius r, we have high order comparison of metrics with that limit.
This substitutes for derivative control throughout the cylinder.

In the application z comes from an exact ray of the moving reference metric. -/
structure Spot (g : ℋ GField) (L : ℋ ℝ)
    (g₀ : GField) (Δ : ℝ) (m : Mark) (z : ℋ (ℝ → Phase 3)) (r : ℋ ℝ) : Prop where
  pos : Ev (0 < r)
  small : Cv r 0
  periodic : Ev (Function.Periodic z L)
  diff : Ev (Differentiable ℝ z)
  defect (t : ℋ ℝ) :
    Tighter r (deriv z t) (drive g m.v.κ t (z t))
  near (k : ℋ ℤ) {t : ℋ ℝ} {t₀} : Cv (t - k*Δ) t₀ → Cv (z t) (m.z t₀)
  jet (k : ℋ ℤ) {t : ℋ ℝ} {t₀} (y : ℋ (X 3)) :
    Cv (t - k*Δ) t₀ → Ev (dist y (z t).1 ≤ r) →
    CvJet 11 g (X.cons t y) g₀ (m.x t₀)
  dom : MarkDomain g₀ Δ
  mark : IsMark g₀ Δ m
  good : Ev (GoodSide 2 .inner g)
  per : Ev (Periodic g L)

variable {g : ℋ GField} {L : ℋ ℝ} {g₀ : GField} {Δ : ℝ} {m : Mark}
  {z : ℋ (ℝ → Phase 3)} {r : ℋ ℝ} (h : Spot g L g₀ Δ m z r)
  {a b : ℋ ℝ} {k : ℋ ℤ} {a₀ b₀ : ℝ} {y : ℋ (Phase 3)}

theorem Clear.flows {x : Phase 3} (hx : Clear x)
    {g : GField} (good : GoodSide 2 .inner g) {a b} (ba : b ≤ a) :
    Flows g 0 a b x :=
  (good.segment le_rfl hx.1 (hx.2.2.le.trans (by norm_num)) (by
    change 0 ≤ -1*_
    rw [neg_one_mul, neg_sub]
    exact sub_nonneg.mpr ba)).1

theorem Clear.ev {x : Phase 3} (hx : Clear x) (hy : Cv y x) : Ev (Clear y) := by
  have e : Cv (event 0 y) (event 0 x) := tendsto_const_nhds.xcons hy.fst_nhds
  have d := e.post continuous_rad.continuousAt
  exact Ev.and (hy.snd_nhds.eventually (eventually_ne_nhds hx.1)) (d.ev (isOpen_Ioo.mem_nhds hx.2))

include h

theorem Spot.clear (t) : Clear (m.z t) :=
  ⟨h.mark.ne t, h.mark.clearance t⟩

def base (z : ℝ → Phase 3) (t) := dir (z t)

theorem Spot.base_near (ha : Cv (a-k*Δ) a₀) :
    Cv (base z a) (dir (m.ray a₀)) := by
  rw [Mark.ray, dir_dil (Real.exp_pos _)]
  exact (dir_reg (h.mark.ne _)).continuousAt.tendsto.comp (h.near k ha)

theorem Spot.ray_clear (t) : Clear (dir (m.ray t)) := by
  rw [Mark.ray, dir_dil (Real.exp_pos _)]
  exact ⟨dir_ne (h.mark.ne _), (h.clear t).2⟩

/-- Spatial Lipschitz constant for the scaled equation in radius r,
uniform even as r shrinks, via first derivative convergence. -/
theorem Spot.drive_bd : ∃ C ≥ 1, Ev (∀ t y, dist y (z t) ≤ r →
    DifferentiableAt ℝ (drive g m.v.κ t) y ∧
      ‖fderiv ℝ (drive g m.v.κ t) y‖ ≤ C) := by
  refine underspill 1 fun C l => Ev.forall_iff.mpr fun t => Ev.forall_imp.mpr fun y d => ?_
  obtain ⟨k, u, ht⟩ := exists_cv_mod t h.dom.pos
  have cv := tight_cv h.small d (h.near k ht)
  have good : Ev (Ray.Good g 0 t y) := by
    evt [(h.clear _).ev cv, h.good] with clear hg
    exact (clear.flows hg le_rfl).start
  have jet := cvJet_rhs (k := 1) good ((h.mark.scaled h.dom).good u) cv.snd_nhds
    ((h.jet k y.1 ht (d.mono fun hd => (le_max_left ..).trans hd)).lower (by decide))
    (CvJet.const cv_const)
  let D := m.v.κ • radialMap
  have j : CvJet 1 (drive g m.v.κ t) y (drive g₀ m.v.κ u) (m.z u) := by
    simp only [show ∀ g t, drive g m.v.κ t = fun y => rhs g 0 t y + D y
      from fun _ _ => funext fun _ => drive_eq_rhs ..]
    exact jet.right.add (CvJet.fixed D.contDiff.contDiffAt cv)
  evt [j.uc.diff le_rfl, cv_lt_top (j.fderiv_cv le_rfl).norm l] with d bd
  exact ⟨d, bd.le⟩

theorem Spot.follow {v : ℋ (ℝ → Phase 3)} {d₀ : ℝ} (len : Cv (b-a) d₀)
    (ba : Ev (b ≤ a))
    (sol : Ev (∀ t ∈ Icc b a, HasDerivAt v (drive g m.v.κ t (v t)) t))
    (init : Tighter r (v a) (z a)) : Tighter r (v b) (z b) := by
  obtain ⟨C, p, bd⟩ := h.drive_bd
  intro ε ep
  let η := exp ((C+1)*(d₀-1)) * min ε 1
  have pe : 0 < η := mul_pos (Real.exp_pos _) (lt_min ep zero_lt_one)
  have err : Ev (∀ t, dist (deriv z t) (drive g m.v.κ t (z t)) ≤ η/2*r) :=
    Ev.forall_iff.mpr fun t => h.defect t _ (half_pos pe)
  evt [ba, cv_gt len (sub_lt_self _ zero_lt_one), sol, h.diff, init η pe, err, h.pos, bd]
    with ba hb sol dz init err rp bd
  rw [dist_eq_norm] at init ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_right (min_le_left ε 1) rp.le)
  refine fence (F := v-z) ba hb.le (zero_le_one.trans p) rp (lt_min ep zero_lt_one) (min_le_right ..)
    (fun t ht => (sol t ht).sub (dz t).hasDerivAt) init ?_
  intro t _ close
  refine (norm_sub_le_norm_sub_add_norm_sub _ (drive g m.v.κ t (z t)) _).trans_lt
    (add_lt_add_of_le_of_lt ?_ ?_)
  · exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
      (fun y d => (bd t y d).1) (fun y d => (bd t y d).2)
      (Metric.mem_closedBall_self rp.le)
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact close))
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact (err t).trans_lt (mul_lt_mul_of_pos_right (half_lt_self pe) rp)

theorem Spot.clear_ev (tight : Ev (dist y (base z a) ≤ r)) : Ev (Clear y) := by
  obtain ⟨k, x, hx⟩ := exists_cv_mod a h.dom.pos
  exact (h.ray_clear x).ev (tight_cv h.small tight (h.base_near hx))

/-- Bounded backward steps in direction space track the nominal ray to o(r)
if starting that close. To compare to z we lift to a scaled trajectory v
with the correct dilation at a, apply `follow` (ODE fence) and normalize again. -/
theorem Spot.follow_dir (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀)
    (ba : Ev (b ≤ a)) (tight : Tighter r y (base z a)) :
    Tighter r (dflow g a b y) (base z b) := by
  have len : Cv (b-a) (b₀-a₀) := by simpa only [sub_sub_sub_cancel_right] using hb.sub ha
  let s : ℋ ℝ := freq (z a)
  have cs : Cv s (freq (m.z a₀)) :=
    (freq_reg (h.mark.ne a₀)).continuousAt.tendsto.comp (h.near k ha)
  have sp := cv_gt cs (freq_pos.mpr (h.mark.ne _))
  let v : ℋ (ℝ → Phase 3) := fun t => dil (exp (m.v.κ*(t-a))*s) (flow g 0 a t y)
  have init : Tighter r (v a) (z a) := by
    have t : Tighter r (s, y) (s, base z a) := fun ε ep =>
      (tight ε ep).mono fun d => by simpa [Prod.dist_eq] using d
    have d := t.map h.small (cs.prodMk_nhds (h.base_near ha)) (dil_reg _ _)
    simpa only [v, s, sub_self, mul_zero, Real.exp_zero, one_mul, flow_self,
      Function.uncurry_apply_pair, base, dil_dir] using d
  have out := h.follow len ba (by
    evt [sp, h.clear_ev tight.one, h.good] with p hy good
    intro t ht
    exact dil_rhs_der (b := fun t => exp (m.v.κ*(t-a))*s)
      (hy.flows good ht.2).hasDerivAt
      (by simpa only [mul_assoc] using (exponent_der m.v.κ a t).mul_const s)
      (mul_pos (Real.exp_pos _) p)) init
  have step := out.map h.small (h.near k hb) (dir_reg (h.mark.ne b₀))
  intro ε ep
  evt [sp, step ε ep] with p d
  dsimp only [v] at d
  rwa [dir_dil (mul_pos (Real.exp_pos _) p)] at d

/-! ### Freezing derivatives along rays -/

/-- If the ray stays near base on a bounded window, then comparison
of jets along it (`jet_segment`) yields convergence of expansion (direction
derivative norm) and frequency multiplier. Applied both in obtaining the
marked orbit (backwards) and for estimating the orbit (either way). -/
theorem Spot.freeze_flow (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀)
    (hy : Tighter r y (base z a)) (hf : Ev (Flows g 0 a b y))
    (path : ∀ u : ℋ ℝ, Ev (u ∈ uIcc a b) → ∀ v, Cv (u-k*Δ) v →
      Ev (dist (dflow g a u y) (base z u) ≤ r)) :
    Cv ‖fderiv ℝ (dflow g a b) y‖ (expansion g₀ m.orbit a₀ b₀) ∧
    Cv (factor g a b y) (factor g₀ a₀ b₀ (dir (m.ray a₀))) := by
  obtain ⟨-, -, dd, df⟩ := jet_segment (g₀ := g₀) (k := 1) hf ha hb
    (tight_cv h.small hy.one (h.base_near ha)) (h.ray_clear _).1 (by
      intro u mu v cv x
      have d := path u mu v cv
      have cd := tight_cv h.small d (h.base_near cv)
      exact ⟨(m.z v).1, (h.clear v).2.2.le.trans (by norm_num), cd.fst_nhds,
        ((h.mark.scaled h.dom).good v).metric,
        (h.jet k x cv (d.mono fun h => (le_max_left ..).trans h)).lower (by decide)⟩)
  exact ⟨(dd.right.right.fderiv_cv le_rfl).norm, df.val⟩

omit h

/-! ### Trapping the marked orbit -/

/-- Actual orbit tracking the nominal marked ray in direction space. -/
structure Traces (g : ℋ GField) (L : ℋ ℝ) (z : ℋ (ℝ → Phase 3))
    (r : ℋ ℝ) (N : ℋ Orbit) : Prop where
  orbit : Ev (IsOrbit g L N)
  tight (t : ℋ ℝ) : Tighter r (dir (N.p t)) (base z t)

include h

/-- The nominal marked ray passes the local tests for long-period tracking
(`Tether`): backwards, steps of finite duration are controlled; sufficiently
long ones are even contractive, by comparison of expansion with the fixed mark. -/
theorem Spot.guide : Guide .inner (directions g) (base z) r := by
  obtain ⟨u, hu, neg⟩ := exists_between (neg_lt_zero.mpr h.mark.ordered.pos)
  obtain ⟨B, dec⟩ := h.mark.backward h.dom hu
  obtain ⟨D, late⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    (eventually_small_exp neg B (by norm_num : (0 : ℝ) < 0.5)))
  refine ⟨h.pos, .all (regular_directions _), fun t => ?_⟩
  obtain ⟨k, x, hx⟩ := exists_cv_mod t h.dom.pos
  refine ⟨_, ⟨x, hx⟩, D, ?_⟩
  simp only [Side.sign, neg_one_mul, neg_sub, sub_nonneg]
  intro a b v w ha hb ba
  constructor
  · exact h.follow_dir ha hb ba (fun ε ep =>
      h.pos.mono fun p => by rw [dist_self]; exact (mul_pos ep p).le)
  · intro y hy
    have f : Ev (Flows g 0 a b y) := by
      evt [ba, h.clear_ev hy.one, h.good] with ord clear good
      exact clear.flows good ord
    have cv := h.freeze_flow ha hb hy f (by
      intro s ms x hx
      refine (h.follow_dir ha hx ?_ hy).one
      evt [ba, ms]
      rw [uIcc_of_ge ba] at ms
      exact ms.2)
    refine ⟨f, _, cv.1, fun long => ?_⟩
    obtain ⟨le, lt⟩ := late _ long
    exact (dec _ _ (sub_nonneg.mp le)).trans_lt lt

theorem Spot.trace (lp : Ev (0 < L)) :
    ∃ N : ℋ Orbit, Traces g L z r N := by
  obtain ⟨x, traj, near⟩ := h.guide.track (L := L) (by
    evt [lp, h.periodic, h.per] with lp p per
    exact ⟨lp, by intro t; unfold base; rw [p], per.dflow⟩)
  have ex : Ev (∃ N, IsOrbit g L N ∧ ∀ t, dir (N.p t) = x t) := by
    evt [lp, h.per, traj] with lp per traj
    exact orbit_of_direction lp per traj.1 traj.2
  let : Nonempty Orbit := ⟨m.orbit⟩
  obtain ⟨N, n⟩ := Ev.exists_iff.mp ex
  refine ⟨N, n.mono And.left, fun t ε ep => ?_⟩
  evt [n, near t ε ep] with nt d
  rwa [nt.2]

omit h

/-! ### Repulsion rates -/

variable {N : ℋ Orbit} (tr : Traces g L z r N)
include h tr

theorem Spot.freeze (ha : Cv (a-k*Δ) a₀) (hb : Cv (b-k*Δ) b₀) :
    Cv (expansion g N a b) (expansion g₀ m.orbit a₀ b₀) ∧
    Cv (factor g a b (dir (N.p a))) (factor g₀ a₀ b₀ (dir (m.ray a₀))) := by
  refine h.freeze_flow ha hb (tr.tight a) (tr.orbit.mono fun n => (n.flows a b).to_dir) ?_
  intro u _ _ _
  evt [tr.orbit, (tr.tight u).one] with n d
  rwa [n.dflow]

/-- Repulsion by applying both expansion bounds from `MarkAPI`
(the common finite-window criterion). -/
theorem Spot.repels (small : m.v.κ < 0.001) {c : ℋ ℝ} (cc : Cv c 1) :
    Ev (Repels g L c N) := by
  obtain ⟨u, hu, neg⟩ := exists_between (neg_lt_zero.mpr h.mark.ordered.pos)
  have gr := h.mark.growth h.dom tr.orbit (fun ha hb => (h.freeze tr ha hb).1)
  obtain ⟨B, back⟩ := gr.1 hu
  obtain ⟨F, fwd⟩ := gr.2 small
  have lt : Ev (0.001 < 0.01 * c) := cv_gt (cc.const_mul 0.01) (by norm_num)
  have clear : Ev (∀ t, Clear (dir (N.p t))) :=
    Ev.forall_iff.mpr fun t => h.clear_ev (tr.tight t).one
  evt [tr.orbit, back, fwd, lt, clear] with o back fwd lt clear
  exact ⟨o, fun t => (clear t).2, ⟨u, neg, B, back⟩, ⟨0.001, lt, F, fwd⟩⟩

/-- Redshift approaches that of the fixed mark, by averaging over tiles. -/
theorem Spot.rate (tile : Ev (Tiled L Δ)) : Cv N.κ m.v.κ := by
  apply tiled_rate tile h.dom.pos tr.orbit
  intro k
  have n := h.mark.orbit h.dom
  have eq : red g₀ m.orbit 0 (0+Δ) = m.v.κ * Δ := n.red_period 0
  rw [← eq]
  have c : Cv (k*Δ-k*Δ) 0 := by simp only [sub_self]; exact cv_const
  have d : Cv (k*Δ+Δ-k*Δ) (0+Δ) := by simp
  exact (((h.freeze tr c d).2).log (n.flows _ _).to_dir.factor_pos.ne').neg

theorem Spot.jet_trace (ha : Cv (a-k*Δ) a₀) :
    Looks (N.x a) (k*Δ) (m.x a₀) ∧ CvJet 11 g (N.x a) g₀ (m.x a₀) := by
  have d := (tr.tight a).one
  have c := tight_cv h.small d (h.base_near ha)
  exact ⟨looks_cons ha c.fst_nhds, h.jet k (N.p a).1 ha (d.mono fun e => (le_max_left ..).trans e)⟩

omit h tr

/-! ### Putting Course together -/

/-- High comparison at positions dense (in the limit) inside a horizon,
to preserve a curvature test. -/
def DenseTwo (g : ℋ GField) (g₀ : GField) (h : Horizon) : Prop :=
  {x | gap h x < 0} ⊆ closure {x₀ | ∃ x : ℋ (X 4), Cv x x₀ ∧ CvJet 2 g x g₀ x₀}

theorem course_rate {x c : ℋ ℝ} {κ δ : ℝ} (pos : 0 < κ) (tol : 0 < δ)
    (cc : Cv c 1) (cx : Cv x κ) :
    Ev (x/c ∈ Ioo (max (κ-δ) (0.95*κ)) (min (κ+δ) (1.05*κ))) := by
  apply Cv.ev (cx.div cc one_ne_zero)
  rw [div_one]
  exact isOpen_Ioo.mem_nhds
    ⟨max_lt (sub_lt_self _ tol) (mul_lt_of_lt_one_left pos (by norm_num)),
     lt_min (lt_add_of_pos_right _ tol) (lt_mul_of_one_lt_left pos (by norm_num))⟩

/-- Establish Course geometry for a continued pair.

The metric (not the physical metric) is compared to the station
uniformly in value after time translations by multiples of Δ.
For rays, on the interior we take separate frequency and nominal
marked-orbit inputs; on the exterior we use the general weak ray
comparison (via `Echoes`). That input also supplies control on the
exterior horizon.
Quantitative control of its position relative to a moving
reference horizon (as opposed to this fixed station) is a
separate estimate used at the handoff.
-/
theorem StationGeo.course {M : ℕ} {α κ δ : ℝ}
    {g₀ : Pair} {h₀ : Side → Horizon} (st : StationGeo M α Δ g₀ h₀ m)
    (rate : m.v.κ = κ) (tol : 0 < δ)
    {g : ℋ Pair} {c : ℋ ℝ} {l : ℋ LogField} {h : ℋ Horizon}
    (clock : Cv c 1)
    (tb : TestsBase g l g₀)
    (dense : DenseTwo (g .inner) (g₀ .inner) (h₀ .inner))
    (cmp : ∀ k : ℋ ℤ, Values (g .inner) (k*Δ) (g₀ .inner))
    (freq : Ev (Freq (g .inner) (tube 1)
      (-(1.05 * κ) * c) (-(max (κ - δ) (0.95 * κ)) * c)))
    (spot : Spot (g .inner) L (g₀ .inner) Δ m z r)
    (trace : Traces (g .inner) L z r N)
    (e : Echoes M .outer (g .outer) L h (g₀ .outer) Δ (h₀ .outer)) :
    Ev (LocalGeo ⟨L, c, l, g, h⟩ N M κ δ) := by
  subst κ
  have mark := spot.repels trace st.rates.small clock
  have window := course_rate st.rates.pos tol clock (spot.rate trace e.tile)
  have tests : Ev (Tests g (phys l g .inner) N.x h) := by
    have inside t := (st.horizon .inner).rad_lt (st.mark_gap t).le
    obtain ⟨cut, reaches⟩ := e.path (x := N.x) cmp (fun _ => st.reach.cut _ (st.mark_gap _))
      st.reach.some inside (fun c => (spot.jet_trace trace c).1)
    have slice := tb.slice (st.horizon _) st.broadcast dense
      (fun l m => cmp 0 (by simpa using l) m) (fun x => rad x < 1)
      (fun cx inside => cv_lt (continuous_rad.continuousAt.tendsto.comp cx)
        ((st.horizon _).rad_lt inside.le))
    have jets (t : ℝ) := spot.jet_trace (a := t) (k := 0) (a₀ := t) trace (by simp)
    simp only [Int.cast_zero, zero_mul, looks_zero] at jets
    have signs := tb.signs (z := N.x) st.signs inside (fun t => (jets t).1) (fun t => (jets t).2)
    evt [signs, cut, reaches, slice] with i j k s
    exact ⟨i, j, k, s⟩
  have cgood : Ev (c ∈ Ioo 0.99 1.01) := clock.ev (isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  have mul (x : ℝ) : Cv (x*c) x := by simpa using clock.const_mul x
  have outer := e.freq (mul _) (mul _) st.extFreq
  have growth := e.growth ((mul _).div_const _) st.extGrowth
  evt [e.basin, cgood, mark, window, outer, growth, tests, freq]
    with b clock mark rate outer growth tests freq
  exact ⟨clock, mark, rate, freq, outer, b.hor, growth, b.attracts, b.cert, tests⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
