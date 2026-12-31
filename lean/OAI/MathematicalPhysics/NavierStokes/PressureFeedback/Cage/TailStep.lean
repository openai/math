module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.Analysis.ODE.CompleteFlow.Regularity
import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # From stable flow to raw masks

First, through the parked radius. -/

open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters
open SmoothRepresentative Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Cage

open Analysis.AsymptoticField ChamberPackets IV PhysicalCascade ReelClock

section
open LayerGeneration

public theorem handoff :
    WStep (View.Booked ReelClock.OK ReelClock.Fixed Classic) (: Handoff) := by
  filter_upwards
  intros
  refine ⟨?_, Fixed.finish⟩
  filter_upwards [View.Booked.seats.clear, OK.times, Classic.good] with i h times stamp
  obtain ⟨l, m, n, r⟩ := h.ok.timeline
  have e : a i = _ := congrFun Fixed.entrance i
  have lo : 0.13 ≤ a i := le_trans (by norm_num [start]) (l.trans (m.trans (n.trans_eq e.symm)))
  have stop := times.2.1.le.trans_eq (congrFun Fixed.finish i)
  exact ⟨lo, stamp.rounds ⟨lo, stop⟩ ((e.trans_le r).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (scalePower_pos _ _).le)))⟩

end

/-!
## Tail masks

* On each side transport a common smooth radial clipping,
  exact through broad middle levels.
* Raw flow trajectories hitting the collar are captured by
  East via Ship: D values represent and positive values are
  confined. Therefore none can cross, even away from the
  collar (a crossing would have to go through it by
  continuity of motion and small-jump stamp).
* Thus only need derivative bounds in the collar:
  East prices apply. And our two nominal raw velocities
  agree modulo rapid there by representation.
-/

open Set Filter
open Guard hiding dRad
open scoped ContDiff FastCol FastVector Topology Matrix.Norms.Elementwise
open HarmonicTransfer (FarApart)
noncomputable section

/-! ## Smooth radial clipping -/

def foot (x : ℝ) := x * Real.smoothTransition (50 * x - 1)
def clip (x : ℝ) := 1 - foot (1 - foot x)

lemma foot_zero {x} (h : x ≤ 0.02) : foot x = 0 := by
  rw [foot, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma foot_id {x} (h : 0.04 ≤ x) : foot x = x := by
  rw [foot, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma foot_mono : Monotone foot := by
  intro x y h
  by_cases hy : y ≤ 0
  · rw [foot_zero (by linarith), foot_zero (by linarith)]
  exact mul_le_mul h (Real.smoothTransition.monotone (by linarith))
    (Real.smoothTransition.nonneg _) (le_of_not_ge hy)

lemma clip_zero {x} (h : x ≤ 0.02) : clip x = 0 := by
  rw [clip, foot_zero h, sub_zero, foot_id (by norm_num), sub_self]

lemma clip_one {x} (h : 0.98 ≤ x) : clip x = 1 := by
  rw [clip, foot_id (x := x) (by linarith), foot_zero (by linarith), sub_zero]

lemma clip_id {x} (l : 0.04 ≤ x) (r : x ≤ 0.96) : clip x = x := by
  rw [clip, foot_id l, foot_id (by linarith), sub_sub_cancel]

lemma clip_mono : Monotone clip :=
  fun _ _ h => sub_le_sub_left (foot_mono (sub_le_sub_left (foot_mono h) _)) _

def paint (x : R3) := clip (2 - ‖x‖)

lemma smooth : ContDiff ℝ ∞ paint := by
  have f : ContDiff ℝ ∞ foot :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have c : ContDiff ℝ ∞ clip := contDiff_const.sub (f.comp (contDiff_const.sub f))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : x = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    refine ((continuous_norm.continuousAt (x := x)).eventually
      (gt_mem_nhds (b := ‖x‖) (a := 1) (by simp [h]))).mono fun y hy => ?_
    exact clip_one (by change ‖y‖ < 1 at hy; linarith)
  exact c.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_id.norm ℝ h))

lemma compact : HasCompactSupport paint := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx =>
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun l => hx (clip_zero (by linarith)))

lemma paint_scale {r : ℝ} (h : 0 < r) (x) :
    paint (r⁻¹ • x) = clip (halo r x) := by
  rw [paint, norm_smul_of_nonneg (inv_pos.mpr h).le, ← div_eq_inv_mul, halo]
  generalize 2 - ‖x‖ / r = y
  rcases le_total 1 y with h | h
  · rw [min_eq_left h, max_eq_right zero_le_one, clip_one (by linarith), clip_one (by norm_num)]
  rw [min_eq_right h]
  rcases le_total y 0 with h | h
  · rw [max_eq_left h, clip_zero (by linarith), clip_zero (by norm_num)]
  rw [max_eq_right h]

variable [Scale] [p : Params]

def label (i : ℕ) (x : R3) := paint ((dRad i)⁻¹ • x)
lemma label_smooth (i) : ContDiff ℝ ∞ (label i) := smooth.comp (by fun_prop)

def tag (i) :=
  ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (label i) x‖ ≤ big 281 i

lemma tagged [HarmonicTransfer.FarApart] : Ev i, tag i := by
  have h : 0 < p.B 281 := by tfast
  have e (n) : Ev i, ∀ x, ‖iteratedFDeriv ℝ n (label i) x‖ ≤ big 281 i := by
    obtain ⟨M, b⟩ := (compact.iteratedFDeriv n).exists_bound_of_continuous
      (smooth.continuous_iteratedFDeriv (nat_le_infty _))
    refine (holds_le_scalePower h M).mono fun i hi x => ?_
    have p : 1 ≤ dRad i := one_le_scalePower (by tfast) i
    unfold label
    rw [iteratedFDeriv_comp_const_smul _ (smooth.of_le (nat_le_infty _)),
      norm_smul_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ p))).trans ((b _).trans hi)
  exact test_range fun n _ => e n

omit [Scale] [Params] in
lemma lap_le {r : R3 → ℝ} (h : ContDiff ℝ ∞ r) (x) :
    |coordLaplacian r x| ≤ 3 * ‖iteratedFDeriv ℝ 2 r x‖ := by
  rw [coordLaplacian_eq_sum_iteratedPartialDeriv, ← Real.norm_eq_abs]
  simpa using norm_sum_le_of_le Finset.univ (fun j _ =>
    show _ ≤ ‖iteratedFDeriv ℝ 2 r x‖ from
      norm_iteratedPartialDeriv_le [j, j] (h.contDiffAt.of_le (nat_le_infty _)) (x := x))

lemma print_price [HarmonicTransfer.FarApart] {i} [Funded i] (p : tag i)
    {y : R3 → R3} {x} (s : ContDiff ℝ ∞ y)
    (f : ‖fderiv ℝ y x‖ ≤ big 281 i)
    (d : ‖iteratedFDeriv ℝ 2 y x‖ ≤ big 878 i) :
    ‖fderiv ℝ (label i ∘ y) x‖ ≤ big 286 i ∧ |coordLaplacian (label i ∘ y) x| ≤ big 879 i := by
  have h (n : ℕ) (l : n ≤ 2) {D} :=
    norm_iteratedFDeriv_comp_le (label_smooth i) s (nat_le_infty n) x (D := D)
      (fun j hj => p j (hj.trans l) _)
  constructor
  · rw [← norm_iteratedFDeriv_one]
    refine (h 1 (by decide) (D := big 281 i) (fun j l u => ?_)).trans ?_
    · rw [le_antisymm u l, pow_one, norm_iteratedFDeriv_one]; exact f
    · norm_num [Nat.factorial]; bank
  refine (lap_le ((label_smooth i).comp s) x).trans
    ((mul_le_mul_of_nonneg_left (h 2 le_rfl (D := big 878 i) ?_) (by norm_num)).trans ?_)
  · intro j l u
    interval_cases j
    · rw [pow_one, norm_iteratedFDeriv_one]
      exact f.trans (by bank)
    · exact d.trans (by bank)
  · norm_num [Nat.factorial]; bank

/-! ## A barrier for small-jump seals -/

abbrev middle := Icc (0.01 : ℝ) 0.99

section
omit [Scale] [Params]

lemma clip_low {x y} (h : x ≤ 0.01) (d : |y - x| ≤ 0.00002) : clip y = 0 :=
  clip_zero (by linarith only [h, (abs_le.mp d).2])

lemma clip_high {x y} (h : 0.99 ≤ x) (d : |y - x| ≤ 0.00002) : clip y = 1 :=
  clip_one (by linarith only [h, (abs_le.mp d).1])

lemma sticky {x y} (h : x ∉ middle) (d : |y - x| ≤ 0.00002) : clip y = clip x := by
  rcases not_and_or.mp h with a | a
  · rw [clip_low (le_of_not_ge a) d, clip_low (le_of_not_ge a) (by norm_num)]
  · rw [clip_high (le_of_not_ge a) d, clip_high (le_of_not_ge a) (by norm_num)]

/-- Crossing would encounter the captured band. Indeed if we
never hit it, the small-jump condition makes the clip locally
constant; if we do, all values are within budget of one another. -/
lemma barrier {I : Set ℝ} (conn : IsPreconnected I) (f : ℝ → ℝ)
    (captured : ∀ s ∈ I, f s ∈ middle → ∀ t ∈ I, |f t - f s| ≤ 0.000004)
    (near : ∀ s ∈ I, ∀ᶠ t in 𝓝[I] s, |f t - f s| ≤ 0.00001)
    {s t} (hs : s ∈ I) (ht : t ∈ I) :
    ∃ z, clip (f t) = clip z ∧ |z - f s| ≤ 0.00001 := by
  by_cases h : ∃ r ∈ I, f r ∈ middle
  · obtain ⟨r, hr, p⟩ := h
    have a := captured r hr p s hs
    rw [abs_sub_comm] at a
    exact ⟨_, rfl, (abs_sub_le ..).trans ((add_le_add (captured r hr p t ht) a).trans
      (by norm_num))⟩
  refine ⟨f s, conn.induction₂ (fun x y => clip (f x) = clip (f y)) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht hs, by norm_num⟩
  exact fun x hx => (near x hx).mono fun _ d =>
    (sticky (fun e => h ⟨x, hx, e⟩) (d.trans (by norm_num))).symm

end

/-! ## Raw construction -/

variable [ChamberPackets.ReelClock]

abbrev WindR := ℝ → R3 → R3

def carry (i) (v : WindR) (t) := label i ∘ flow v t (ReelClock.a i)

lemma drift (i) {v : WindR} (vc : CompleteVelocity ∞ v univ) (t x y) :
    deriv (fun s => carry i v s x) t + fderiv ℝ (carry i v t) x y =
      fderiv ℝ (carry i v t) x (y - v t x) := by
  have d := (label_smooth i).differentiable (by simp)
  have path := ((d _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivWithinAt_univ.mp
      (vc.flow_start_deriv (t := ReelClock.a i) trivial trivial x))).deriv
  unfold carry
  rw [map_sub, fderiv_comp x (d _) (vc.flow_diff trivial trivial _)]
  rw [map_neg] at path
  exact (add_comm ..).trans (congrArg (_ + ·) path)

variable [Almanac]

/-- Prices required only for trajectories launched in the captured band.
These are the inputs coming later from Col flow comparison. -/
structure Safe (i : ℕ) (v w : WindR) (t s : ℝ) (x : R3) : Prop where
  stays : |D i s (flow v t s x) - D i t x| ≤ 0.000004
  gap : ‖w t x - v t x‖ ≤ (big 995 i)⁻¹ / big 286 i
  slope : ‖fderiv ℝ (flow v t s) x‖ ≤ big 281 i
  iter : ‖iteratedFDeriv ℝ 2 (flow v t s) x‖ ≤ big 878 i

omit [ReelClock] in
lemma stampGap [HarmonicTransfer.FarApart] {i} [Stamped i] {α : Type} {l : Filter α}
    {t : α → ℝ} {s} (hs : s ∈ wakes i) (ht : Tendsto t l (𝓝 s)) (inW : ∀ᶠ z in l, t z ∈ wakes i)
    {y : α → R3} {x} (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ z in l, |D i (t z) (y z) - D i s x| ≤ 0.00001 := by
  have pos := inv_pos.mpr (scalePower_pos (p.B 286) i)
  filter_upwards [inW, ht.eventually (Metric.closedBall_mem_nhds _ pos),
    hy.eventually (Metric.closedBall_mem_nhds _ pos)] with z hz dt dy
  exact (Stamped.d.near hz hs dt (by rwa [← dist_eq_norm])).trans (by tfast)

lemma thresholds [HarmonicTransfer.FarApart] {i} [Stamped i] [Funded i] (bill : tag i) {v w : WindR}
    (vc : CompleteVelocity ∞ v univ) {t} (ht : t ∈ wakes i)
    (track : ∀ x, ∃ z, carry i v t x = clip z ∧ |z - D i t x| ≤ 0.00001)
    (x) (safe : D i t x ∈ middle → Safe i v w t (ReelClock.a i) x) :
    ‖fderiv ℝ (carry i v t) x‖ ≤ big 286 i ∧ |coordLaplacian (carry i v t) x| ≤ big 879 i ∧
    |deriv (fun s => carry i v s x) t + fderiv ℝ (carry i v t) x (w t x)| ≤ (big 995 i)⁻¹ := by
  rw [drift i vc]
  have s := vc.flow_contDiff (s := t) (t := ReelClock.a i) trivial trivial
  by_cases m : D i t x ∈ middle
  · obtain ⟨f, l⟩ := print_price bill s (safe m).slope (safe m).iter
    exact ⟨f, l, ((fderiv ℝ _ x).le_of_opNorm_le f _).trans
      ((le_div_iff₀' (scalePower_pos ..)).mp (safe m).gap)⟩
  have gap : ∀ᶠ y in 𝓝 x, |D i t y - D i t x| ≤ 0.00001 :=
    stampGap ht tendsto_const_nhds (.of_forall fun _ => ht) tendsto_id
  have flat : carry i v t =ᶠ[𝓝 x] fun _ => clip (D i t x) := by
    filter_upwards [gap] with y hy
    obtain ⟨z, e, d⟩ := track y
    exact e.trans (sticky m ((abs_sub_le ..).trans ((add_le_add d hy).trans (by norm_num))))
  rw [flat.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero,
    zero_apply, abs_zero, eventuallyEq_coordLaplacian_eq flat]
  have b : coordLaplacian (fun _ : R3 => clip (D i t x)) x = 0 := by
    unfold coordLaplacian partialDeriv
    simp
  rw [b, abs_zero]
  exact ⟨(scalePower_pos ..).le, (scalePower_pos ..).le, inv_nonneg.mpr (scalePower_pos ..).le⟩

lemma build [HarmonicTransfer.FarApart] {i} [Stamped i] [Funded i] (bill : tag i)
    (hand : D i (ReelClock.a i) = halo (dRad i))
    {v w : WindR} {I} (sub : I ⊆ wakes i) (conn : IsPreconnected I) (entry : ReelClock.a i ∈ I)
    (vc : CompleteVelocity ∞ v univ) (smooth : ContDiff ℝ ∞ (Function.uncurry v))
    (safe : ∀ t ∈ I, ∀ s ∈ I, ∀ x, D i t x ∈ middle → Safe i v w t s x) :
    Shield i I w (carry i v) := by
  let a := ReelClock.a i
  have eq t x : carry i v t x = clip (D i a (flow v t a x)) := by
    rw [hand]
    exact paint_scale (scalePower_pos ..) _
  have track t (ht : t ∈ I) x : ∃ z, carry i v t x = clip z ∧ |z - D i t x| ≤ 0.00001 := by
    rw [eq]
    have b := barrier conn (fun s => D i s (flow v t s x)) ?_ ?_ ht entry
    · rwa [flow_self, id_eq] at b
    · intro s hs hit r hr
      have k := (safe s hs r hr _ hit).stays
      rwa [vc.flow_comp trivial trivial trivial] at k
    · intro s hs
      have c := (hasDerivWithinAt_univ.mp (vc.flow_deriv (s := t)
        (t := s) trivial trivial x)).continuousAt
      exact stampGap (sub hs) continuousWithinAt_id
        (mem_of_superset self_mem_nhdsWithin sub)
        c.continuousWithinAt
  have all t (ht : t ∈ I) x :=
    thresholds bill vc (sub ht) (track t ht) x (safe _ ht _ entry _)
  refine ⟨(label_smooth i).comp ((vc.flow_joint_univ smooth).comp
    (contDiff_fst.prodMk ((contDiff_const (c := a)).prodMk contDiff_snd))),
    ?_, ?_, ?_, ?_, ?_, fun ht x => (all _ ht x).1,
    fun ht x => (all _ ht x).2.1, fun ht x => (all _ ht x).2.2⟩
  · intro t _ x
    rw [eq]
    have h := Stamped.d.range (x := flow v t a x) (sub entry)
    exact ⟨(clip_zero (by norm_num)).symm.trans_le (clip_mono h.1),
      (clip_mono h.2).trans_eq (clip_one (by norm_num))⟩
  · intro t x ht lo
    obtain ⟨z, e, d⟩ := track t ht x
    exact e.trans (clip_low lo (d.trans (by norm_num)))
  · intro t x ht hi
    obtain ⟨z, e, d⟩ := track t ht x
    exact e.trans (clip_high hi (d.trans (by norm_num)))
  · rintro t x u ht ⟨l, r⟩ low
    obtain ⟨z, e, d⟩ := track t ht x
    rw [e, ← clip_id (x := u + 0.00001) (by linarith only [l]) (by linarith only [r])]
    exact clip_mono ((sub_le_iff_le_add'.mp (abs_le.mp d).2).trans (by gcongr))
  · rintro t x u ht ⟨l, r⟩ high
    obtain ⟨z, e, d⟩ := track t ht x
    rw [e, ← clip_id (x := u - 0.00001) (by linarith only [l]) (by linarith only [r])]
    exact clip_mono (sub_le_iff_le_add.mpr (high.trans
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp d).2)))

/-! ## Price transfer -/

omit [ReelClock] [Almanac] in
lemma price [HarmonicTransfer.FarApart] {W} {w : AsymptoticVector3 → AsymptoticVector3} {S X x}
    (h : SMVOn W w S) (ho : IsOpen S) (hx : x ∈ S) (hX : VRep X x)
    (jac : ‖jacobianWithin univ w x‖ ≤ tame)
    (jet : JetBound (Metric.closedBall 0 coreWidth) w x (large 877.7)) :
    Ev i, ‖fderiv ℝ (W i) (X i)‖ ≤ big 281 i ∧
      ‖iteratedFDeriv ℝ 2 (W i) (X i)‖ ≤ big 878 i := by
  refine Eventually.and ?_ ?_
  · exact ((h.fderiv ho hx hX).eventually_lt (jac.trans_lt (by tfast))).mono fun _ hi => hi.le
  · have j : JetBound {v | ‖v‖ ≤ coreWidth} (show CEu 3 → CEu 3 from w)
        (CEu.ofVc x) (large 877.7) :=
      by rw [um_box_eq]; exact ⟨⟨_, ho, hx, h.regOn⟩, jet.bound⟩
    exact growth_iff_le_scalePower.mp ((SMRepOn.cjet_iff_growth h ho hx hX).mp j _) _ (by tfast)

variable [Rooms] [Classic] [Echo]

omit [ReelClock] in
lemma capture {T t X} (rt : Represents T t) (ht : Ev i, T i ∈ wakes i)
    (hit : Ev i, D i (T i) (X i) ∈ middle) :
    ∃ x ∈ collar t, VRep X x := by
  have b : Ev i, ‖X i‖ ≤ acr 1062 i := by
    filter_upwards [Classic.good, ht, hit] with i _ h m
    exact Stamped.d.small h (le_trans (by norm_num) m.1)
  obtain ⟨x, hx⟩ := VRep.of_poly (Growth.of_le_scalePower b).polyGrowth
  have r := Echo.d rt hx ht
  have l : 0.01 ≤ Rooms.d t x := (Represents.ofScientific ..).le r (hit.mono fun _ h => h.1)
  have u : Rooms.d t x ≤ 0.99 := r.le (Represents.ofScientific ..) (hit.mono fun _ h => h.2)
  exact ⟨_, ⟨lt_of_lt_of_le (by norm_num) l, lt_of_le_of_lt u (by norm_num)⟩, hx⟩

/-- Either side separately. Transfer the prices by testing on
arbitrary time pairs and points in the band. -/
lemma side [Handoff] [HarmonicTransfer.FarApart] {A a B b V v s} (W : RepresentativeSequence WindR)
    (ra : Represents A a) (rb : Represents B b)
    (win : Ev i, Icc (A i) (B i) ⊆ wakes i ∧ ReelClock.a i ∈ Icc (A i) (B i))
    (capt : Captain V v (Icc a b) s) (core : ∀ t, collar t ⊆ s t)
    (east : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, GoodSector v t u (collar t) tame)
    (field : ∀ T t X x, Represents T t → (Ev i, T i ∈ Icc (A i) (B i)) →
      (Ev i, T i ∈ wakes i) → VRep X x → 0 < Rooms.d t x →
      VRep (fun i => W i (T i) (X i)) (v t x)) :
    Ev i, Shield i (Icc (A i) (B i)) (W i) (carry i (V i)) := by
  suffices safe : Ev i, ∀ t ∈ Icc (A i) (B i), ∀ u ∈ Icc (A i) (B i), ∀ x,
      D i t x ∈ middle → Safe i (V i) (W i) t u x by
    filter_upwards [Classic.good, Handoff.shape, tagged, win, capt.smooth,
      eventually_funded, safe] with i _ h p w c _
    exact build p h.2 w.1 isPreconnected_Icc w.2 c.2.2 c.1
  refine test_Icc ra rb fun T t rt ht it => test_Icc ra rb fun U u ru hu iu =>
    holds_all.mpr fun X => holds_imp.mpr fun hit => ?_
  have wt := (win.and it).mono fun _ h => h.1.1 h.2
  have wu := (win.and iu).mono fun _ h => h.1.1 h.2
  obtain ⟨x, hx, rx⟩ := capture rt wt hit
  have g := east _ ht _ hu
  let Y i := flow (V i) (T i) (U i)
  have track : SMVOn Y (cflow v t u) (collar t) := (capt.track ht hu rt ru).mono (core t)
  have ry : VRep (fun i => Y i (X i)) (cflow v t u x) := track.rep hx rx
  have stays := ((Echo.d ru ry wu).sub (Echo.d rt rx wt)).abs.lt (Represents.ofScientific ..)
    (beacon_close hx (g.holds hx))
  have costs := price track g.openS hx rx (g.jac hx) (g.jet hx).1
  have rw := field _ _ _ _ rt it wt rx (lt_trans (by norm_num) hx.1)
  have gap := rapid_iff_le_scalePower.mp
    ((rw.eq_iff ((capt.field ht rt).rep trivial rx)).mp rfl) (-p.B 995 - p.B 286)
  rw [scalePower_sub, scalePower_neg] at gap
  filter_upwards [stays, gap, costs] with i h d p
  exact ⟨h.le, d, p.1, p.2⟩

end

public theorem tail :
    WStep (FarApart East Tickets Handoff ReelClock.OK
      Atmosphere Echo Classic Fortified) (Mantle : Shielded) := by
  filter_upwards
  intros
  have before := side Cloud.sky dStart_represents OK.represents_a ?_ Tickets.early
    (fun _ => Subset.rfl)
    (fun _ ht _ => East.early ht) (fun _ _ _ _ ht _ => Atmosphere.rep ht)
  have after := side (Cloud.sky + Castle.wind) OK.represents_a OK.represents_b ?_ Tickets.post
    (fun _ _ hx => hx.1) (fun _ ht _ hs => (East.post ht hs).1) ?_
  · let : Mantle := ⟨fun i => carry i (Ship.early i), fun i => carry i (Ship.post i)⟩
    refine ⟨this, ⟨?_⟩⟩
    filter_upwards [before, after] with i e p
    refine ⟨e, p, ?_⟩
    change carry i (Ship.early i) _ = carry i (Ship.post i) _
    rw [carry, carry, flow_self, flow_self]
  · filter_upwards [Handoff.shape, OK.times] with i h t
    exact ⟨Icc_subset_Icc h.1 (congrFun Handoff.finish i).le, le_rfl, t.2.1.le⟩
  · intro T t X x rt time up rx hx
    exact (Atmosphere.rep rt up rx hx).add ((Fortified.wind rt time).repOn trivial rx)
  · filter_upwards [Handoff.shape, OK.times] with i h t
    exact ⟨Icc_subset_Icc_right (t.2.1.le.trans (congrFun Handoff.finish i).le), h.1, le_rfl⟩

end PressureFeedback.Cage

end OAI.MathematicalPhysics.NavierStokes
