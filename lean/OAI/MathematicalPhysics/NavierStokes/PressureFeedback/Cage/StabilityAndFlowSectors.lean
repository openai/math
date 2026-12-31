module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Exterior
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Main.Phrasing
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Gauge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Flow.Representation
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.Trajectory.Stability

/-!
# Through the cage: stability and flow sectors

See Ship for the specifications:
* `Protection`: stability in the protected regions.
* `East`: have the flow there. In particular, use Peano to get
  trajectories and `Protection` for linear stability along them.
* `Tickets`: lift flow (for each pair of times, in the corresponding
  open spatial sector) to smooth representatives on the raw scale.

## Pricing the stable drive

* From entrance to neck, concatenate T2 joins (starting node F).
* Neck to T1 launch: interlude.
* T1 launch to parking: T1 short and joins.

Each command is the actual one from II delivery, piecewise:
the drive of IV Main on T2 and neck; the RT drive on T1
(cf. cmd_front in RT.Addendum). Each individual-call price log ≤ 1,
using play widths and distortion path bound.
Piece counts by mesh, by grid and by interlude timing.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Cage

open Analysis.AsymptoticField HarmonicTransfer Guard Set ChamberPackets IV Cadence BufferedCylinder
open scoped FastCol

lemma time_mono [Scale] {f : ℕ → 𝓡} {m} (inc : ∀ {i j}, i < j → j ≤ m → f i < f j)
    {i j} (h : i ≤ j) (k : j ≤ m) : f i ≤ f j :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun l => (inc l k).le)

section
variable [Scale] [p : Params] [NominalLaunch.Main] [Signal]

omit p [NominalLaunch.Main] [Signal] in
lemma dSpan_life : Guard.dSpan ⊆ Guard.life :=
  Icc_subset_Icc_left Guard.neg_one_lt_dStart.le

-- An arc charged here: while close to the programmed command, including in gradient.
structure Test where
  I : Set 𝓡
  v : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  y : 𝓡 → AsymptoticVector3
  span : I ⊆ Guard.dSpan
  smooth : RankOneShear.Smooth I v
  traj : CTraj v y I
  tiny : ∀ t ∈ I, ‖y t‖ ≤ ‖Guard.dRad‖ ∧ VGap v command (Guard.micro 240) t (y t)

-- Log distortion budget C for every portion from this interval on every test arc.
structure Price (a b : 𝓡) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound (q : Test) {s t} : uIcc s t ⊆ q.I → uIcc s t ⊆ Icc a b →
    LinStable (clin q.v q.y) s t (Real.exp C)

namespace Price
variable {a b m : 𝓡} {C D : ℝ}

lemma make (h : 0 ≤ C)
    (price : ∀ (q : Test) {s t}, uIcc s t ⊆ q.I → uIcc s t ⊆ Icc a b →
      ∀ d, CTraj (clin q.v q.y) d (uIcc s t) → ‖d t‖ ≤ Real.exp C * ‖d s‖) :
    Price a b C := by
  refine ⟨h, ?_⟩
  intro q s t arc seg
  refine ⟨(Real.exp_pos _).le,
    (q.smooth.mono arc).cnidiff.clin_ni (q.traj.mono arc).ni,
    fun _ _ => ⟨_, rfl⟩, ?_⟩
  intro x hx y hy
  have i := uIcc_subset_uIcc hx (uIcc_subset_uIcc_right hx hy)
  exact price q (i.trans arc) (i.trans seg)

lemma zero (a) : Price a a 0 := by
  apply make le_rfl
  intro q x y _ h d _
  rw [Icc_self] at h
  rw [mem_singleton_iff.mp (h left_mem_uIcc), mem_singleton_iff.mp (h right_mem_uIcc),
    Real.exp_zero, one_mul]

lemma mono (h : Price a b C) (le : C ≤ D) : Price a b D :=
  ⟨h.nonneg.trans le, fun q {_ _} x y => (h.bound q x y).weaken (Real.exp_le_exp.mpr le)⟩

lemma trans (h : Price a m C) (k : Price m b D) : Price a b (C + D) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, ?_⟩
  intro q s t arc seg
  rw [Real.exp_add]
  refine LinStable.split m (Real.one_le_exp h.nonneg) (Real.one_le_exp k.nonneg) ?_ ?_
  · exact fun sub lo => h.bound q (sub.trans arc) fun _ ht => ⟨(seg (sub ht)).1, lo ht⟩
  exact fun sub hi => k.bound q (sub.trans arc) fun _ ht => ⟨hi ht, (seg (sub ht)).2⟩

lemma concat {cut : ℕ → 𝓡} {i n} (le : i ≤ n)
    (pay : ∀ j, i ≤ j → j < n → Price (cut j) (cut (j + 1)) 1) :
    Price (cut i) (cut n) ↑(n - i) := by
  induction n, le using Nat.le_induction with
  | base => simpa using zero (cut i)
  | succ n le ih =>
    rw [Nat.succ_sub le, Nat.cast_succ]
    exact (ih (fun j h k => pay _ h (Nat.lt_succ_of_lt k))).trans (pay n le (by omega))

variable [HarmCol] [FarApart]

lemma play {P : Asymptotic.Wind.Play} {W E T L} (g : P.Good W E T L univ)
    (w : ‖Guard.dRad‖ ≤ W) (ht : T⁻¹ ≤ Real.exp 0.5) (hl : L⁻¹ ≤ Real.exp 0.5)
    (e : EqOn command P.prog (Icc a b)) : Price a b 1 := by
  apply make zero_le_one
  intro q s t sub seg d hd
  have span := sub.trans (q.span.trans dSpan_life)
  rw [show Real.exp 1 = Real.exp 0.5 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
  refine g.path (δ := Guard.micro 240) ht hl (by tfast) (by tfast)
    (Guard.clock_span (span right_mem_uIcc) (span left_mem_uIcc)) (q.traj.mono sub) (.inl rfl) hd ?_
  intro z hz
  obtain ⟨r, gap⟩ := q.tiny z (sub hz)
  rw [VGap.iff_val_jacobian, e (seg hz)] at gap
  exact ⟨r.trans w, gap.1, gap.2⟩

open LaunchDepth

lemma leg {c : LaunchDepth.Track} {W E} (t : Timed c W E) (w : ‖Guard.dRad‖ ≤ W)
    {P : Asymptotic.Wind.Play} (g : P.Good W E c.width (c.L.turns ^ 3)⁻¹ univ)
    (e : EqOn command P.prog (Icc a b)) : Price a b 1 := by
  refine play g w ((inv_anti₀ (Real.exp_pos _) t.wide.le).trans (by tfast)) ?_ e
  rw [inv_inv]
  exact (pow_le_pow_left₀ ((Real.exp_pos _).le.trans t.mesh_min) t.mesh 3).trans (by tfast)

lemma joins {c : LaunchDepth.Track} {W E} (t : Timed c W E) (w : ‖Guard.dRad‖ ≤ W)
    (e : EqOn command c.whole.prog (Icc c.launch (c.gate c.m))) {i} (le : i ≤ c.m) :
    Price (c.gate i) (c.gate c.m) ↑(c.m - i) := by
  apply concat le
  intro j _ k
  refine leg t w (t.laws.join k) ?_
  intro s hs
  have k' := time_mono t.laws.gate_lt k le_rfl
  rw [e ⟨(t.laws.launch_lt k.le).le.trans hs.1, hs.2.trans k'⟩, Asymptotic.Wind.Play.prog,
    (t.laws.same_join k (subset_thicken t.laws.pause_pos hs)).cmd]
  rfl

end Price

omit [Scale] [NominalLaunch.Main] [Signal] in
lemma count [FarApart] {n : ℕ} {L : ℝ}
    (mesh : Real.exp (p.S 271) ≤ L)
    (top : Real.sqrt (L ^ n) ≤ Guard.large 871) :
    (n : ℝ) ≤ p.B 872 := by
  have le : Real.exp (n * p.S 271) ≤ Real.exp (p.B 871 + p.B 871) := by
    rw [Real.exp_nat_mul, Real.exp_add, ← sq]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le mesh n).trans ?_
    exact (Real.sqrt_le_iff.mp top).2
  apply le_of_mul_le_mul_right _ (p.S_pos 271)
  apply (Real.exp_le_exp.mp le).trans
  tfast

variable [HarmCol]
wvariable FarApart NominalLaunch.MainDelivery

section
wvariable GridOK
section
wvariable Main.Phrasing

lemma left : Price (t2.gate nodeF) neck (p.B 872) := by
  have t := GridOK.timed₂
  have f := GridOK.f
  rw [← GridOK.finish₂]
  refine (Price.joins t (by tfast) ?_ f.lt.le).mono (count t.mesh_min ?_)
  · intro s hs
    rw [GridOK.finish₂] at hs
    have k : neck ≤ Day.launch := sub_le_self _ (by norm_num)
    rw [command, NominalLaunch.MainDelivery.before (hs.2.trans k), Main.Phrasing.duet hs]
    rfl
  exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by tfast : 1 ≤ Real.exp rNeck)).trans
    (f.hi.trans (by tfast))

end

wvariable AppointmentOK

lemma right : Price Day.launch Day.park (1 + p.B 872) := by
  have t := GridOK.timed₁
  have eq : EqOn command t1.whole.prog (Icc Day.launch Day.park) := by
    intro s hs
    rw [command, NominalLaunch.MainDelivery.after hs.1]
    exact Session.cmd_front (.inl hs.2)
  have count₁ : ((t1.m - 0 : ℕ) : ℝ) ≤ p.B 872 :=
    count t.mesh_min ((show R₁ 0 ≤ Guard.large 871 from GridOK.top₁.le.trans (by tfast)))
  have w : ‖Guard.dRad‖ ≤ aperture := by tfast
  refine Price.trans ?_ ((Price.joins t w eq (Nat.zero_le _)).mono count₁)
  refine Price.leg t w (t.laws.short (Nat.zero_le _)) ?_
  intro s hs
  have k : t1.gate 0 ≤ Day.park := time_mono t.laws.gate_lt (Nat.zero_le _) le_rfl
  rw [eq ⟨hs.1, hs.2.trans k⟩, Asymptotic.Wind.Play.prog,
    (t.laws.same_short (subset_thicken t.laws.pause_pos hs)).cmd]
  rfl

end

open WindingPlacement (Recorded)
wvariable Main.EncorePart WindingPlacement.Recorded

lemma middle : Price neck Day.launch (p.B 860) := by
  have r := Recorded.timing
  change Price _ t1.launch _
  rw [← r.first, ← r.last]
  refine (Price.concat (Nat.zero_le _) ?_).mono (by rw [Nat.sub_zero]; exact r.bound)
  intro i _ h
  refine Price.play (Recorded.play h) (by tfast) (by tfast) (by tfast) ?_
  intro s hs
  have a : s ∈ Icc neck Day.launch :=
    ⟨r.first ▸ (time_mono r.cut_lt (Nat.zero_le _) h.le).trans hs.1,
      hs.2.trans ((time_mono r.cut_lt h le_rfl).trans r.last.le)⟩
  rw [command, NominalLaunch.MainDelivery.before a.2, Main.EncorePart.neck_eq a,
    Recorded.cmd h (subset_thicken (Real.exp_pos _) hs)]
  rfl

end

end PressureFeedback.Cage

/-!
## Stable regions

* Keel comparison when on Coast provides the collar barrier:
  trajectories crossing two seal levels in Coast must have
  crossed by staying in it, but there transport is almost
  perfect by Shoal. Also gives collar stability.
* Later, split high trajectories at onset then at parking:
  on Late use site contact if hits hearth; otherwise (also
  through Deep) the Away estimates furnish stability by the command price
  or Shoal.
-/

namespace PressureFeedback.Cage

open Analysis.AsymptoticField HarmonicTransfer Guard Set ChamberPackets BufferedCylinder.Day
open scoped FastCol

section
variable [Scale]

lemma zone [Params] {v : Guard.Wind} [Guard.Keel]
    {I : Set 𝓡} {z : 𝓡 → AsymptoticVector3 → Prop}
      (taming : Guard.TameZone Keel.v I z Guard.toll Guard.tame)
    {a b y} (sub : uIcc a b ⊆ I)
    (smooth : RankOneShear.Smooth (uIcc a b) v) (hy : CTraj v y (uIcc a b))
    (band : ∀ t ∈ uIcc a b, z t (y t))
    (gap : ∀ t ∈ uIcc a b, VGap v Keel.v Guard.toll t (y t)) :
    LinStable (clin v y) a b Guard.tame := by
  have fee : 0 ≤ Guard.toll := (Real.exp_pos _).le
  have track := (CTraj.driven hy smooth.cnidiff.ni).weaken fee
  have calm : (CCurve.driven v y).Calm (uIcc a b) Guard.toll Keel.v Guard.tame :=
    taming (min_le_max ..) sub (track.vgap gap) band
  exact ((calm.vgap fun t ht => (gap t ht).symm).weaken fee le_rfl).stable
    (Real.exp_pos _).le (smooth.cnidiff.clin_ni hy.ni) .rfl

wvariable Guard.Shoal

lemma coastal {I} (span : I ⊆ Guard.dSpan) {v : Guard.Wind}
    (smooth : RankOneShear.Smooth I v)
    (price : ∀ t x, t ∈ I → Coast t x → VGap v Keel.v Guard.toll t x) : Protected v I := by
  have holds {a b y} (sub : uIcc a b ⊆ I) (hy : CTraj v y (uIcc a b)) :
      ‖level b (y b) - level a (y a)‖ < 1 := by
    have ni := Shoal.main.ni.comp (NearlyInternalOn.id.prod hy.ni)
      (fun _ ht => ⟨span (sub ht), trivial⟩)
    apply Guard.clipped_lt ni
    intro s t st seg coast
    have gap (r) (hr : r ∈ Icc s t) : VGap v Keel.v Guard.toll r (y r) :=
      price _ _ (sub (seg hr)) ⟨lt_trans (by norm_num) (coast r hr).1,
        (coast r hr).2.le.trans (by norm_num)⟩
    have track := (CTraj.driven hy (smooth.mono sub).cnidiff.ni).mono seg
    exact Shoal.main.holds st (seg.trans (sub.trans span))
      ((track.weaken (Real.exp_pos _).le).vgap gap)
  refine ⟨holds, ?_⟩
  intro a b y sub hy start
  have near (r) (hr : r ∈ uIcc a b) : Coast r (y r) := by
    have seg := uIcc_subset_uIcc_left hr
    obtain ⟨l, h⟩ := abs_lt.mp (beacon_close start (holds (seg.trans sub) (hy.mono seg)))
    exact ⟨by linarith only [l, start.1], by linarith only [h, start.2]⟩
  exact zone Shoal.main_tame (sub.trans span) (smooth.mono sub) hy
    (fun r hr => ⟨(near r hr).1, lt_of_le_of_lt (near r hr).2 (by norm_num)⟩)
    (fun r hr => price r _ (sub hr) (near r hr))

wvariable Slots Passages Jib

lemma stay (price : Price ReelClock.ent park (Params.B inferInstance 874))
    {a b y} (sub : uIcc a b ⊆ ReelClock.span)
    (hy : CTraj u y (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, 0 < Rooms.d t (y t))
    (away : ∀ t ∈ uIcc a b, Away t (y t)) [FarApart] :
    LinStable (clin u y) a b (Guard.large 876.5) := by
  apply LinStable.weaken (M := Guard.large 874 ^ 2) _ (by tfast)
  rw [sq]
  refine LinStable.split park (by tfast) (by tfast) ?_ ?_
  · intro s t seg low
    have i := seg.trans sub
    refine price.bound ⟨_, _, _, i.trans Slots.span_d, Jib.smooth.mono i, hy.mono seg, ?_⟩
      .rfl (fun _ hr => ⟨(i hr).1, low hr⟩)
    exact fun _ hr => Passages.locked (i hr) (away _ (seg hr)) (pos _ (seg hr)) (low hr)
  · intro s t seg high
    apply LinStable.weaken (M := Guard.tame) _ (by tfast)
    exact zone Shoal.main_inner
      (fun _ hr => ⟨high hr, (Slots.span_d (sub (seg hr))).2⟩)
      (Jib.smooth.mono (seg.trans sub)) (hy.mono seg)
      (fun _ hr => pos _ (seg hr))
      (fun _ hr => Passages.later (sub (seg hr)) (away _ (seg hr)) (pos _ (seg hr)) (high hr))

end

open IV Cadence BufferedCylinder

public theorem protection [HarmCol] :
    WStep (FarApart Hours Slots Jib Atmosphere Guard.Shoal Passages
      Contact NominalLaunch.MainDelivery Main.Phrasing Main.EncorePart GridOK
      ReelClock.Scheduled WindingPlacement.Recorded AppointmentOK) (: Protection) := by
  filter_upwards
  intros
  have price : Price ReelClock.ent park (Params.B inferInstance 874) := by
    rw [ReelClock.Scheduled.entrance]
    exact ((left.trans middle).trans right).mono (by tfast)
  have pre := coastal Slots.early_d (Atmosphere.smooth.mono Slots.early_d)
    (fun _ _ => Passages.early)
  have post := coastal Slots.span_d Jib.smooth (fun _ _ => Passages.post)
  refine ⟨pre, post, ?_⟩
  intro a b y sub hy start
  have pos (r) (hr : r ∈ uIcc a b) : 0 < Rooms.d r (y r) := by
    have h := uIcc_subset_uIcc_left hr
    have := beacon_lower (post.holds (h.trans sub) (hy.mono h))
      (le_of_lt start) le_rfl (by norm_num)
    exact lt_trans (by norm_num) this
  apply LinStable.weaken (M := Guard.large 876.5 ^ 2) _ (by tfast)
  rw [sq]
  refine LinStable.split onset (by tfast) (by tfast) ?_ ?_
  · intro s t seg lo
    exact stay price (seg.trans sub) (hy.mono seg)
      (fun _ hr => pos _ (seg hr)) (fun _ hr => .inl (lo hr))
  · intro s t seg hi
    by_cases hit : ∃ r ∈ uIcc s t, y r ∈ hearth r
    · obtain ⟨r, hr, h⟩ := hit
      exact (Contact.hit (fun _ h => ⟨hi h, (Slots.span_d (sub (seg h))).2⟩)
        (hy.mono seg) hr h).1
    exact stay price (seg.trans sub) (hy.mono seg)
      (fun _ hr => pos _ (seg hr)) (fun r hr => .inr fun h => hit ⟨r, hr, h⟩)

end PressureFeedback.Cage

/-!
## Protected flow

From nominal protection:
Peano for existence, stable sector implies smooth flow,
flow jet at coreWidth using displacement width B=[−877.5].
Spatial jet call; flow chart
for volume and quantitative first derivatives.
-/

namespace PressureFeedback.Cage

open Analysis.AsymptoticField HarmonicTransfer Guard Set ChamberPackets Function Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise
section
variable [Scale]

variable {v : Guard.Wind} {a b : 𝓡} {M : ℝ}

theorem jacobian
    (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ)) (sol : ∀ t ∈ uIcc a b, cdiv univ (v t) = 0)
    {S} (ho : IsOpen S) (stable : ∀ z ∈ S, StableFlow v a b z) {x} (hx : x ∈ S)
    (one : 1 ≤ M) (lin : LinStable (clin v (fun t => cflow v a t x)) a b M) :
    (jacobianWithin univ (cflow v a b) x).det = 1 ∧ ‖jacobianWithin univ (cflow v a b) x‖ ≤ M := by
  have start : cflow v a a = id := funext fun _ => cflow_self
  have reg : RegularOn (uncurry (cflow v a)) (uIcc a b ×ˢ S) :=
    (RegOn.cflow hv ordConnected_uIcc).comp (f := fun p => (a, p)) ((RegularOn.const a).prod .id)
      (fun _ hp => ⟨left_mem_uIcc, hp.1, (stable _ hp.2).left hp.1⟩)
  have ch := RegOn.chart hv reg ho
    (fun _ h => ((stable _ h).good hv).traj.deriv)
  constructor
  · rw [ch.det_eq ordConnected_uIcc hx (fun _ h => congrFun (sol _ h) _)
      left_mem_uIcc right_mem_uIcc, start, jacobianWithin_id, Matrix.det_one]
  refine (Matrix.norm_le_iff (zero_le_one.trans one)).mpr fun i j => ?_
  have h := lin.end_bound (ch.jacobian ordConnected_uIcc hx (asymptoticUnitVec j))
  rw [jacobianWithin, Matrix.of_apply, dirDerivWithin, fderivWithin_univ]
  refine (norm_le_pi_norm _ _).trans ?_
  simpa [start, asymptoticUnitVec, Pi.norm_single] using h

wvariable Guard.Shoal

variable [FarApart]

lemma sector {I} (ord : I.OrdConnected) (D : I ⊆ Guard.dSpan)
    (prot : Protected v I) (smooth : RankOneShear.Smooth I v)
    (sol : ∀ t ∈ I, cdiv univ (v t) = 0)
    (jet : ∀ t ∈ I, ∀ x, JetBound (closedBall 0 (Guard.micro 877.3)) (v t) x (Guard.large 877.3))
    (ha : a ∈ I) (hb : b ∈ I)
    (one : 1 ≤ M) (price : M ≤ Guard.large 877)
    {S} (sub : S ⊆ high a) (so : IsOpen S)
    (lin : ∀ {y}, uIcc a b ⊆ I → CTraj v y (uIcc a b) → y a ∈ S →
      LinStable (clin v y) a b M) : GoodSector v a b S M := by
  have arc := ord.uIcc_subset ha hb
  have hv := (smooth.mono arc).joint
  have stable x (hx : x ∈ S) : StableFlow v a b x := by
    obtain ⟨y, hy, e⟩ := NearlyInternalOn.exists_traj hv.ni (fun _ h z => (jet _ (arc h) z).norm) x
    exact ⟨y, hy, e, M, lin arc hy (e.symm ▸ hx)⟩
  have good x hx := (stable x hx).good hv
  have calm x (hx : x ∈ S) := lin arc (good x hx).traj (by simpa)
  have jac x hx := jacobian hv (fun _ h => sol _ (arc h)) so stable hx one (calm x hx)
  refine ⟨so, ?_, fun h => good _ h, fun h => stable _ h,
    fun h => (jac _ h).1, fun h => (jac _ h).2, ?_⟩
  · intro x hx; simpa using prot.holds arc (good _ hx).traj
  intro x hx
  have hy := (good _ hx).traj
  have clock := D.trans dSpan_life
  have len := Guard.clock_span (clock hb) (clock ha)
  have free := zero_le_one.trans one
  have narrow : Guard.micro 877.5 ≤ Guard.micro 877.3 := by tfast
  have map : PositiveOrderJetBound (closedBall 0 coreWidth) (cflow v a b) x
      (closedBall 0 (Guard.micro 877.5)) := by
    rw [← show cflow v a a x = x from cflow_self]
    refine CFlowJetTheory.spatial hv hy (calm _ hx) (by tfast) (by tfast) narrow
      (fun _ h => (jet _ (arc h) _).map.mono (fun _ h => mem_closedBall_zero_iff.mpr h)) ?_ ?_
    · exact (mul_le_mul_of_nonneg_right price (by tfast)).trans (by tfast)
    have h := mul_le_mul len price free zero_le_one
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by tfast))
      (by tfast)).trans (by tfast)
  have fee : Guard.large 877.3 ≤ Guard.large 877.7 := by tfast
  constructor
  · refine (map.mono ?_).cjet ?_
    · exact fun _ h => (mem_closedBall_zero_iff.mp h).trans (by tfast)
    have h := hy.ni.norm_sub_le' hy.deriv (fun _ h => (jet _ (arc h) _).norm)
    rw [cflow_self] at h
    have k := Shoal.main_small (D ha) (lt_trans (by norm_num) (show 0.004 < _ from sub hx))
    rw [← sub_add_cancel (cflow v a b x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (h.trans ((mul_le_of_le_one_left (by tfast) len).trans fee))
      (k.trans (by tfast)))
  exact ((jet _ hb _).comp (map.mono (closedBall_subset_closedBall narrow))).mono fee

end

public theorem east :
    WStep (FarApart Hours Slots Guard.Shoal Atmosphere Jib Protection) (: East) := by
  filter_upwards
  intros
  have sub a : collar a ⊆ high a := fun _ h => h.1
  have op a (h : a ∈ Guard.dSpan) : IsOpen (collar a) := isOpen_Ioo.preimage (continuous_seal h)
  have one : 1 ≤ Guard.tame := by tfast
  have cheap : Guard.tame ≤ Guard.large 877 := by tfast
  constructor
  · intro a b ha hb
    refine sector ordConnected_Icc Slots.early_d Protection.early
      (Atmosphere.smooth.mono Slots.early_d)
      (fun _ h => Atmosphere.sol (Slots.early_d h)) ?_
      ha hb one cheap (sub _) (op _ (Slots.early_d ha)) Protection.early.collar
    intro t h x
    exact ((Atmosphere.jet (Slots.early_d h) x).mono_set
      (closedBall_subset_closedBall (by tfast))).mono (by tfast)
  intro a b ha hb
  have d := Slots.span_d ha
  exact ⟨sector ordConnected_Icc Slots.span_d Protection.late Jib.smooth
      (fun _ => Jib.sol) (fun _ => Jib.jet) ha hb one cheap (sub _) (op _ d) Protection.late.collar,
    sector ordConnected_Icc Slots.span_d Protection.late Jib.smooth
      (fun _ => Jib.sol) (fun _ => Jib.jet) ha hb (one.trans cheap) le_rfl .rfl
      (isOpen_Ioi.preimage (continuous_seal d)) Protection.high⟩

end PressureFeedback.Cage

/-!
## Booking raw flow

Use smooth lifting with support on a very large compact set
(containing all moderate points) so as to represent the field
everywhere in Col. Then smooth representative of the flow through
the sector by stability (switch model to Euclidean representatives).
-/

namespace PressureFeedback.Cage

open Analysis.AsymptoticField HarmonicTransfer Guard Set ChamberPackets Function
open scoped ContDiff

section
variable [Scale]

lemma compactRep {f : 𝓡 × CEu 3 → CEu 3} {U}
    (hU : OpenRep U) (h : RegularOn f U) :
    ∃ g, SMRepOn g f U ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧ (Ev i, HasCompactSupport (g i)) := by
  have tiny {x : RepresentativeSequence (ℝ × R3)} (r : Rapid x) : Ev i, ‖x i‖ < 1 := by
    simpa using (r (-1)).lt_scalePower (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨r, p, rapid, _⟩ := NClosed.saturateRapid (NClosed.const True) (fun _ => trivial)
  let K i := Metric.closedBall (0 : ℝ × R3) (1 / r i)
  have all (z : 𝓡 × CEu 3) : z ∈ shadow K := by
    obtain ⟨x, hx⟩ := exists_represents z
    refine ⟨x, (tiny (rapid.smul hx.poly)).mono (fun i hi => ?_), hx⟩
    rw [norm_smul, Real.norm_of_nonneg (p i).le] at hi
    exact mem_closedBall_zero_iff.mpr ((le_div_iff₀' (p i)).mpr hi.le)
  obtain ⟨g, hg, d, k⟩ := RegOn.exists_sMRepOn_support h hU K (fun _ _ _ => all _)
  have b : Ev i, support (g i) ⊆ Metric.closedBall 0 (1 + 1 / r i) := by
    refine holds_all.mpr (fun x => holds_imp.mpr (fun hx => ?_))
    obtain ⟨y, hy, near⟩ := k x hx
    exact ((tiny near).and hy).mono fun i h => mem_closedBall_zero_iff.mpr
      ((norm_le_norm_sub_add ..).trans (add_le_add h.1.le (mem_closedBall_zero_iff.mp h.2)))
  exact ⟨g, hg, d, b.mono fun _ hi =>
    .of_support_subset_isCompact (isCompact_closedBall ..) hi⟩

lemma book {v : Guard.Wind} {l r} (len : l ≤ r)
    (smooth : RankOneShear.Smooth (Icc l r) v) {S}
    (stable : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, ∀ x ∈ S a, StableFlow v a b x) :
    ∃ V, Captain V v (Icc l r) S := by
  obtain ⟨p, q, sub, h⟩ := smooth.slab len
  have reg : RegularOn (uncurry (CEu.field v)) (Ioo p q ×ˢ univ) :=
    CEu.ofVc_smooth.regOn.after (h.comp (CEu.adapter _) (fun _ h => ⟨h.1, trivial⟩))
  obtain ⟨g, lift, d, k⟩ := compactRep ((OpenRep.Ioo ..).prod .univ) reg
  let V i := curry (g i)
  have vc : Ev i, CompleteVelocity ∞ (V i) univ := k.mono fun i h => by
    obtain ⟨B, hB⟩ := h.exists_bound_of_continuous (d i).continuous
    exact CompleteVelocity.of_bound (by simp) le_rfl ordConnected_univ (cxOn_of_contDiff (d i))
      (fun _ _ _ _ => ⟨B, fun _ _ _ => hB _⟩)
  refine ⟨V, (k.and vc).mono (fun i h => ⟨d i, h⟩), ?_, ?_⟩
  · intro T t ht hT
    exact lift.comp ((SMRepOn.const hT).prodMk SMRepOn.id) (fun _ _ => ⟨sub ht, trivial⟩)
  intro A B a b ha hb hA hB
  rw [← CEu.flows]
  have flow := SMRepOn.cflow lift (V := V) ordConnected_Ioo (vc.mono fun i h => ⟨h, d i⟩)
  exact flow.comp ((SMRepOn.const hA).prodMk ((SMRepOn.const hB).prodMk SMRepOn.id))
    (fun _ hx => ⟨sub ha, sub hb, CEu.stability (stable _ ha _ hb _ hx)⟩)

end

public theorem ship :
    WStep (Hours Slots Atmosphere Jib East) (Ship : Tickets) := by
  filter_upwards
  intros
  obtain ⟨V, e⟩ := book Slots.start.le (Atmosphere.smooth.mono Slots.early_d)
    (fun _ ha _ hb _ => (East.early ha hb).stable)
  obtain ⟨W, p⟩ := book (Slots.ent_onset.trans Slots.onset_fin).le Jib.smooth
    (fun _ ha _ hb _ => (East.post ha hb).2.stable)
  let : Ship := ⟨V, W⟩
  exact ⟨this, e, p⟩

end PressureFeedback.Cage

end OAI.MathematicalPhysics.NavierStokes
