module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CanRead
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Aligned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Identities for the augmented equations

* closure of the linearized equations (over ℝ), including linear
  combinations, time shifts and change of representative;
* corresponding identities for observing the variation: the aligned
  metric, its cusp-regularized tail and snapshot slices;
* some consequences of the host assumptions for the pulled-back
  wave coefficients, including the barrier condition.

For the local models and the work on repeated readings underlying
these operations see Chart, Law, Motion in Proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- Uniform API assumptions, some stronger than necessary

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
public section
noncomputable section

open scoped Source.Config

open Set
open Source (Config)

variable {c : Config}

open ER.Probe -- internal

open Aug.Jet -- internal

theorem work_working : Working c (work c) := /-impl-/ by
  unfold Working work workHi; omega

theorem workHi_working : Working c (workHi c) := /-impl-/ by
  unfold Working workHi; omega

namespace Play

variable {p : Play c}

theorem Reg.shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {j} {x : Run c E} (h : p.Reg I j x)
    (hp : p.Host) (m : ℤ) (ht : ∀ t ∈ J, t + m*p.L ∈ I) :
    p.Reg J j (x.shift (m*p.L)) := /-impl-/ by
  have hr := tr_reg hp.stage m ht h
  rwa [tr_eq hp.solves.periodic] at hr

theorem Host.window (hp : p.Host) (free : Bool) : p.Window free 0 p.L := /-impl-/
  ⟨by simp, fun _ => rfl⟩

variable {free : Bool} {I J : Set ℝ} [c.Ready]

namespace LinWith

variable {u v : Feed ℝ} {x y : Run c ℝ}

omit [c.Ready] in
theorem mono (h : p.LinWith free I u x) (hs : J ⊆ I) :
    p.LinWith free J u x := /-impl-/
  ⟨h.reg.mono hs, h.wave.mono (Play.lab_restrict hs), fun _ ht => h.slots _ (hs ht)⟩

omit [c.Ready] in
theorem change_feed (h : p.LinWith free I u x)
    (hs : u.speed = v.speed) (hf : EqOn u.force v.force (p.lab I)) :
    p.LinWith free I v x := /-impl-/ by
  refine ⟨h.reg, h.wave.trans hf, fun t ht => ?_⟩
  change HasDerivAt _ (Source.linVelocity p.par.base p.g x.g p.rates v.speed t
    (p.slots t) (x.slots t)) _
  rw [← hs]; exact h.slots t ht

theorem shift (h : p.LinWith free I u x) (hp : p.Host)
    (m : ℤ) (ht : ∀ t ∈ J, t + m*p.L ∈ I) :
    p.LinWith free J (u.shift (m*p.L)) (x.shift (m*p.L)) := /-impl-/ by
  have hper := hp.solves.periodic
  have hr := h.reg.shift hp m ht
  refine ⟨hr, fun z hz => ?_, fun t hy => ?_⟩
  · change LRes p free p.g (ER.shift (m*p.L) x.g) z = _
    rw [L_tr hper hp.stage hp.settings.periodic]
    exact LWave h (tr_lab hp.stage m ht (by rwa [tr_eq hper]))
  · have he := tr_LV hp.settings.periodic m u x t
    rw [tr_eq hper] at he
    have hs := smoothBase hp.settings
    rw [(host_base hp J).LE hs _ hr hy, he, ← (host_base hp I).LE hs u h.reg (ht _ hy)]
    exact HasDerivAt.comp_add_const _ _ (h.slots _ (ht _ hy))

-- begin internal

private lemma congr_aux (h : p.LinWith free I u x)
    (hp : p.Host) (hr : p.CanRead free I) (hu : UniqueDiffOn ℝ I)
    (hd : UniqueDiffOn ℝ (p.slab I)) (hs : p.Same I x y) (hy : p.Reg I c.W y) :
    p.LinWith free I u y := by
  have B := host_base hp I
  refine ⟨hy, fun z hz => ?_, fun _ ht => ?_⟩
  · change LRes p free p.g y.g z = _
    rw [(reads_host hp hr).lin_congr B.g3 B.ok.temporal hz (B.lab_unique hd)
      (hy.g.lower (three c)) (h.reg.g.lower (three c)) hs.g.symm, LWave h hz]
  · rw [← B.L_congr (smoothBase hp.settings) h.reg hy hs hd ht]
    exact derivEq hu ht hs.slots (h.slots _ ht)
      ((hy.slots _ ht).diff (by budget c []))

-- end internal

theorem congr {a b : ℝ} (h : p.LinWith free (Icc a b) u x)
    (hp : p.Host) (hr : p.CanRead free (Icc a b)) (hab : a < b)
    (hs : p.Same (Icc a b) x y) (hy : p.Reg (Icc a b) c.W y) :
    p.LinWith free (Icc a b) u y := /-impl-/
  h.congr_aux hp hr (uniqueDiffOn_Icc hab) (hp.stage.lip_Icc hab).uniqueDiffOn hs hy

/-- Change representative on an open lower interval. -/
theorem congr_open (h : p.LinWith free I u x)
    (hp : p.Host) (ho : IsOpen I) (hl : IsLowerSet I)
    (hs : p.Same I x y) (hy : p.Reg I c.W y) :
    p.LinWith free I u y := /-impl-/
  h.congr_aux hp (fun _ _ _ ht _ _ hz => hl hz.2 ht) ho.uniqueDiffOn
    (hp.stage.lip.uniqueDiffOn.inter (ho.preimage (continuous_apply 0))) hs hy

theorem zero (hp : p.Host) (free : Bool) (I : Set ℝ) :
    p.LinWith free I 0 0 := /-impl-/ by
  refine mono ?_ (subset_univ _)
  have b := host_base hp univ
  have hR := reads_host hp (canRead_univ p free)
  refine ⟨Play.Reg.zero, fun _ hz => hR.lin_zero b.g3 b.ok.temporal hz, fun _ ht => ?_⟩
  rw [b.L_zero (smoothBase hR.settings) ht]
  exact hasDerivAt_const _ 0

variable (hx : p.LinWith free I u x)
include hx

-- begin internal

private theorem combo (hy : p.LinWith free I v y) (hp : p.Host) (hr : p.CanRead free I)
    (r s : ℝ) :
    p.LinWith free I (r • u + s • v) (r • x + s • y) := by
  have b := host_base hp I
  have fx := hx.reg.smul r
  have fy := hy.reg.smul s
  refine ⟨fx.add fy, fun z hz => ?_, fun _ ht => ?_⟩
  · change LRes p free p.g (r • x.g + s • y.g) z = _
    rw [(reads_host hp hr).combo b.g3 b.ok.temporal hz
      (hx.reg.g.lower (three c)) (hy.reg.g.lower (three c)), LWave hx hz, LWave hy hz]
    rfl
  · have hs := smoothBase hp.settings
    rw [b.L_add hs _ _ fx fy ht, b.L_smul hs _ _ hx.reg ht, b.L_smul hs _ _ hy.reg ht]
    exact ((hx.slots _ ht).const_smul r).add ((hy.slots _ ht).const_smul s)

-- end internal

theorem add (hy : p.LinWith free I v y) (hp : p.Host) (hr : p.CanRead free I) :
    p.LinWith free I (u+v) (x+y) := /-impl-/ by
  simpa using combo hx hy hp hr 1 1

theorem sub (hy : p.LinWith free I v y) (hp : p.Host) (hr : p.CanRead free I) :
    p.LinWith free I (u-v) (x-y) := /-impl-/ by
  simpa [sub_eq_add_neg] using combo hx hy hp hr 1 (-1)

theorem smul (hp : p.Host) (hr : p.CanRead free I) (z : ℝ) :
    p.LinWith free I (z • u) (z • x) := /-impl-/ by
  simpa using combo hx hx hp hr z 0

end LinWith

namespace Host

variable (hp : p.Host) {u v : Feed ℝ} {x y : Run c ℝ}
include hp

theorem linSnap_shift (m : ℤ) (u : Feed ℝ) (x : Run c ℝ) (t : ℝ) :
    p.linSnap (u.shift (m*p.L)) (x.shift (m*p.L)) t = p.linSnap u x (t + m*p.L) := /-impl-/ by
  have he := tr_linSnap p m u x t
  rwa [tr_eq hp.solves.periodic] at he

theorem linSnap_congr {a b : ℝ} (hab : a < b)
    (hu : Source.Valid u.profile)
    (hs : u.speed = v.speed) (hv : u.profile = v.profile)
    (hx : p.Reg (Icc a b) c.W x) (hy : p.Reg (Icc a b) c.W y)
    (he : p.Same (Icc a b) x y) {t} (ht : t ∈ Icc a b) :
    Snap.Agree (p.slice t) (p.linSnap u x t) (p.linSnap v y t) := /-impl-/ by
  have B := host_base hp (Icc a b)
  have hd := (hp.stage.lip_Icc hab).uniqueDiffOn
  have vv : Source.Valid v.profile := hv ▸ hu
  have eq : EqOn (p.linTail u x) (p.linTail v y) (p.slab (Icc a b)) := by
    intro z hz
    rw [(B.LT_eq hu hx hz).self_of_nhds, (B.LT_eq vv hy hz).self_of_nhds]
    simp only [Jet.LT, Pi.sub_apply, LC, LA]
    rw [hv, show u.rates = v.rates from hs, LG_congr he hz,
      LG_congr he (B.focus_mem hz.2), he.slots hz.2]
  refine ⟨he.slots ht, fun w hw => ?_⟩
  have hz := slab_in p hw ht
  exact Prod.ext (eq hz) (DFunLike.congr_fun
    (fderiv_unique (B.linTail_one hu hx hz) (B.linTail_one vv hy hz) hd hz
      (eventually_mem_nhdsWithin.mono fun _ hm => eq hm)) (axis (X 4) 0))

section

variable (hu : Source.Valid u.profile) (hx : p.Reg I c.W x) {t} (ht : t ∈ I)
include hu hx ht

theorem linSnap_add (hv : Source.Valid v.profile) (hy : p.Reg I c.W y) :
    Snap.Agree (p.slice t) (p.linSnap (u+v) (x+y) t)
      (p.linSnap u x t + p.linSnap v y t) := /-impl-/ by
  have b := host_base hp I
  refine ⟨rfl, fun w hw => ?_⟩
  have hz := slab_in p hw ht
  have he := b.LT_eq (u := u+v) (hu.add hv) (hx.add hy) hz
  rw [b.LT_add hu hv] at he
  have he' := he.trans ((b.LT_eq hu hx hz).add (b.LT_eq hv hy hz)).symm
  exact Prod.ext he'.self_of_nhds ((pd_congr 0 he').trans
    (pd_add 0 (b.linTail_one hu hx hz) (b.linTail_one hv hy hz)))

theorem linSnap_smul (z : ℝ) :
    Snap.Agree (p.slice t) (p.linSnap (z • u) (z • x) t) (z • p.linSnap u x t) := /-impl-/ by
  have b := host_base hp I
  refine ⟨rfl, fun w hw => ?_⟩
  have hz := slab_in p hw ht
  have he := b.LT_eq (u := z • u) (hu.smul z) (hx.smul z) hz
  rw [b.LT_smul hu] at he
  have he' := he.trans ((b.LT_eq hu hx hz).const_smul z).symm
  have hd := pd_smul 0 (differentiableAt_const z) (b.linTail_one hu hx hz)
  rw [pd_const, zero_smul, zero_add] at hd
  exact Prod.ext he'.self_of_nhds ((pd_congr 0 he').trans hd)

theorem linSnap_sub (hv : Source.Valid v.profile) (hy : p.Reg I c.W y) :
    Snap.Agree (p.slice t) (p.linSnap (u-v) (x-y) t)
      (p.linSnap u x t - p.linSnap v y t) := /-impl-/ by
  have h := hp.linSnap_add hu hx ht (v := (-1 : ℝ) • v) (hv.smul _) (hy.smul (-1))
  have h' := hp.linSnap_smul hv hy ht (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg] at h h'
  exact ⟨rfl, fun _ hw => (h.2 hw).trans
    ((congrArg (_ + ·) (h'.2 hw)).trans (sub_eq_add_neg _ _).symm)⟩

end

theorem linSnap_zero (t : ℝ) :
    Snap.Agree (p.slice t) (p.linSnap 0 0 t) 0 := /-impl-/ by
  simpa using hp.linSnap_smul (u := 0) Source.Valid.zero (Play.Reg.zero (I := univ)) (mem_univ t) 0

end Host

end Play

namespace Play
open StableAttractors.Extensions

variable {p : Play c} [c.Ready]

theorem Periodic.eqn (h : p.Periodic) (hs : p.Valid) (hp : p.Settings) :
    Cyl.Periodic p.eqn p.L := /-impl-/
  eqn_per h hs hp

theorem Periodic.alignedEqn (h : p.Periodic) (hs : p.Valid) (hp : p.Settings) :
    Cyl.Periodic p.alignedEqn p.L := /-impl-/
  aligned_per h hs hp

-- begin internal

private lemma mid_one (c : Config) [c.Ready] : 1 ≤ (mid c : ℕ∞) := by
  budget c []

-- end internal

open Wave

/-- Aligned principal symbol recovered from the aligned metric. -/
theorem Solves.aligned_prin (h : p.Solves) {x} (hx : x ∈ p.D) :
    p.alignedEqn.prin x = wpOf (p.aligned x) := /-impl-/ by
  have ht := h.sol.ok.temporal _ (lab_in p (z := x) ⟨hx, trivial⟩)
  have hc : Ray.ChartAt 0 p.phi x := h.charts.phi_chart (mid_one c) x
  exact wpOf_invChange ht (changeJet_time hc.reg.diff1 hc.time) hc.det

theorem Solves.alignedEqn_reg (h : p.Solves) (hs : p.Valid) (hp : p.Settings) :
    COn (4*c.W : ℕ) p.alignedEqn p.D := /-impl-/ by
  intro x hx
  have hz := lab_in p (z := x) (I := univ) ⟨hx, trivial⟩
  have hm : p.phi x ∈ Cyl.tube 1 :=
    h.charts.domain_subset hs (Set.mem_image_of_mem _ hx)
  have hk : ((4*c.W : ℕ) : ℕ∞)+2 ≤ mid c := by
    budget c []
  have hφ := (h.charts.phi_reg x).lower hk
  have hr : CAt (4*c.W : ℕ) p.eqn (p.phi x) :=
    ER.Frozen.eWave_cAt ((h.reg.g _ hz).lower hk) (h.sol.ok.temporal _ hz)
      ((freeze_data hs hp p.g hm).lower le_top)
  exact Coeff.cAt_pull (chain (hφ.lower le_self_add) hr)
    (cAt_invChange hφ (h.charts.phi_det (mid_one c) x).ne')

theorem Solves.alignedEqn_good (h : p.Solves) (hs : p.Valid) (hp : p.Settings)
    {x} (hx : x ∈ p.D) : (p.alignedEqn x).p.Good := /-impl-/ by
  change (p.alignedEqn.prin x).Good
  rw [h.aligned_prin hx]
  exact (h.aligned_temporal hx).temporal.wpOf_good

theorem Solves.aligned_barrier (h : p.Solves) {x} (hx : x ∈ p.D)
    {S : Set (X 4)} (hb : Barrier S (p.aligned x) x) :
    Barrier S (p.alignedEqn.prin x).metric x := /-impl-/ by
  obtain ⟨f, hd, hf, hv⟩ := hb
  have ht := (h.aligned_temporal hx).temporal
  rw [h.aligned_prin hx]
  exact ⟨f, hd, hf, fun _ hw => hv _ (ht.wpOf_timelike.mp hw)⟩

theorem Solves.barrier (h : p.Solves) (hs : p.Valid) (hp : p.Settings)
    (ho : p.Out false) {x} (hx : x ∈ frontier p.D) :
    Barrier p.D (p.alignedEqn x).p.metric x := /-impl-/ by
  obtain ⟨δ, hδ, hg⟩ := ho
  let I := ({x 0} : Set ℝ)
  have hok : p.Ok I := h.sol.ok.mono (subset_univ I)
  have hpose : HasDerivAt p.pose (p.velocity (x 0)).pose (x 0) :=
    (h.sol.slots _ trivial).fst_val.fst_val
  apply h.aligned_barrier (hs.closed.frontier_subset hx)
  exact hg (x 0) p rfl (fun _ => rfl) hok
    (h.sol.reg.mono (subset_univ I)) hpose
    (by intros; simpa) x hx rfl

theorem Solves.tail_reg (h : p.Solves) (hs : p.Valid) (hf : p.feed.Good c) :
    COn (mid c) p.tail p.D := /-impl-/
  fun _ hz => (solves_base hs hf h univ).tail_reg ⟨hz, trivial⟩

theorem Solves.linTail_reg (h : p.Solves) (hs : p.Valid) (hf : p.feed.Good c)
    {k : ℕ} {u x} (hu : Source.Valid u.profile) (hk : k + 1 ≤ mid c)
    {I} (hx : p.Reg I k x) : COn k (p.linTail u x) (p.slab I) := /-impl-/
  fun _ hz => (solves_base hs hf h I).linTail_reg hu hx hk hz

namespace Host
variable (hp : p.Host)
include hp

theorem tail_reg : COn (mid c) p.tail (p.slab univ) := /-impl-/
  fun _ hz => hp.solves.tail_reg hp.stage hp.feed _ hz.1

theorem linG_reg {x} {k : ℕ} (hk : k + 1 ≤ mid c)
    {I} (hx : p.Reg I k x) : COn k (p.linG x) (p.slab I) := /-impl-/
  fun _ hz => (host_base hp I).linG_reg hx hk hz

theorem linTail_reg {u x} (hu : Source.Valid u.profile) {I} (hx : p.Reg I c.W x) :
    COn c.W (p.linTail u x) (p.slab I) := /-impl-/
  hp.solves.linTail_reg hp.stage hp.feed hu (by budget c []) hx

theorem linG_zero {y} (hy : y ∈ p.D) :
    p.linG 0 y = 0 := /-impl-/ by
  rw [((host_base hp univ).LG_eq (Play.Reg.zero (k := 0)) ⟨hy, trivial⟩).self_of_nhds]
  simpa using LG_smul p 0 0 y

theorem linG_shift (m : ℤ) (x : Run c ℝ) :
    p.linG (x.shift (m*p.L)) = ER.shift (m*p.L) (p.linG x) := /-impl-/ by
  funext y
  have h := tr_linG p (m*p.L) x y
  rw [tr_eq hp.solves.periodic] at h
  exact h

variable {I : Set ℝ} {x x' : Run c ℝ} {y : X 4} (hx : p.Reg I c.W x) (hy : y ∈ p.slab I)
include hx hy

theorem linG_smul (z : ℝ) :
    p.linG (z • x) y = z • p.linG x y := /-impl-/ by
  have b := host_base hp I
  rw [(b.LG_eq (hx.smul z) hy).self_of_nhds, (b.LG_eq hx hy).self_of_nhds, LG_smul]

theorem linG_add (hx' : p.Reg I c.W x') :
    p.linG (x+x') y = p.linG x y + p.linG x' y := /-impl-/ by
  have b := host_base hp I
  rw [(b.LG_eq (hx.add hx') hy).self_of_nhds, (b.LG_eq hx hy).self_of_nhds,
    (b.LG_eq hx' hy).self_of_nhds, LG_add]

theorem linG_congr (hx' : p.Reg I c.W x') (h : p.Same I x x') :
    p.linG x y = p.linG x' y := /-impl-/ by
  have b := host_base hp I
  rw [(b.LG_eq hx hy).self_of_nhds, (b.LG_eq hx' hy).self_of_nhds, LG_congr h hy]

end Host

theorem Periodic.snap (h : p.Periodic) (hs : p.Valid) (hf : p.feed.Good c) :
    Function.Periodic p.snap p.L := /-impl-/ by
  intro t
  have he := tr_snap p 1 t
  rw [tr_eq h, Int.cast_one, one_mul] at he
  exact he.symm

open ER

omit [c.Ready]

-- begin internal

private lemma reads_full (hv : p.Valid) (hs : p.Settings)
    {D} (hsmall : D ⊆ Cyl.tube 1) (hinside : repeatSet p.L p.inside ⊆ D) :
    Reads p D false :=
  ⟨hv, hs, hsmall, fun _ _ _ _ _ _ hy => hinside hy.1⟩

-- end internal

theorem derivative_law (hv : p.Valid) (hs : p.Settings)
    {D} (hsmall : D ⊆ Cyl.tube 1)
    -- i.e., the repeatSet is in D
    (hinside : {y | ∃ m : ℤ, ∃ x ∈ p.inside, y = x + X.cons (m*p.L) 0} ⊆ D)
    {f : ℝ → TenF} (h : ∀ x ∈ D, CAt 3 (Function.uncurry f) (0, x))
    (ht : ∀ x ∈ D, Temporal (unpack (f 0 x))) {x} (hx : x ∈ D) :
    HasDerivAt (fun t => p.law.F (f t) x)
      (p.law.linF (f 0) (fun y => deriv (fun t => f t y) 0) x) 0 := /-impl-/ by
  have e := ((reads_full hv hs hsmall hinside).response
    (fun _ hy => carries_variation 1 (h _ hy)) ht hx).delta
  simp only [smul_eq_mul, mul_one] at e
  exact e

/-- Joint regularity of the readings/metric jet supplied as input
to the local equation. `p` sets the channels and lab domain; we may
plug in a different field family. -/
theorem input_joint {k : ℕ∞} (hv : p.Valid) (hs : p.Settings) (hc : p.Charts k)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → TenF}
    (hr : ∀ x ∈ p.domain, CAt 3 (Function.uncurry f) (0, x))
    (ht : ∀ x ∈ p.domain, Temporal (unpack (f 0 x))) {x} (hx : x ∈ p.domain) :
    CAt 1 (fun z => (p.law.freeze (f z.1)).input (f z.1) z.2) (0, x) := /-impl-/ by
  have hR : Reads p p.domain false := by
    refine reads_full hv hs (hc.domain_subset hv) ?_
    rintro _ ⟨m, w, hw, rfl⟩
    exact (hc.domain_shift hv m).mpr ((Charts.lab _).mp (interior_subset hw.1)).1
  have hf (x) (hx : x ∈ p.domain) : Carries 2 0 x f (f 0) (variation 0 f) :=
    carries_variation 0 (hr x hx)
  exact (input (hf _ hx) (hR.freeze hf ht hx)).reg

end Play

open ER

theorem derivative_input {f : ℝ → TenF} {s : ℝ → Frozen} {x}
    (h : CAt 3 (Function.uncurry f) (0, x))
    (hs : CAt 1 (Function.uncurry fun t => (s t).data) (0, x)) :
    let v y := deriv (fun t => f t y) 0
    HasDerivAt (fun t => (s t).input (f t) x)
      (Inp.mk (v x) (grad4 v x) (hes4 v x) (deriv (fun t => (s t).data x) 0)) 0 := /-impl-/ by
  have e := ((carries_variation (k := 2) 1 h).withData (aux := fun t => (s t).data)
    ⟨hs, rfl, test_D hs⟩).delta
  simp only [smul_eq_mul, mul_one] at e
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
