module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.PersistAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Ray
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Bend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.PacketProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- end internal

/-!
# Reacceptance after surgical perturbations

Main result `Stock.restore` (Stock.2).

Strategy: metric contrast (+ exterior C¹ convergence) gives ray comparison.
For linearized ray-flow comparison:

* Mild: metric Hessian integral small.
* Sharp: polarization of Hessian packets down to just below the inner
  horizon; on the exterior, where there may be a constraint defect, we
  first re-establish vanishing of the constraint throughout the
  high-oscillation region, using the base radial certificate/ray barrier.

We can then use weak station persistence and escape transfer. Fixed
period; weak comparison is recentered by periods.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false

open Cyl ER

-- begin internal

section

open scoped Accelerate
open Set Filter Topology Ray

structure Plan (c : Source.Config) (b : Background) (g : ℋ (Side → TenF)) (m : ℋ Mark)
    (K : Scale) : Prop extends Payload c b g m K where
  old : b.Good c

namespace Plan
open StableAttractors.Extensions
open scoped Dominance VDom

abbrev pair (g : Side → TenF) : Pair := fun s => tensor (g s)

variable {c : Source.Config} [c.Ready] {b : Background}
  {g : ℋ (Side → TenF)} {m : ℋ Mark} {K : Scale}
  (h : Plan c b g m K)

lemma large (c : Source.Config) [c.Ready] : 1000 ≤ c.M :=
  le_trans (by decide) Source.Config.Ready.large

lemma room (c : Source.Config) [c.Ready] : (100 : ℕ∞) ≤ 4 * c.M := by
  exact_mod_cast (show 100 ≤ 4 * c.M by have := large c; omega)

include h

/-! ## Zeroth-order comparison -/

omit [c.Ready] in
lemma reg (s : Side) {k : ℕ∞} (hk : k ≤ 4 * c.M)
    {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) : UCAt k (g s) x := by
  apply UCAt.of_ev
  evt [h.proposal, hx] with d hx
  exact (d.reg s).lower hk _ hx

omit [c.Ready] in
lemma inner : TubeCv 0 (g .inner) (b.g .inner) := by
  intro x y hc hx
  have hy := hc.mem_closed (tube_closed _) hx
  refine CvJet.of_zero (h.reg _ zero_le hx)
    ((h.old.metric _).lower zero_le _ hy) ?_
  obtain ⟨a, ha, hxy⟩ := Scale.not_lo_iff.mp (h.contrast.power _ _ hx hc)
  have hr := (h.old.geometry.geo.good.good .inner y hy).smooth.continuousAt
  have cv := Cv.perturb_bd (hc.post hr) hxy ha
  refine tendsto_pi_nhds.mpr (Sym2.ind fun i j => ?_)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv i) j

lemma outer : TubeCv 1 (g .outer) (b.g .outer) := by
  intro x y hc hx
  have hy := hc.mem_closed (tube_closed _) hx
  have hm : (1 : ℕ∞) ≤ 4 * c.M := le_trans (by decide) (room c)
  have hj := CvJet.fixed ((h.old.metric .outer).lower hm y hy) hc
  exact ⟨h.reg _ hm hx, hj.reg, fun w hw =>
    Cv.perturb_bd (hj.cv w hw) (h.tiny _ hx w (by exact_mod_cast hw)) (by norm_num)⟩

lemma metric (s : Side) : TubeCv 0 (g s) (b.g s) := by
  cases s
  · exact h.inner
  · exact h.outer.mono zero_le

omit [c.Ready] in
lemma per : Ev (∀ s, Periodic (pair g s) b.L) :=
  h.proposal.mono fun d s x => congrArg unpack (d.per s x)

lemma good : Ev (Cyl.Good (4 * c.M) (pair g)) := by
  refine Cyl.Good.persist ?_ ?_ (h.proposal.mono fun d => d.agree) ?_
  · evt [h.proposal] with d
    intro s x hx
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mp (d.reg s x hx) s(i, j)
  · refine Ev.all fun s x _ => Eventually.of_forall fun y i j => ?_
    exact congrArg (g s y) (Sym2.eq_swap ..)
  intro s t
  obtain ⟨n, hn⟩ := cv_anchor t b.L ⟨_, Ev.all ⟨h.old.pos, le_rfl⟩⟩
  refine ⟨_, hn, b.G, h.old.geometry.geo.good.of_le zero_le, ?_⟩
  intro x y hc hx
  refine ((h.metric s).tensorCv _ _ hc ?_).val.congr_ev ?_
  · simpa only [tube_mem, rad, X.tail_sub, X.tail_cons, sub_zero] using! hx
  · evt [h.per] with p
    exact ((p s).int_mul n _).symm.trans (congrArg _ (sub_add_cancel ..))

lemma side (s : Side) {j : ℕ∞} (hj : j ≤ 100) :
    Ev (GoodSide j s (pair g s)) :=
  h.good.mono fun u => (u.of_le (hj.trans (room c))).side s

lemma oldSide (s : Side) {j : ℕ∞} (hj : j ≤ 100) :
    GoodSide j s (b.G s) :=
  (h.old.geometry.geo.good.of_le (hj.trans (room c))).side s

lemma innerRay : RayCmp (pair g .inner) 0 (b.G .inner) := by
  refine ⟨fun ht hx hx' => (TubeCv.met h.inner ht hx hx').val, ?_⟩
  intro t u t₀ u₀ z z₀ ht hu hz hn hs
  simp only [sub_zero] at ht hu
  obtain ⟨a, ha⟩ := exists_lt (min t₀ u₀)
  obtain ⟨d, hd⟩ := exists_gt (max t₀ u₀)
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hd
  let D := slab (Icc a d)
  have sub : D ⊆ tube 1 := fun _ hx => (slab_mem.mp hx).1
  have con : Robust.MetricContrast K D (pair g .inner) (b.G .inner) := by
    refine ⟨fun p x hx => h.contrast.power p x (hx.mono fun h => sub h), ?_⟩
    intro p
    obtain ⟨w, hw, hh⟩ := h.contrast.node p
    exact ⟨w, hw, fun x hx => hh x (hx.mono fun h => sub h)⟩
  have cf : Continuous (@freq 3) := continuous_len.comp continuous_snd
  have pos : 0 < freq z₀ :=
    (hz.mem_closed (isClosed_eq cf continuous_const) hn).symm ▸ zero_lt_one
  have seg : Ev (Segment (pair g .inner) t u z D) := by
    evt [hs, ht.eventually (Icc_mem_nhds ha.1 hd.1),
        hu.eventually (Icc_mem_nhds ha.2 hd.2)] with hs ht hu
    refine ⟨hs.flows, fun v hv => slab_mem.mpr ⟨hs.stays _ hv, ?_⟩⟩
    exact ordConnected_Icc.uIcc_subset ht hu hv
  obtain ⟨base, cv⟩ := con.segment (slab_compact isCompact_Icc)
    ((h.side .inner (by decide)).mono fun r x hx => r.good x (sub hx))
    (fun x hx => (h.oldSide .inner (by decide)).good x (sub hx))
    ht hu hz (freq_pos.mp pos) seg
  have nd := freq_pos.mp base.flows.freq_pos
  exact ⟨⟨base.flows, fun v hv => sub (base.stays v hv)⟩,
    cv.post (dir_reg nd).continuousAt,
    (cv.post cf.continuousAt).div (hz.post cf.continuousAt) pos.ne'⟩

/-! ## The PDE input

The frozen data see only metric values and (via the constraint channels)
constraints; on the inner side the latter vanish, on the outer side the
channel is off. This gives the wave contraction of metric Hessians. For
the harmonic contraction, vanishing of constraints near a point is also
sufficient.
-/

lemma zeroInside : Ev (∀ x ∈ tube 1, (b.law .inner).C (g .inner) x = 0) := by
  evt [h.proposal, h.side .inner (j := 50) (by decide)] with d w
  exact fun x hx => (h.old.inner_early (d.per _) w.good (d.solved _) d.inner x hx).1

omit h in
lemma repSubset :
    repeatSet b.L (interior (Wave.cyl (ball 1) 0 b.L)) ⊆ tube 1 := by
  rintro _ ⟨n, x, hx, rfl⟩
  have hx : x ∈ tube 1 := (interior_subset hx).2
  simpa only [tube_mem, rad, X.tail_add, X.tail_cons, add_zero] using hx

abbrev freeze (b : Background) (s : Side) (g : Side → TenF) : Frozen :=
  (b.law s).freeze (g s)

lemma auxCv (s : Side) :
    TubeCv 1 (freeze b s g).a (b.frozen s).a := by
  obtain ⟨d, -, hs⟩ := (h.old.piece s).seamed
  have p := Background.cvSettings h.old.reg (p := b.par) (Ev.all fun _ => rfl)
    (fun s => TubeCv.fixed (h.old.reg s).b)
    (fun s => TubeCv.fixed (h.old.reg s).f) s
  exact (p.rep_a hs.aux repSubset (h.metric s).jets le_top).tubeCv.mono
    (le_trans (by decide) (room c))

omit [c.Ready] in
lemma rhsEq (s : Side) (u : Side → TenF)
    (hu : ∀ x ∈ tube 1, (b.law .inner).C (u .inner) x = 0) :
    (freeze b s u).f = (b.par s).f + responseRep 0 b.L (b.par s).cap (u s) := by
  change _ - responseRep 0 b.L (b.par s).constraint ((b.law s).C (u s)) = _
  apply sub_eq_self.mpr
  cases s with
  | inner =>
    obtain ⟨d, -, hs⟩ := (h.old.piece .inner).seamed
    exact (hs.constraint.congr (v := 0) (fun x hx => hu _ (repSubset hx))).trans
      (responseRep_zero ..)
  | outer =>
    rw [h.old.setup.cap.constraint]
    funext x
    simp [responseRep, shift, ER.response]

lemma rhsCv (s : Side) {x : ℋ (X 4)} {y : X 4} (hc : Cv x y) (hy : y ∈ tube 1) :
    Cv ((freeze b s g).f x) ((b.frozen s).f y) := by
  obtain ⟨d, -, hs⟩ := (h.old.piece s).seamed
  change Cv _ ((freeze b s b.g).f y)
  rw [h.rhsEq _ _ h.old.inner_C]
  have hj := hs.cap.cvJet ((h.metric s).jets.sub_low le_rfl repSubset) hc
  have hf := hc.post ((h.old.reg s).f y hy).continuousAt
  exact Cv.congr_ev (hf.add hj.val)
    (h.zeroInside.mono fun hu => (congrFun (h.rhsEq _ _ hu) x).symm)

omit h in
lemma grad_zero {x : X 4} {f : X 4 → X 4} (hx : x ∈ tube 1)
    (hf : ∀ᶠ z in 𝓝[tube 1] x, f z = 0) : grad4 f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_cases hd : DifferentiableAt ℝ f x
    · exact (tube_uniqueDiffOn zero_lt_one x hx).eq hd.hasFDerivAt.hasFDerivWithinAt
        ((hasFDerivWithinAt_const ..).congr_of_eventuallyEq hf (hf.self_of_nhdsWithin hx))
    · exact fderiv_zero_of_not_differentiableAt hd
  funext i
  simp [grad4, pd, this]

def clear (b : Background) (s : Side) (u : TenF) (x : X 4) : Prop :=
  ∀ᶠ z in 𝓝[tube 1] x,
    (b.law s).C (b.g s) z = 0 ∧ (b.law s).C u z = 0

lemma polarized (s : Side)
    {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) {y : X 4} (hc : Cv x y)
    (hj : CvJet 1 (g s) x (b.g s) y)
    (hz : Ev (clear b s (g s) x)) :
    Bend.SymbolCmp (pair g s) x (b.G s) y := by
  have hy := hc.mem_closed (tube_closed _) hx
  have ht := (h.old.piece s).temporal _ hy
  have ha := h.auxCv s _ _ hc hx
  have low : (2 : ℕ∞) ≤ 4 * c.M := le_trans (by decide) (room c)
  have hr := (h.old.metric s).lower low _ hy
  refine Bend.of_frozen ht hj ?_ hr ha ?_ (h.rhsCv _ hc hy) ?_ ?_
  · exact h.reg s low hx 2 le_rfl
  · have e := hc.post ((h.old.reg s).ell _ hy).continuousAt
    exact (tendsto_const_nhds.mul (e.const_mul 2).rexp).mul tendsto_const_nhds
  · change Cv ((b.law s).F (g s) x) ((b.law s).F (b.g s) y)
    rw [h.old.solved _ _ hy]
    refine Cv.congr_ev tendsto_const_nhds ?_
    evt [h.proposal, hx] with d hx
    exact (d.solved _ _ hx).symm
  · have r := Frozen.C_cAt hr ht ha.reg
    have ct : ContinuousAt (grad4 ((b.frozen s).C (b.g s))) y :=
      continuousAt_pi.mpr fun _ =>
        (r.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
    refine (hc.post ct).congr_ev ?_
    evt [hx, hz]
    exact (grad_zero hx (hz.mono fun _ h => h.1)).trans
      (grad_zero hx (hz.mono fun _ h => h.2)).symm

/-! ## Exterior clearance

Use the base radial certificate as a temporal function also for the new
metric, where there's clearance. Tilt test vectors slightly toward the
base normal to pass from one future cone to the other.
-/

omit h in
lemma tilt {A B : Mat 4} (ha : Temporal A)
    {v : X 4} (hv : Future B dtCov v) (ht : v 0 = 1)
    {m : ℝ} (hm : 0 < m) (w : X 4 →L[ℝ] ℝ)
    (speed : ∀ u : X 4, u 0 = 1 → Future A dtCov u → m ≤ -w u)
    {r : ℝ} (hr : 0 < r)
    (err : Mat.bil (r⁻¹ • (A-B)) v v < A.lapse)
    (loss : r * -w A.normal < m) :
    w v < 0 := by
  let u := v + r • A.normal
  have ht' : 1 ≤ u 0 := by
    rw [show u 0 = v 0 + r * A.normal 0 from rfl, ht, ha.normal_zero]
    exact le_add_of_nonneg_right (mul_pos hr (inv_pos.mpr ha.lapse_pos)).le
  have pos : 0 < u 0 := lt_of_lt_of_le zero_lt_one ht'
  rw [Mat.smul_bil, Mat.sub_bil, smul_eq_mul, inv_mul_lt_iff₀ hr] at err
  have fut : Future A dtCov u := by
    refine ⟨?_, by rw [dtCov_dot]; exact pos.le⟩
    simp only [u, Mat.bil_add_left, Mat.bil_add_right,
      Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
    rw [ha.lorentz.symm.bil v A.normal, ha.bil_normal v, ht, ha.normal_unit]
    linarith only [err, hv.1, sq_nonneg r, mul_pos hr ha.lapse_pos]
  have s := speed ((u 0)⁻¹ • u) (inv_mul_cancel₀ pos.ne')
    (fut.smul (inv_pos.mpr pos).le)
  rw [map_smul, smul_eq_mul, ← mul_neg, le_inv_mul_iff₀ pos] at s
  have p := (le_mul_of_one_le_left hm.le ht').trans s
  dsimp only [u] at p
  rw [map_add, map_smul, smul_eq_mul] at p
  linarith only [loss, p]

omit h in
lemma compact_vel {A : ℋ (Mat 4)} {A₀ : Mat 4} (ha : Temporal A₀)
    (hc : Cv A A₀) {v : ℋ (X 4)} (ht : Ev (v 0 = 1)) (hv : Ev (Future A dtCov v)) :
    ∃ z, Cv v z := by
  obtain ⟨C, _, h⟩ := ha.norm_le
  have hv' : Ev (v ∈ Metric.closedBall 0 C) := by
    evt [(hc.prodMk_nhds tendsto_const_nhds).eventually h, ht, hv] with h ht hv
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [dtCov_dot, ht, mul_one] using h v hv
  obtain ⟨z, _, hz⟩ := exists_cv_mem (isCompact_closedBall ..) hv'
  exact ⟨z, hz⟩

abbrev clearance (K : Scale) : ℋ ℝ := K.val ^ (-0.05 : ℝ)
abbrev angle (K : Scale) : ℋ ℝ := K.val ^ (-0.06 : ℝ)

omit [c.Ready] in
lemma error {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    Cv ((angle K)⁻¹ • (b.G .outer x - pair g .outer x)) 0 := by
  have t : K.Bd (-0.08) (g .outer x - b.g .outer x) := h.tiny _ hx [] (by decide)
  have p : Cv ((angle K)⁻¹ • (b.g .outer x - g .outer x)) 0 := by
    refine Scale.Bd.cv_of_neg (K := K) (b := -0.01) ?_ (by norm_num)
    have u : K.Bd 0.06 ((angle K)⁻¹) := by unfold angle; dominance only
    exact (u.smul (by simpa only [neg_sub] using t.neg)).mono (by norm_num)
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp p s(i, j)

omit h in
lemma small {q : ℋ ℝ} {z μ : ℝ} (hq : Cv q z) (hm : 0 < μ) :
    Ev (angle K * q < μ * clearance K) := by
  obtain ⟨C, hC⟩ := exists_gt z
  have p : Ev (q < C) := hq.eventually (gt_mem_nhds hC)
  unfold angle clearance
  vdom [p, hm]

lemma speed {f : X 4 → ℝ} {μ : ℝ}
    (cert : Cert 1 .outer (b.G .outer) univ (b.H .outer) f μ) (hp : Periodic f b.L) :
    Ev (∀ x ∈ tube 1, clearance K < f x - 0.25 → ∀ v : X 4, v 0 = 1 →
      Future (pair g .outer x) dtCov v → fderiv ℝ f x v < 0) := by
  refine ev_tube h.old.pos ?_ ?_
  · evt [h.per] with p
    intro x
    dsimp only
    rw [hp x, p _ x, Function.Periodic.fderiv_real hp x]
  intro x hx y hy hc
  refine Ev.imp_iff.mpr fun hgap => Ev.forall_iff.mpr fun v =>
    Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun hv => ?_
  have piece := h.old.piece .outer
  have ty := piece.temporal _ hy
  have reg := h.old.geometry.geo.good.good .outer y hy
  obtain ⟨z, hz⟩ := compact_vel ty (h.outer.tensorCv _ _ hc hx).val ht hv

  -- cone tilt error is smaller than the tilt
  have a := hc.post reg.smooth.continuousAt
  have err := Cv.post ((h.error hx).prodMk_nhds (hz.prodMk_nhds hz))
    Mat.smooth_bil.continuous.continuousAt
  have lo := a.post ty.lapse_reg.continuousAt
  have e := (err.prodMk_nhds lo).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds
    (by simpa only [Mat.zero_bil] using! ty.lapse_pos))

  -- slope loss is itself smaller than the clearance
  have df := hc.post ((cert.reg _ trivial hy).continuousAt_fderiv (by decide))
  have s := small (K := K) (df.clm_apply (a.post ty.normal_reg.continuousAt)).neg cert.pos

  evt [hx, hgap, ht, hv, e, s]
  have pos : 0 < clearance K := Real.rpow_pos_of_pos K.pos _
  refine tilt (piece.temporal _ hx) hv ht (mul_pos cert.pos pos) _ ?_
    (Real.rpow_pos_of_pos K.pos _) e s
  intro u hu hf
  refine (mul_le_mul_of_nonneg_left hgap.le cert.pos.le).trans ?_
  have ge := (cert.gt trivial hx).mp (sub_pos.mp (pos.trans hgap))
  simpa only [Side.sign, neg_one_mul] using! cert.speed x trivial hx ge.le u hu hf

lemma clearOuter (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1))
    (hl : K.Lo (-0.03) (max 0 (gap (b.H .outer) x))) :
    Ev (clear b .outer (g .outer) x) := by
  obtain ⟨f, μ, cert₀, hp⟩ := h.old.geometry.geo.cert .outer
  have high : 1 ≤ ((c.M - 10 : ℕ) : ℕ∞) := by
    have := large c
    exact_mod_cast (show 1 ≤ c.M - 10 by omega)
  have cert := cert₀.mono high (Subset.refl _)
  have reach : Ev (clearance K < μ * max 0 (gap (b.H .outer) x)) := by
    unfold clearance
    vdom [hl, cert.pos]
  evt [hx, reach, h.good, h.per, h.zeroInside, h.speed cert hp, h.proposal]
    with hx lt good per zero speed d
  have pos : 0 < clearance K := Real.rpow_pos_of_pos K.pos _
  have far := h.old.outer_early cert le_rfl hp pos.le
    (b' := { b with g := g }) rfl rfl
    (good.of_le (le_trans (by decide) (room c))) per d.solved zero speed

  have cut : clearance K < f x - 0.25 := by
    have gp := pos_of_mul_pos_right (pos.trans lt) cert.pos.le
    have gp := (lt_max_iff.mp gp).resolve_left (lt_irrefl _)
    rw [max_eq_right gp.le] at lt
    exact lt.trans_le (cert.bound le_rfl (h.old.geometry.geo.horizon _) trivial hx gp.le)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((cert.reg _ trivial hx).continuousAt.sub_const _).eventually
        (lt_mem_nhds cut))] with z hz here
  exact ⟨h.old.C _ hz (fun _ => ((cert.gt trivial hz).mp (sub_pos.mp (pos.trans here))).le),
    (far z hz here).1⟩

/-! ## Weak comparison -/

lemma sharpWeak (sharp : Sharp b g K) (s : Side) {D : Set (ℝ × Phase 3)}
    (packet : ∀ p ∈ D, event p.1 p.2 ∈ tube 1 →
      Packet (g s) (tube 1) (b.g s) (event p.1 p.2)) :
    WeakCmp (pair g s) Corr.id 0 (b.G s) D := by
  refine Bend.weak ?_ ?_ ?_
  · cases s
    · exact h.innerRay
    · exact MetCmp.ray (TubeCv.met h.outer) (h.side _ (by decide)) (h.oldSide _ (by decide))
  · intro p hp
    have : Packet (g s) (tube 1) (b.g s) (event p.1 p.2) := by
      by_cases e : event p.1 p.2 ∈ tube 1
      · exact packet _ hp e
      · exact ⟨K, 0, 0, ((tube_closed _).isOpen_compl.eventually_mem e).mono
          fun _ he _ hx hc => (he (hc.mem_closed (tube_closed _) hx)).elim⟩
    exact this.compress.2
  intro p hp x hc hx
  have hy := hc.mem_closed (tube_closed _) hx
  obtain ⟨jet, -⟩ := (packet p hp hy).compress
  have hj : CvJet 1 (g s) x (b.g s) (event p.1 p.2) :=
    CvJet.pi (Sym2.ind fun i j => ((jet x hx hc).apply i).apply j)
  cases s with
  | inner =>
    refine h.polarized _ hx hc hj ?_
    evt [h.zeroInside] with hi
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨h.old.inner_C z hz, hi z hz⟩
  | outer =>
    by_cases l : K.Lo (-0.03) (max 0 (gap (b.H .outer) x))
    · exact h.polarized _ hx hc hj (h.clearOuter x hx l)
    · exact Bend.of_smooth ((h.old.piece _).temporal _ hy) (sharp.clearance x hx l _ hc)

def band (b : Background) (ε : ℝ) : Side → Set (ℝ × Phase 3)
  | .inner => {p | -ε ≤ gap (b.H .inner) (event p.1 p.2)}
  | .outer => univ

lemma weak (hs : Mild b g ∨ Sharp b g K) :
    ∃ ε > 0, ∀ s : Side, WeakCmp (pair g s) Corr.id 0 (b.G s) (band b ε s) := by
  rcases hs with mild | sharp
  · refine ⟨1, zero_lt_one, fun s => ?_⟩
    have tube : TubeCv 1 (g s) (b.g s) := by
      cases s
      · exact fun x y hc hx => mild.1 x hx y hc
      · exact h.outer
    have per : Periodic (b.G s) 0 := by
      simpa using (h.old.geometry.geo.periodic s).int_mul 0
    exact (Bend.Quiet.transfer ⟨h.side s (by decide), h.oldSide s (by decide),
      Ev.all per, TubeCv.met tube, mild.2 s⟩).1.mono (subset_univ _)
  · obtain ⟨ε, he, hi⟩ := sharp.inner
    refine ⟨ε, he, fun s => h.sharpWeak sharp s ?_⟩
    cases s
    · exact fun p hp hx => hi _ hx hp
    · exact fun p _ => sharp.outer _

/-! ## Geometric persistence -/

omit [c.Ready] in
lemma hor_banded {ε : ℝ} (he : 0 < ε) (s : Side) :
    horSet s (b.H s) ⊆ band b ε s := by
  cases s
  · rintro ⟨t, z⟩ ⟨θ, hθ, hz⟩
    dsimp at hz
    subst z
    exact le_trans (neg_nonpos.mpr he.le)
      ((h.old.geometry.geo.horizon .inner).gap_lift (mem_univ t)
        (len_pos.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hθ)))).ge
  · exact subset_univ _

lemma geometry (hs : Mild b g ∨ Sharp b g K) :
    ∃ H : ℋ (Side → Horizon),
      Ev (Background.toCoreModel { b with g, mark := m, H } |>.Geometry c) ∧
      ∀ s, HorCmp 1 (H s) 0 (b.H s) := by
  obtain ⟨ε, he, weak⟩ := h.weak hs
  have cmp (s) (n : ℋ ℤ) :
      WeakCmp (pair g s) Corr.id (n*b.L) (b.G s) (horSet s (b.H s)) :=
    Hor.compare_shift ((weak s).mono (h.hor_banded he s)) (h.per.mono fun p =>
      ⟨by rw [zero_sub]; exact ((p s).int_mul n).neg, Corr.periodic_id _⟩)

  have st := h.old.geometry.geo
  obtain ⟨new, hor, ray⟩ := st.weak_persist (large c) c.α_pos
    (Source.Config.EReady.alpha_lt c) (fun _ => Corr.id) h.good h.per
    (Ev.all ⟨1, by decide, by simp⟩) (m := m) (h.proposal.mono fun d => d.mark)
    (Cv.congr_ev tendsto_const_nhds (h.proposal.mono fun d => d.rates.symm))
    (Ev.all fun _ => ⟨Corr.regular_id _, Corr.periodic_id _⟩) cmp
    (fun t _ => CvJet.pi fun i => CvJet.pi fun j => (h.marked t).apply s(i, j))
    (h.dense.trans (closure_mono (by
      rintro _ ⟨x, hx, hj⟩
      exact ⟨x, hx, CvJet.pi fun i => CvJet.pi fun j => hj.apply s(i, j)⟩)))
  let H : ℋ (Side → Horizon) := fun s => theHorizon s (pair g s)
  refine ⟨H, ?_, ?horizon⟩
  case horizon =>
    intro s t t₀ θ θ₀ ht
    exact hor s 0 (by simpa only [Int.cast_zero, zero_mul] using! ht)

  have bi := st.toStationOpt.biAttractor
  have fr (s) : Freezes 0 s (pair g s) Corr.id := by
    refine ⟨h.side s (by decide), Ev.all (Corr.regular_id _), fun t => ?_⟩
    obtain ⟨n, hn⟩ := cv_anchor t b.L ⟨_, Ev.all ⟨st.pos, le_rfl⟩⟩
    exact ⟨_, hn, _, _, bi.attractor s, cmp s n⟩
  have esc : Ev (Passage.Escape c.count (pair g) H m.ray) := by
    obtain ⟨_, poles, _⟩ := st.ns
    exact h.old.geometry.escape.transfer (P₀ := b.mark.orbit) (P := m.orbit)
      bi poles.north.sol poles.liftN (new.mono fun t => t.toStationOpt.biAttractor)
      (new.mono fun t => t.ns.choose_spec.1.north.sol)
      (new.mono fun t => t.ns.choose_spec.1.liftN)
      (fun _ => Corr.id) fr
      (Ev.all fun _ => ⟨_, st.pos, Corr.periodic_id _⟩)
      0 (by simpa only [Int.cast_zero, zero_mul] using! ray 0)
      (weak _) (by simpa only [neg_zero] using! weak .outer)
      (.inr ⟨ε, he, fun _ h => h.2.2⟩)
  evt [new, esc, h.proposal] with st esc d
  refine ⟨st, esc, ?_⟩
  change |m.v.s - _| < _
  rw [d.rates]
  exact h.old.geometry.rates

end Plan

end

-- end internal

variable {c : Source.Config} [c.Ready]

/-- Restore all background conditions after surgery. -/
public theorem restore {b : Background} (hb : b.Good c)
    {g : ℋ (Side → TenF)} {m : ℋ Mark} {K : Scale}
    (hp : Payload c b g m K)
    (hs : Mild b g ∨ Sharp b g K) :
    ∃ H : ℋ (Side → Horizon),
      Ev (Background.Good { b with g, mark := m, H } c) ∧
      ∀ s (x : ℋ (X 4)) y, Cv x y → 0 < rad y → CvJet 1 (H s) x (b.H s) y := /-impl-/ by
  have h : Plan c b g m K := ⟨hp, hb⟩
  obtain ⟨H, geo, cmp⟩ := h.geometry hs
  have hor (s) (x : ℋ (X 4)) (y) (hc : Cv x y) (hy : 0 < rad y) :
      CvJet 1 (H s) x (b.H s) y := by
    have t : Cv (x 0 - 0) (y 0) := by
      simpa only [sub_zero] using hc.post (continuous_apply 0).continuousAt
    have p : Cv x.tail y.tail := hc.post (X.tailL 3).continuous.continuousAt
    simpa using cmp s t p (rad_pos.mp hy)
  exact ⟨H, hb.finish (Ev.all ⟨rfl, rfl⟩) geo
    (hp.proposal.mono fun d => d.solved)
    (hp.proposal.mono fun d => d.inner)
    (hp.proposal.mono fun d => d.outer)
    (fun s x y hc hy => (hor s x y hc hy).val)
    h.inner h.outer, hor⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock
