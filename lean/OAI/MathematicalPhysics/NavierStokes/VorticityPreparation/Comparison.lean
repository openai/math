module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bounds

/-!
# Spectator comparison

Compare the surviving spectator with the model through the end of Fast,
in weak moments (including for the gauged tangent). This is the low
frequency data used later at the spectator itself and, importantly, by
the other packets in the narrow cell.

* Transport the test back (cutting at the spectator to avoid
  the global stretching); pair it against impulses.
* Bound testing errors just from bootstrap bounds for the fields,
  divided into diffusion, drift and source.
* Recover the tangent comparison at release without a variation
  equation on the full purification stretch.
* Compare after release. Thus `Limit.agree`, the comparison estimate
  needed in the separate velocity and field improvement.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff FastVector FastVorticity

namespace VorticityPreparation.samplePair

variable {L : ℝ} {f g : R3 → R3}

lemma lap_parts (hL : 0 < L) (hf : SpatiallyPeriodic 2 L f) (hg : SpatiallyPeriodic 2 L g) :
    samplePair L (coordLaplacian f) g = samplePair L f (coordLaplacian g) :=
  samplePair.coordLaplacian_adj hL hf.smooth hg.smooth hf.per hg.per

variable {a b : ℝ}
local notation "Fld" => ℝ → R3 → R3
local notation "I" => Icc a b

/-- Test the one-form PDE with a transported vector field (different drift allowed). -/
lemma impulse {m u H F J : Fld} {ν : ℝ}
    (hL : 0 < L)
    (hu : CxRPer 1 L u I) (div : ∀ t ∈ I, ∀ x, coordDivergence (u t) x = 0)
    (hH : CxRPer 1 L H I) (hf : CxRPer 0 L F I)
    (hm : CxPer 2 L m I) (dm : Impulses (fun _ => ν) u F m I)
    (hj : CxPer 2 L J I) (dj : HasDtR J (fun t => -lieBracket (H t) (J t)) I) :
    HasDerivR (fun t => samplePair L (m t) (J t))
      (fun t => ν * samplePair L (m t) (coordLaplacian (J t)) +
        samplePair L (m t) (lieBracket (u t - H t) (J t)) + samplePair L (F t) (J t)) I := by
  have m2 := hm.cxRPer hL isCompact_Icc
  have j2 := hj.cxRPer hL isCompact_Icc
  have diff : CxRPer 0 L (fun t => ν • coordLaplacian (m t)) I :=
    (m2.lin (l := 0) hL (.coordLaplacian ℝ) (by decide)).smul_time (.const ν) hL
  have lie := hu.bil (l := 0) m2 hL .lieOne (by decide) (by decide)
  have bp := hH.bil (l := 0) j2 hL (IsTrAdv.bucBil lieBracket_op) (by decide) (by decide)
  refine (samplePair.time hL (hm.of_le (by decide)) ((diff.sub lie hL).add hf hL) dm
    (hj.of_le (by decide)) (bp.neg hL) dj).congr (fun _ _ => rfl) fun t ht => ?_
  have d := (diff.slice _ ht).smooth.continuous
  have c := (lie.slice _ ht).smooth.continuous
  have j := (hj.slice _ ht).smooth.continuous
  change _ = samplePair _ (ν • coordLaplacian _ - lieOne (u t) (m t) + F t) _
    + samplePair _ _ (-lieBracket _ _)
  have u1 := hu.slice _ ht
  have m1 := hm.slice _ ht
  have j1 := hj.slice _ ht
  have sub : lieBracket (u t - H t) (J t) = lieBracket (u t) (J t) - lieBracket (H t) (J t) :=
    funext fun x => lieBracket_op.sub_left_pi (u1.smooth.differentiable one_ne_zero x)
      ((hH.slice _ ht).smooth.differentiable one_ne_zero x) _
  rw [samplePair.add L (d.sub c) (hf.slice _ ht).smooth.continuous j, samplePair.sub L d c j,
    samplePair.smul, lap_parts hL m1 j1, samplePair.neg_right,
    samplePair.lie_adj hL u1.smooth (m1.smooth.of_le (by decide)) (j1.smooth.of_le (by decide))
      u1.per m1.per j1.per (div _ ht),
    sub, samplePair.sub_right L m1.smooth.continuous
      ((u1.bil (l := 0) j1 hL (IsTrAdv.bucBil lieBracket_op)
        (by decide) (by decide)).smooth.continuous)
      (bp.slice _ ht).smooth.continuous]
  abel

end VorticityPreparation.samplePair

/-!
## Test fields for weak comparison

Transport a terminal test field back along the reference motion.
It suffices to do so on the spectator chart (the spectator has been
split off as its own field throughout). Cutting off avoids problems
from the global stretching.
-/

namespace VorticityPreparation.LayerGeneration.Phys.Fast

open VortexLayer LP

/-- A transported test field supported in the spectator chart and
cheap at spectator scales. -/
structure Tested (d : Rigging) (I : Set ℝ) (f : VF ℝ) : Prop where
  reg : CxPer 2 d.L f I
  passive : HasDtR f (fun s => -lieBracket (d.H s) (f s)) I
  jet (s) (hs : s ∈ I) : JetBoundOn 2 2 (d.p.E ^ (-500 : ℝ) / d.W s)
    (f s) univ (d.p.E ^ 1000 * d.W s ^ 2)
  mute (s) (hs : s ∈ I) (y) : d.sfire s y ≤ 0 → f s y = 0

namespace Back

/-- Reference motion based at time `t` (not necessarily the initial time). -/
def step (d : Rigging) (t : ℝ) := (d.globe.symm.freeze t).trans d.globe

def cutoff (d : Rigging) (t : ℝ) (y : R3) :=
  Real.smoothTransition (4 * d.sfire t y - 2)

variable {d : Rigging} {t s : ℝ} {J : R3 → R3}

/-- Terminal data. -/
structure Ticket (d : Rigging) (t : ℝ) (J : R3 → R3) : Prop extends zone : Zone d t where
  smooth : JetBoundOn 2 1 1 J univ (weight d)
  per : IsPer d.L J

def seed (d : Rigging) (t : ℝ) (J : R3 → R3) (y : R3) := cutoff d t y • J y

/-- Test field with terminal value `J` in the bright region. -/
def test (d : Rigging) (t : ℝ) (J : R3 → R3) (s : ℝ) :=
  pullVec ((step d t).symm s) (seed d t J)

lemma action (s y) :
    test d t J s (step d t s y) = (step d t).D s y (seed d t J y) := by
  rw [test, Motion.pullVec_symm_apply, ofRealMat_real]

lemma terminal (d t J) : test d t J t = seed d t J := by
  have e : step d t t = id := funext (d.globe.apply_symm_apply _)
  funext y
  simpa [Motion.D, e] using action (d := d) (t := t) (J := J) t y

lemma final_eq {y} (hy : 0.9 ≤ d.sfire t y) :
    test d t J t y = J y := by
  rw [terminal, seed, cutoff, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- Seed in the normalized coordinates. -/
def normal (d : Rigging) (t) (J) (x) :=
  (d.spec.L t x).inverse (seed d t J (d.spec.F t x))

/-- Transition for the axis scaling. -/
def rotate (d : Rigging) (s t) := (d.spec.ax s).inverse * d.spec.ax t

namespace Ticket

variable (h : Ticket d t J)
include h

lemma earlier (hs : s ∈ Icc start t) : s ∈ Icc start d.f :=
  ⟨hs.1, hs.2.trans h.shelf.2⟩

lemma holds (hs : s ∈ Icc start t) :
    1 ≤ d.W s ∧ d.W t ≤ d.p.E ^ 34 * d.W s := by
  have ws : 1 ≤ d.W s := h.chartSpec.clock.one s (h.earlier hs)
  refine ⟨ws, ?_⟩
  rcases le_total t d.j with u | u
  · payfund [ws, h.deck, h.timing.spec_mono (hs.2.trans u) u hs.2]
  rcases le_total t d.j' with v | v
  · payfund [ws, h.deck, h.q, (h.timing.joint_depth t ⟨u, v⟩).1]
  · rw [h.timing.spec_park _ v]; payfund [ws]

lemma step_per : (step d t).Per d.L :=
  (show (d.globe.symm.freeze t).Per d.L from fun _ => h.coarse.per.symm t).trans h.coarse.per

lemma velocity : (step d t).velocity = d.H :=
  (funext (Motion.velocity_freeze_trans _ _ _)).trans h.coarse.velocity

lemma charted (hs : s ∈ Icc start t) {x} (hx : x ∈ d.spec.dom) :
    d.spec.F s x = step d t s (d.spec.F t x) :=
  h.chartSpec.transport t s h.shelf (h.earlier hs) _ hx

lemma seed_jet : JetBoundOn 2 2 ((d.p.tierBudget 114000)⁻¹ / d.W t)
    (seed d t J) univ (36 * weight d) := by
  intro y _
  have g := h.chartSpec.fire_cut_jet h.shelf 2 (v := 4) (u := 2) (by pay []) (by pay []) y trivial
  rw [h.spec_base, show d.spec.R t = d.W t from rfl] at g
  exact (g.shrink (by payfund [h.deck])).smul ((h.smooth y trivial).mono
    le_rfl (by norm_num) (by payfund [h.deck]))

lemma reg : CxPer 2 d.L (test d t J) univ :=
  have p : SpatiallyPeriodic 2 d.L (seed d t J) :=
    ⟨h.seed_jet.contDiff, ((h.chartSpec.fire_per h.shelf).comp
      (fun r => Real.smoothTransition (4 * r - 2))).smul h.per⟩
  (CxPer.motionPull p.cxPer) h.step_per.symm (by decide)

lemma equation (s y) :
    HasDerivAt (fun u => test d t J u y) (-lieBracket (d.H s) (test d t J s) y) s := by
  obtain ⟨z, rfl⟩ := ((step d t).bijective s).surjective y
  rw [← h.velocity, ← hasDerivWithinAt_univ]
  apply ((h.reg.toSpatialContDiffOn.of_le (by decide)).chain_iff trivial univ_mem univ_mem
    ((step d t).hasDerivAt s z).hasDerivWithinAt _).mp
  simp only [lieBracket, advect_eq_fderiv, action, neg_sub, sub_add_cancel]
  simpa using (((step d t).hasDerivAt_D s z).clm_apply
    (hasDerivAt_const s (seed d t J z)))

lemma mute (hs : s ∈ Icc start t) {y} (hy : d.sfire s y ≤ 0.5) :
    test d t J s y = 0 := by
  obtain ⟨z, rfl⟩ := ((step d t).bijective s).surjective y
  rw [action, seed, cutoff, Real.smoothTransition.zero_of_nonpos, zero_smul, map_zero]
  have dry : Wick.Dry d d.specBase d.spec (Icc start d.f) :=
    ⟨h.chartSpec, h.coarse, convex_Icc .., fun t _ => spec_cap h.toOK t⟩
  have e := dry.transport h.shelf (h.earlier hs) (d.globe.symm t z)
  rw [Motion.apply_symm_apply] at e
  change d.sfire t z = d.sfire s (step d t s z) at e
  rw [e]
  linarith

lemma formula (hs : s ∈ Icc start t) {x} (hx : x ∈ d.spec.dom) :
    test d t J s (d.spec.F s x) = d.spec.L s x (rotate d s t (normal d t J x)) := by
  have c := h.chartSpec.chart.toIsChart
  have transport : d.spec.F s =ᶠ[𝓝 x] step d t s ∘ d.spec.F t :=
    (c.dom_open.eventually_mem hx).mono fun _ hx => h.charted hs hx
  rw [h.charted hs hx, action, rotate, mul_apply_eq_comp,
    Chart.L_apply, (c.inv_ax (h.earlier hs)).self_apply_inverse, transport.fderiv_eq,
    fderiv_comp _ (((step d t).smooth_at s).differentiable (by simp) _) (c.diff h.shelf hx),
    ContinuousLinearMap.comp_apply, ← Chart.L_apply, normal,
    (c.inv_L h.shelf hx).self_apply_inverse]
  rfl

lemma norm_rotate {a b} (ha : a ∈ Icc start d.f) (hb : b ∈ Icc start d.f) :
    ‖rotate d a b‖ ≤ d.W b / d.W a + (d.W a / d.W b) ^ 2 := by
  rw [rotate, h.chartSpec.chart.inverse_ax ha, Chart.ax, smul_mul_assoc, mul_smul_comm,
    ← vertScale_mul, norm_smul, norm_smul]
  change ‖(d.W a)⁻¹‖ * (‖d.W b‖ * ‖vertScale (d.W a ^ 3 * (d.W b ^ 3)⁻¹)‖) ≤ _
  have x : 1 ≤ d.W a := h.chartSpec.clock.one _ ha
  have y : 1 ≤ d.W b := h.chartSpec.clock.one _ hb
  pay [x, y, norm_vertScale_le (d.W a ^ 3 * (d.W b ^ 3)⁻¹)]

lemma local_jet {x} (hx : x ∈ d.spec.dom) :
    JetBoundAt 2 2 (d.p.E⁻¹ / d.W t) (fun y => normal d t J (x + d.spec.ax t y)) 0 (d.p.E ^ 510) := by
  have m := h.chartSpec.chart.jet_inverse_L h.shelf hx 2
  have f := h.chartSpec.chart.gev t h.shelf x hx 2
  have g := (h.seed_jet _ trivial).comp' f.smooth ((f.taper (s := d.p.E⁻¹ / d.W t)
    (by payfund [h.deck]) (by payfund [h.deck])).trans (by payfund [h.deck]))
  exact ((m.shrink (by payfund [h.deck])).clm_apply g).weaken (by payfund [])

lemma chart_jet (hs : s ∈ Icc start t) {x} (hx : x ∈ d.spec.dom) :
    JetBoundAt 2 2 (d.p.E ^ (-500 : ℝ) / d.W s) (test d t J s)
      (d.spec.F s x) (d.p.E ^ 1000 * d.W s ^ 2) := by
  have bounds := h.holds hs
  have g := JetBoundAt.precomp (rotate d t s) (z := 0) (r := d.p.E ^ (-200 : ℝ) / d.W s)
    (by rw [map_zero]; exact h.local_jet hx)
    (by payfund [bounds, h.deck, h.norm_rotate h.shelf (h.earlier hs)])
  simp only [rotate, mul_apply_eq_comp,
    (h.chartSpec.chart.inv_ax h.shelf).self_apply_inverse] at g
  have m := h.chartSpec.chart.jet_L (h.earlier hs) hx 2
  have o := ((m.shrink (by payfund [bounds])).clm_apply
    ((JetBoundAt.const (rotate d s t)).clm_apply g)).weaken
    (show _ ≤ d.p.E ^ 1000 * d.W s ^ 2 by
      payfund [bounds, h.deck, h.norm_rotate (h.earlier hs) h.shelf])
  refine (h.chartSpec.chart.jet_physical (h.earlier hs) hx le_rfl (by payfund [bounds])
    (by payfund [bounds]) (o.congr ?_)).shrink (by payfund [bounds])
  exact ((continuousAt_const.add (d.spec.ax s).continuous.continuousAt).eventually
    (h.chartSpec.chart.dom_open.eventually_mem (by simpa))).mono fun _ hx => h.formula hs hx

lemma tested : Tested d (Icc start t) (test d t J) := by
  refine ⟨h.reg.mono (subset_univ _), ?_, ?_, fun _ hs _ hy =>
    h.mute hs (hy.trans (by norm_num))⟩
  · intro y
    exact ⟨fun s _ => (h.equation s y).continuousAt.continuousWithinAt,
      fun s _ => (h.equation s y).hasDerivWithinAt⟩
  intro s hs y _
  rcases lt_or_ge 0 (d.sfire s y) with hy | hy
  · obtain ⟨x, hx, i, rfl⟩ := h.chartSpec.fire_label hy
    have c := h.reg.slice s trivial
    refine ⟨c.smooth.contDiffAt, ?_⟩
    rw [(IsPer.jetNorm c.per _ _ _).perShift]
    exact (h.chart_jet hs hx).le
  · have c : Continuous (d.sfire s) :=
      (h.chartSpec.fire_jet (h.earlier hs) 0).contDiff.continuous
    exact (JetBoundAt.zero.weaken (by payfund [h.holds hs])).congr
      ((c.continuousAt.eventually (gt_mem_nhds (hy.trans_lt (by norm_num)))).mono
        fun _ z => h.mute hs z.le)

end Ticket
end Back

/-!
## Transport testing with errors

For the stored impulses on either side of release; also for the
nominal impulse, where of course the error is zero.
-/

abbrev read (d : Rigging) (J m : VF ℝ) (s) := samplePair d.L (m s) (J s)

namespace Tested

variable {d : Rigging} {I I' : Set ℝ} {a b ν : ℝ} {J v m F : VF ℝ}

lemma mono (h : Tested d I J) (hi : I' ⊆ I) : Tested d I' J :=
  ⟨h.reg.mono hi, h.passive.mono hi, fun _ t => h.jet _ (hi t), fun _ t => h.mute _ (hi t)⟩

lemma constant (h : Tested d (Icc a b) J) (ok : d.OK) (ab : a ≤ b)
    (hm : CxPer 2 d.L m (Icc a b)) (dm : Impulses 0 d.H 0 m (Icc a b)) :
    read d J m b = read d J m a := by
  have r := ((ok.cx_H (Icc a b)).of_le (show 1 ≤ _ by decide)).cxRPer ok.length_pos isCompact_Icc
  have t := samplePair.impulse (ν := 0) (F := 0) ok.length_pos r (fun _ _ => congrFun (ok.div_H _))
    r .zero hm dm h.reg h.passive
  exact t.eqOn_of_same_deriv (.const _ _) (fun s _ => by
    simp [lieBracket_op.zero_left, samplePair.zero_right]) rfl (right_mem_Icc.mpr ab)

/-- Storage size of a spectator impulse. -/
abbrev stored (d : Rigging) (m : VF ℝ) (s : ℝ) :=
  ∀ y, ‖m s y‖ ≤ d.p.Ts ^ 300 / d.p.V / d.W s ^ 2

lemma diffuse (h : Tested d I J) (ok : d.OK) {s} (hs : s ∈ I) (hw : Winds d s)
    (hm : stored d m s) {c : ℝ} (hc : |c| ≤ 2 * d.p.V⁻¹ ^ 2) :
    |c * samplePair d.L (m s) (coordLaplacian (J s))| ≤ d.p.V ^ (-1.5 : ℝ) := by
  have b := samplePair.bound ok.length_pos (fun y _ => hm y) fun y _ =>
    ((h.jet _ hs y trivial).coordLaplacian (k := 0) (by payfund [hw.1])).norm_le
  norm_num [lapCost, pdCost] at b
  payfund [hc, b, hw.1, hw.2, ok.length_pos, ok.lengthShort]

/-- Velocity as seen by the spectator: close to the background also in
strain, where the test is active. -/
structure Parked (d : Rigging) (v : VF ℝ) (I : Set ℝ) : Prop where
  reg : CxRPer 1 d.L v I
  div : ∀ t ∈ I, coordDivergence (v t) = 0
  sup : ∀ t ∈ I, ∀ y, ‖(v t - d.H t) y‖ ≤ d.p.Ts ^ 300 / d.p.V
  near : ∀ t ∈ I, ∀ y, 0 < d.sfire t y → ‖fderiv ℝ (v t - d.H t) y‖ ≤ d.p.V ^ (-0.30 : ℝ)

lemma react (h : Tested d I J) (ok : d.OK) {s} (hs : s ∈ I) (hw : Winds d s)
    (p : Parked d v I) (hm : stored d m s) :
    |samplePair d.L (m s) (lieBracket (v s - d.H s) (J s))| ≤ d.p.V ^ (-1.25 : ℝ) := by
  apply le_trans (samplePair.bound ok.length_pos (fun y _ => hm y)
    (B := d.p.V ^ (-0.28 : ℝ) * d.W s ^ 2) _)
  · payfund [hw.1, ok.length_pos, ok.lengthShort]
  intro y _
  rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv]
  have j := h.jet _ hs y trivial
  have g := j.fderiv_le (by payfund [hw.1]) (by decide)
  rcases lt_or_ge 0 (d.sfire s y) with a | a
  · payfund [hw.1, hw.2, g, j.norm_le, p.sup s hs y, p.near _ hs y a]
  · rw [h.mute _ hs y a, map_zero, sub_zero]
    payfund [hw.1, hw.2, g, p.sup s hs y]

lemma error (h : Tested d (Icc a b) J) (ok : d.OK)
    (ha : start ≤ a) (ab : a ≤ b) (hb : b ≤ d.f)
    (p : Parked d v (Icc a b)) (wet : Wet d.p ν)
    (hf : CxRPer 0 d.L F (Icc a b))
    (cost : ∀ s ∈ Icc a b, |read d J F s| ≤ d.p.V ^ (-1.25 : ℝ))
    (hm : CxPer 2 d.L m (Icc a b)) (low : ∀ s ∈ Icc a b, stored d m s)
    (dm : Impulses (fun _ => ν) v F m (Icc a b)) :
    |read d J m b - read d J m a| ≤ d.p.V ^ (-1.2 : ℝ) := by
  have dif := samplePair.impulse ok.length_pos p.reg (fun _ t => congrFun (p.div _ t))
    (((ok.cx_H _).of_le (by decide)).cxRPer ok.length_pos isCompact_Icc) hf hm dm h.reg h.passive
  have w : b - a ≤ 1 :=
    (sub_le_sub (hb.trans ok.plan.timeline.2.2.2) ha).trans (by norm_num [start])
  refine (dif.norm_sub_left (C := d.p.V ^ (-1.21 : ℝ)) ?_ ⟨ab, le_rfl⟩).trans
    (by payfund [w, sub_nonneg.mpr ab])
  intro s hs
  have hs := Ico_subset_Icc_self hs
  have hw := winds ok (hs.2.trans hb)
  unfold read at cost
  payfund [h.diffuse ok hs hw (low s hs) wet.upper, h.react ok hs hw p (low s hs), cost s hs]

lemma free (d : Rigging) (J s) : |read d J 0 s| ≤ d.p.V ^ (-1.25 : ℝ) := by simp [read]; pay []

end Tested

/-!
## Initial quantum and purification

For each test, initial reading against the spectator impulse agrees
with the model by the site read; in particular, by affinity, the
variation is small. Carry the comparison to release without needing
an equation for the tangent during purification. Use a difference
quotient, approximating the tangent by analyticity and still comparing
against the initial quantum thanks to the strength of `Tested.error`.
-/

section
open Chamber Tour Bleaching
open scoped Mint

variable {d : Rigging} {k : ℕ} {J : VF ℝ}

namespace Tested

local notation "I" => Icc start release

/-- Initial spectator impulse. Its test readings have small slope. -/
def seed (w : Tour d k) (u : ℝ) := (w.root u).new
def score (J : VF ℝ) (w : Tour d k) (u : ℝ) := samplePair d.L (seed w u) (J start)

lemma affine (w : Tour d k) (u : ℝ) :
    seed w u = (1 - u) • seed w 0 + u • seed w 1 := by
  funext x
  simp [seed, Fork.new, root, feed, tint, blend, smul_add]
  rw [smul_comm _ (1 - u), smul_comm _ u]

section
variable (h : Tested d I J) (w : Tour d k)
include h

lemma slope (u r : ℝ) :
    score J w (u + r) - score J w u = r * (score J w 1 - score J w 0) := by
  have a (t : ℝ) :
      score J w t = (1 - t) * score J w 0 + t * score J w 1 := by
    have c {t} (ht : |t| ≤ 1) : Continuous (seed w t) := (w.read ht).continuous
    unfold score
    rw [affine w t, samplePair.add d.L ((c (by norm_num)).const_smul _)
      ((c (by norm_num)).const_smul _) (h.reg.slice start ⟨le_rfl, before⟩).smooth.continuous,
      samplePair.smul, samplePair.smul]
  rw [a (u + r), a u]; ring

lemma reading (u : ℝ) (hu : |u| ≤ 1) :
    |score J w u - read d J w.r.m start| ≤ d.p.Ts ^ (-0.001 : ℝ) / d.p.V := by
  let c := (d.p.E ^ 1000 * d.W start ^ 2)⁻¹
  have wh := winds w.ok (before.trans w.ok.rf)
  have left := left_mem_Icc.mpr before
  have g := ((h.jet start left).const_smul c).weaken (show _ ≤ 1 by payfund [wh])
  have b : w.r.Reads d (seed w u) := w.read hu
  have a := w.license.ripple.samples.read _ b _ (g.contDiff.of_le (by decide))
    (fun x => (g x trivial).norm_le) (fun x => ((g x trivial).fderiv_le
      (by payfund [wh]) (by decide)).trans (by payfund [wh]))
  change |samplePair d.L (seed w u - w.r.m start) (c • J start)| ≤ _ at a
  rw [samplePair.smul_right, samplePair.sub d.L b.continuous
    (w.license.ripple.ideal.reg.slice start ⟨le_rfl, before.trans w.ok.rg⟩).smooth.continuous
    (h.reg.slice start left).smooth.continuous] at a
  unfold read score
  payfund [wh, a]

lemma small_slope (u r : ℝ) :
    |score J w (u + r) - score J w u| ≤ |r| * (d.p.Ts ^ (-0.0009 : ℝ) / d.p.V) := by
  rw [h.slope w, ← sub_sub_sub_cancel_right _ _ (read d J w.r.m start)]
  payfund [h.reading w 0 (by norm_num), h.reading w 1 (by norm_num)]

end

/-- Same, at release. -/
def wave (w : Tour d k) (u : ℝ) := ((w.sea u).get .S).m
def gate (J : VF ℝ) (w : Tour d k) (u : ℝ) := read d J (wave w u) release

variable [KernelTheory] [Chamber.ViscousTheory] {w : Tour d k} {u : ℝ}

lemma wave_end (g : w.Harbor u) : wave w u release = (w.post u).S.m release :=
  (g.moored le_rfl .S).1

lemma wave_cont (g : w.Harbor u) : Continuous (wave w u release) := by
  rw [wave_end g]
  exact (g.clear.specEq.1.slice release ⟨before, le_rfl⟩).smooth.continuous

omit [Chamber.ViscousTheory] in
lemma pre_park (g : w.Harbor u) : Parked d (w.feed u).v I := by
  have a := g.clear.feed
  refine ⟨a.regv.of_le (by tierfee), a.divv, ?_, ?_⟩
  · intro s hs y
    have b := (g.storage hs).sup y
    simp only [Bleaching.overlay, Function.comp_def, ofRealVec_real] at b
    exact b.trans (by payfund [])
  · intro s hs y hy
    have b := (g.storage hs).parked y hy
    simp only [Bleaching.overlay, Function.comp_def, ofRealVec_real] at b
    exact b.trans (by payfund [])

lemma accrued (h : Tested d I J) (g : w.Harbor u) :
    |gate J w u - score J w u| ≤ d.p.V ^ (-1.2 : ℝ) := by
  unfold gate read score
  rw [wave_end g, ← show (w.post u).S.m start = seed w u from (w.post u).initS]
  obtain ⟨a, _, l⟩ := g.clear.specEq
  refine h.error w.ok le_rfl before w.ok.rf (pre_park g) (w.wet g.norm)
    .zero (F := 0) (fun s _ => free d J s) (a.of_le (by tierfee)) ?_ l.m
  intro s hs y
  exact ((g.storage hs).box y).1.trans (by payfund [winds w.ok (hs.2.trans w.ok.rf)])

variable (h : Tested d I J)
include h

lemma secant {r : ℝ} (g : w.Harbor u) (g' : w.Harbor (u + r)) :
    |gate J w (u + r) - gate J w u| ≤
      d.p.V ^ (-1.1 : ℝ) + |r| * (d.p.Ts ^ (-0.0009 : ℝ) / d.p.V) := by
  rw [← sub_add_cancel (gate J _ _ - gate J _ _) (score J w (u + r) - score J w u),
    sub_sub_sub_comm (gate ..)]
  exact (abs_add_le ..).trans (add_le_add
    (by payfund [h.accrued g, h.accrued g']) (h.small_slope w u r))

variable [Chamber.HolTheory]

/-- Use an explicit step `r`: small enough for analytic remainder even
with the storage price; large enough to beat the test accrual error. -/
lemma tangent (hr : w.Released) (hu : |u| ≤ 0.87)
    (hc : Continuous (dParam (wave w) u release)) :
    |read d J (dParam (wave w) u) release| ≤ d.p.Ts ^ (-0.0005 : ℝ) / d.p.V := by
  let r := d.p.Ts ^ (-500 : ℝ)
  let s := r⁻¹ • (wave w (u + r) release - wave w u release)
  have g := hr.chord (hu.trans (by norm_num))
  have g' := hr.chord ((abs_add_le u r).trans ((add_le_add hu
    (show |r| ≤ 0.1 by payfund [])).trans (by norm_num)))
  have t := right_mem_Icc.mpr before
  have err y :
      ‖(s - dParam (wave w) u release) y‖ ≤ d.p.D ^ (-1e-4 : ℝ) * Ms d.p * r :=
    (secure hr .S false y).remainder hu (fun _ hz => (((hr.disk hz).storage t).box y).1)
      (by payfund []) (by payfund [])
  have c := (h.reg.slice release t).smooth.continuous
  have bad := samplePair.bound w.ok.length_pos (fun y _ => err y)
    (fun y _ => (h.jet release t y trivial).norm_le)
  have cs : Continuous s := ((wave_cont g').sub (wave_cont g)).const_smul _
  rw [samplePair.sub d.L cs hc c] at bad
  have good : |samplePair d.L s (J release)| ≤ d.p.Ts ^ (-0.0007 : ℝ) / d.p.V := by
    rw [samplePair.smul, samplePair.sub d.L (wave_cont g') (wave_cont g) c]
    change |r⁻¹ * (gate J w (u + r) - gate J w u)| ≤ _
    payfund [h.secant g g']
  unfold read
  rw [← sub_sub_cancel (samplePair d.L s (J release)) (samplePair ..)]
  payfund [good, bad, winds w.ok w.ok.rf, w.ok.length_pos, w.ok.lengthShort]

lemma release_read {x : Exposure d k} {t} (hx : View x t) (δ) :
    |read d J (x.m .S δ) release - read d J (x.ideal δ) start| ≤
      d.p.Ts ^ (-0.0005 : ℝ) / d.p.V := by
  cases δ
  · change |gate J x.w x.u - read d J x.w.r.m start| ≤ _
    rw [← sub_add_sub_cancel (gate J _ _) (score J x.w x.u)]
    payfund [h.accrued hx.coast.harbor, h.reading x.w x.u (hx.small.trans (by norm_num))]
  unfold read
  rw [x.g_start, show x.ideal true start = 0 from rfl, samplePair.zero, sub_zero]
  have c := ((hx.mHigh .S true).slice hx.left).smooth.continuous
  rw [x.g_start] at c
  rcases x with ⟨w, u, _ | _⟩
  · change |samplePair d.L 0 (J release)| ≤ _
    rw [samplePair.zero]; pay []
  · exact h.tangent hx.released hx.small c

end Tested
end

/-!
## Weak comparison

Conclude the test error estimate through Fast. The parked spectator
strain estimate suffices for the impulse. The gauge is useful here
too: no strain *variation* needed.
-/

open Chamber Tested

variable {d : Rigging} {k : ℕ} {t s : ℝ} {x : Exposure d k}

/-- Forcing in the gauged variation equation. -/
def twist (x : Exposure d k) (s) (y) := cross (x.v true s y) (x.vor .S false s y)
def par (x : Exposure d k) (s) := x.r.ν' • coordLaplacian (x.m .S false s)
def source (x : Exposure d k) := twist x + par x

namespace View

variable (h : View x t)
include h

lemma reg_twist : CxRPer 0 d.L (twist x) (leg t).I :=
  h.drift.v'.reg.bil (h.wHigh .S false).reg h.length_pos .cross (by tierfee) (by decide)

lemma reg_par : CxRPer 0 d.L (par x) (leg t).I :=
  ((h.mHigh .S false).reg.lin (l := 0) h.length_pos (.coordLaplacian ℝ) (by decide)).smul_time
    (.const x.r.ν') h.length_pos

lemma nominal {J} (g : Tested d (Icc start t) J) (δ) :
    read d J (x.ideal δ) t = read d J (x.ideal δ) start := by
  cases δ
  · have sub : Icc start t ⊆ _ := Icc_subset_Icc_right h.time.2
    have i := x.w.license.ripple.ideal
    exact g.constant h.zone.toOK h.time.1 ((i.reg.mono sub).of_le (by decide)) (i.passive.mono sub)
  · simp [Exposure.ideal, read]

end View

namespace Limit

variable (h : Limit x t)
include h

lemma stored_now (δ) : stored d (x.m .S δ) t :=
  fun y => ((h.current.spec y).1 δ).trans (by payfund [h.deck])

variable [SonarLaw d.p ℝ] [KernelTheory]

lemma post_park : Parked d x.r.v (leg t).I :=
  ⟨(h.drift.v.down 1).reg, h.drift.div,
    fun _ hs y => ((h.atTime hs).overlay false y).trans (by payfund []),
    fun _ hs _ => (h.atTime hs).parked⟩

lemma source_now {J} (g : Tested d (leg t).I J) :
    |read d J (source x) t| ≤ d.p.V ^ (-1.25 : ℝ) := by
  change |samplePair _ (twist x t + par x t) (J t)| ≤ _
  rw [samplePair.add _ (h.reg_twist.slice _ h.now).smooth.continuous
    (h.reg_par.slice _ h.now).smooth.continuous (g.reg.slice _ h.now).smooth.continuous,
    par, samplePair.smul, samplePair.lap_parts h.length_pos
      (((h.mHigh .S false).down 2).slice h.now) (g.reg.slice _ h.now)]
  have a := g.diffuse h.zone.toOK h.now h.docks (h.stored_now false)
    (c := x.r.ν') (by payfund [h.wet'])
  have b (y) : ‖twist x t y‖ ≤ d.p.V ^ (-1.32 : ℝ) / d.W t ^ 2 := by
    unfold twist
    apply (norm_cross_le ..).trans
    payfund [h.overlay true y, (h.current.spec y).2, h.deck]
  have c := samplePair.bound h.length_pos (fun y _ => b y)
    (fun y _ => (g.jet _ h.now y trivial).norm_le)
  payfund [a, c, h.deck, h.length_pos, h.lengthShort]

lemma error {J} (g : Tested d (leg t).I J) (δ) :
    |read d J (x.m .S δ) t - read d J (x.m .S δ) release| ≤ d.p.V ^ (-1.2 : ℝ) := by
  have c := ((h.mHigh .S δ).down 2).cont
  have low : ∀ s ∈ (leg t).I, stored d (x.m .S δ) s :=
    fun _ hs => (h.atTime hs).stored_now _
  cases δ
  · exact g.error h.zone.toOK before h.fast.1 h.full.2 h.post_park h.wet
      (F := 0) .zero (fun _ _ => free ..) c low (h.gauged .S).lie.m
  · exact g.error h.zone.toOK before h.fast.1 h.full.2 h.post_park h.wet
      (F := source x) (h.reg_twist.add h.reg_par h.length_pos)
      (fun _ hs => (h.atTime hs).source_now (g.mono (leg_mono hs))) c low
      (h.gauged .S).impulse

variable [Chamber.ViscousTheory] [Chamber.HolTheory]

lemma weak_test {J} (g : Tested d (Icc start t) J) (δ) :
    |read d J (x.m .S δ) t - read d J (x.ideal δ) t| ≤ d.p.Ts ^ (-0.0004 : ℝ) / d.p.V := by
  rw [h.nominal g, ← sub_add_sub_cancel (read _ _ _ _) (read d J (x.m .S δ) release)]
  payfund [h.error (g.mono (Icc_subset_Icc_left before)) δ,
    (g.mono (Icc_subset_Icc_right h.fast.1)).release_read h.view δ]

/-- Weak comparison of the actual and nominal spectator. Replacing
the transported test by the original terminal test costs little by
tail bounds (only changes in the cold region). -/
lemma agree : Match x t := by
  intro δ J p j
  let m := x.m .S δ t
  let f := x.ideal δ t
  let T := Back.test d t J
  have c : Continuous m := ((h.mHigh .S δ).slice h.now).smooth.continuous
  have e : Continuous f := ((x.ideal_reg δ).slice t h.time).smooth.continuous
  have g : Tested d (Icc start t) T :=
    (show Back.Ticket d t J from ⟨h.zone, j, p⟩).tested
  have ht : t ∈ Icc start t := ⟨h.time.1, le_rfl⟩
  have ct := (g.reg.slice t ht).smooth.continuous
  have good : |samplePair d.L (m - f) (T t)| ≤ d.p.Ts ^ (-0.0004 : ℝ) / d.p.V := by
    rw [samplePair.sub _ c e ct]; exact h.weak_test g δ
  have cost y : ‖(m - f) y‖ * ‖(J - T t) y‖ ≤ d.p.V ^ (-2 : ℝ) := by
    rw [Pi.sub_apply, Pi.sub_apply]
    rcases le_total (d.sfire t y) 0.9 with hy | hy
    · have z : f y = 0 := by
        unfold f
        cases δ
        · exact not_not.mp fun ne => (hy.trans_lt (show (0.9 : ℝ) < 1 by norm_num)).ne
            (x.w.license.ripple.ideal.inside _ h.time y ne)
        · rfl
      rw [z, sub_zero]
      have a : ‖m y‖ ≤ _ := (h.current.tail .S y (hy.trans (by norm_num))).1 δ
      payfund [a, (j y trivial).norm_le, (g.jet _ ht y trivial).norm_le, h.docks]
    · have z : T t y = J y := Back.final_eq hy
      rw [z, sub_self, norm_zero, mul_zero]; pay []
  have q := samplePair.bound_of h.length_pos (fun y _ => cost y)
  rw [samplePair.sub_right _ (c.sub e) j.contDiff.continuous ct] at q
  change |samplePair _ (m - f) _| ≤ _
  rw [← sub_add_cancel (samplePair ..) (samplePair d.L (m - f) (T t))]
  payfund [q, good, h.length_pos, h.lengthShort]

end Limit
end VorticityPreparation.LayerGeneration.Phys.Fast

end

end OAI.MathematicalPhysics.NavierStokes
