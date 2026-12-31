module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.CoefficientOperator
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Normed.Operator.Prod


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw.Propulsion

open Analysis.AsymptoticField Set ParabolicEvolution
open scoped FastVector FastNormed
open FrameRegistration.Raw

theorem lin_det_ne {p : Sim ℝ} (hp : p ∈ goodSim) : (lin p).det ≠ 0 := by
  rw [← frame_lin hp]
  exact (frame p).seat.det_ne

theorem lin_bound {p : Sim ℝ} (hp : p ∈ goodSim) : ‖lin p‖ ≤ 2 :=
  frame_lin hp ▸ (frame_bounds hp).lin

theorem inv_bound {p : Sim ℝ} (hp : p ∈ goodSim) : ‖(lin p).inverse‖ ≤ 2 := by
  rw [← frame_lin hp, ← (frame p).seat.inv_eq]
  exact (frame_bounds hp).inv

section Fees

abbrev inverseLin (p : Sim ℝ) := (lin p).inverse

abbrev dilation (p : Sim ℝ) := (p.2.1 ^ 2)⁻¹

variable [p : Params]

abbrev wideEval := VJet.evalL (d := p.K 1070)

/-- A finite constant independent of raw scale. -/
def fee (k : ℕ) : ℝ :=
  max (max (k + 2 : ℝ) (max (bcNorm k bump)
    (bcNorm k wideEval (Metric.closedBall 0 1))))
    (max (max (bcNorm k lin goodSim) (bcNorm k inverseLin goodSim))
      (max (bcNorm k dilation goodSim) (bcNorm k (fderiv ℝ lin) goodSim)))

theorem le_fee (k) : k + 2 ≤ fee k :=
  le_max_of_le_left <| le_max_left _ _

theorem fee_big (k) : 2 ≤ fee k :=
  (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (le_fee k)

theorem jet_bump (k) : JetBoundOn k 1 1 bump univ (fee k) :=
  (contDiff_bc bump.contDiff bump.hasCompactSupport).bound.weaken
    (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))

theorem jet_wideEval [HarmTheory] (k) :
    JetBoundOn k 1 1 wideEval (Metric.closedBall 0 1) (fee k) :=
  (bcOn_of_compact (isCompact_closedBall _ _) fun _ _ =>
    ((VJet.contDiff_evalL _).of_le le_top).contDiffAt).bound.weaken
    (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))

theorem jet_lin (k) : JetBoundOn k 1 1 lin goodSim (fee k) :=
  (bcOn_of_compact (isCompact_closedBall _ _) fun _ _ => contDiff_lin.contDiffAt).bound.weaken
    (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))

theorem jet_inv (k) : JetBoundOn k 1 1 inverseLin goodSim (fee k) := by
  have h : BoundedContDiffOn k inverseLin goodSim :=
    bcOn_of_compact (isCompact_closedBall _ _) fun p hp =>
      (mat_isInvertible.mpr (lin_det_ne hp)).contDiffAt_map_inverse.comp _ contDiff_lin.contDiffAt
  exact h.bound.weaken (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))

theorem jet_dilation (k) : JetBoundOn k 1 1 dilation goodSim (fee k) := by
  have h : BoundedContDiffOn k dilation goodSim :=
    bcOn_of_compact (isCompact_closedBall _ _) fun p hp =>
      (contDiff_snd.fst.contDiffAt.pow 2).inv (pow_ne_zero _ ((length_bounds hp).pos).ne')
  exact h.bound.weaken (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

theorem jet_deriv (k) : JetBoundOn k 1 1 (fderiv ℝ lin) goodSim (fee k) :=
  (bcOn_of_compact (isCompact_closedBall _ _) fun _ _ =>
    (contDiff_lin.fderiv_right le_rfl).contDiffAt).bound.weaken
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end Fees

/-! ## Joint variables -/

/-- Space label and line parameter; ordinary unit-radius jets on this product. -/
abbrev Label := R3 × ℝ

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {f : Label → E} {b r : ℝ}

/-- Affine function of the line parameter with at most the given slope. -/
def Slope (f : Label → E) (d : ℝ) : Prop :=
  ∃ v : E, ‖v‖ ≤ d ∧ ∀ x y, f y = f x + (y.2 - x.2) • v

private theorem slope_const (x : E) (hr : 0 ≤ r) : Slope (fun _ => x) r :=
  ⟨0, by simpa, fun _ _ => by rw [smul_zero, add_zero]⟩

theorem Slope.fst {f : Label → E × F} {d} (h : Slope f d) : Slope (fun y => (f y).1) d :=
  let ⟨v, hv, he⟩ := h
  ⟨v.1, by pay [hv], fun x y => congrArg Prod.fst (he x y)⟩

theorem Slope.snd {f : Label → E × F} {d} (h : Slope f d) : Slope (fun y => (f y).2) d :=
  let ⟨v, hv, he⟩ := h
  ⟨v.2, by pay [hv], fun x y => congrArg Prod.snd (he x y)⟩

theorem step (k : ℕ) (x : Label) (hr : 0 ≤ r) :
    JetBoundAt k 1 r (fun y : Label => y.2 - x.2) x r := by
  let L := ContinuousLinearMap.snd ℝ R3 ℝ
  have h : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  exact ⟨L.contDiff.contDiffAt.sub contDiffAt_const, (jetNorm_center L.contDiff.contDiffAt).le.trans
    ((jetSeminorm_clm L).trans (by pay [hr, h]))⟩

theorem Slope.jet (k : ℕ) (x : Label) (h : Slope f b) (hr : 0 ≤ r) :
    JetBoundAt k 1 r f x (‖f x‖ + r * b) := by
  obtain ⟨v, hv, he⟩ := h
  have dec := (step k x hr).smul (.const v)
  conv => arg 4; rw [funext (he x)]
  exact ((JetBoundAt.const (f x)).add dec).weaken
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hr))

theorem Slope.small (k : ℕ) (x : Label) (h : Slope f b) (hr : 0 ≤ r) :
    jetSeminorm k 1 r f x ≤ r * b := by
  have := (h.jet k x hr).le
  rwa [jetNorm_eq, add_le_add_iff_left] at this

end

/-! ## Scales and snapshots -/

section

variable [Scale] [p : Params]

/-- Twice the scale paid per derivative on the periodic fields at high orders. -/
def v (i : ℕ) := 2 * PhysicalCascade.vpow 0.1 i
/-- Raw price borne by the basic data. -/
def credit := PhysicalCascade.high 929.31
/-- Spatial scale for wide jet evaluation. -/
def window := PhysicalCascade.rc

/-- The few raw scale comparisons we'll need.
We work at fixed `i`; notably `fee` costs aren't assumed absorbed here. -/
class Room (i : ℕ) : Prop where
  window : 2 ^ 40 ≤ window i ∧ window i ≤ v i
  credit : v i ≤ credit i
  cloak : 1 ≤ cloakScale i ∧ 2 * cloakScale i ≤ v i
  cool : 1 ≤ scalePower Expo.visc i

namespace Costs

variable {i : ℕ} [h : Room i]

@[scoped trop_rule] theorem win : Trop.Trigger (window i) (2 ^ 40 ≤ window i ∧ window i ≤ v i) :=
  h.window

@[scoped trop_rule] theorem v_big : Trop.Trigger (v i) (2 ^ 40 ≤ v i) :=
  h.window.1.trans h.window.2

@[scoped trop_rule] theorem price : Trop.Trigger (credit i) (v i ≤ credit i) :=
  h.credit

omit [Scale] in
@[scoped trop_rule] theorem fee_lower (k) : Trop.Trigger (fee k) (2 ≤ fee k) :=
  fee_big k

end Costs

/-- Stretch of a line segment for parameter jets. We allow only
slope `stretch⁻¹` in all parameters combined. -/
abbrev stretch (i k : ℕ) := v i ^ 10 * fee k

/-- Wet contribution, in whole-field grade `b`. -/
def wet {i} (b : ℕ) (d : Dial i) : Sm b := d.power • d.near.atOrder b

/-- Instantaneous data for a cell, including the pod; the
periodic fields normed through order `m`, nearby field through `b`. -/
abbrev Stock (i m b : ℕ) := PodData × Dial i m b

/-- We jointly estimate dry drift, diffusion and the whole-field wet
contribution. The latter is left in `Sm b` (not evaluated at the
current label), avoiding derivative loss. -/
abbrev View (b : ℕ) := R3 × Mat3 × Sm b

abbrev mild := Metric.closedBall (calm : Vapor ℝ) (1 / 2)

namespace Stock

variable {i m b : ℕ} (d : Stock i m b)

abbrev pod := d.1
abbrev data := d.2
def dial : Dial i := d.data.regrade _ _

/-- Constraints on the core data — independent of choice of grades. -/
@[mk_iff]
structure Fits : Prop where
  arm : ‖d.pod.arm‖ ≤ (v i ^ 6)⁻¹
  center : ‖d.pod.center‖ ≤ window i / 4096
  fog : d.data.fog ∈ mild
  pod : ‖d.pod‖ ≤ credit i
  basic : ‖d.data.1‖ ≤ credit i

abbrev dry := d.dial.dry d.pod

def view (u : R3) : View b := (d.dry u, d.dial.diffusivity d.pod, wet b d.dial)

/-- Domain with periodic inputs measured through the indicated grade
at jet radius `v⁻¹`, affordable also in the high-order estimate. -/
structure Range (A : ℝ) : Prop extends d.Fits where
  floor : credit i ≤ A
  far : JetBoundOn m 1 (v i)⁻¹ d.data.far univ A
  proxy : JetBoundOn m 1 (v i)⁻¹ d.data.proxy univ A
  near : ‖d.data.near‖ ≤ A

end Stock

end

/-!
## Along the joint line

Price jets of the instantaneous formula on (label × line), to
simultaneously control spatial norms and chord errors. Every single
parameter (including the cradle) is moved with tiny slope. Thus even
mixed jets of the *location* are small, crucial because velocities
provided by wall/proxy fields are evaluated at this moving location.

We buy radius `v²` until the wall/proxy composition: shrinking to
radius `1` leaves strictly-positive-degree location jet ≤ `1/v`.
The fields still have this much radius even in the high-order
estimate with only "fragrant" inputs.
-/

section

open scoped Costs

variable [Scale] [Params] {i m b : ℕ}

abbrev radius (i : ℕ) := v i ^ 2

/-- A motion in stock space of prescribed tiny slope; and
constraints on the snapshot (only at the current parameter). -/
structure Flight (d : Label → Stock i m b) (x : Label) (A : ℝ) : Prop
    extends (d x).Range A where
  dPod : Slope (fun y => (d y).pod) (stretch i m)⁻¹
  dFog : Slope (fun y => (d y).data.fog) (stretch i m)⁻¹
  dSpeed : Slope (fun y => (d y).data.speed) (stretch i m)⁻¹
  dWide : Slope (fun y => (d y).data.wide) (stretch i m)⁻¹
  dMail : Slope (fun y => (d y).data.2) (stretch i m)⁻¹

private theorem Stock.Range.flight {d : Label → Stock i m b} {x A} (h : (d x).Range A)
    (slow : Slope d (stretch i m)⁻¹) : Flight d x A :=
  let s := slow.snd.fst
  ⟨h, slow.fst, s.fst, s.snd.fst, s.snd.snd, slow.snd.snd⟩

theorem Stock.Fits.pose {d : Stock i m b} (h : d.Fits) : d.dial.pose ∈ goodSim := by
  have h0 := (dist_eq_norm ..).ge.trans h.fog
  refine (dist_eq_norm ..).le.trans ?_
  change ‖(d.data.fog - calm).2.1‖ ≤ _
  pay [h0]

theorem Stock.Fits.main {d : Stock i m b} (h : d.Fits) : d.dial.main ∈ goodSim := by
  have h0 := (dist_eq_norm ..).ge.trans h.fog
  refine (dist_eq_norm ..).le.trans ?_
  change ‖(d.data.fog - calm).2.2‖ ≤ _
  pay [h0]

theorem Stock.Fits.rate {d : Stock i m b} (h : d.Fits) : |d.data.fog.1| ≤ 1 / 2 := by
  have h0 := (dist_eq_norm ..).ge.trans h.fog
  simpa using (norm_fst_le _).trans h0

private theorem r_pos (i : ℕ) [Room i] : 0 ≤ radius i := by pay []

variable [Room i]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem Slope.composed {f : Label → E} {x : Label}
    (h : Slope f (stretch i m)⁻¹) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : JetBoundAt m 1 1 g (f x) (fee m)) :
    JetBoundAt m 1 (radius i) (fun y => g (f y)) x (fee m) :=
  hg.comp' (h.jet m x (r_pos i)).smooth ((h.small m x (r_pos i)).trans (by pay []))

/-- Even at the large joint radius, positive-degree terms are
suppressed by the small slope; no loss at the `fee` scale. -/
private theorem Slope.smallMatrix {f : Label → Sim ℝ} {x : Label}
    (h : Slope f (stretch i m)⁻¹) {g : Sim ℝ → E}
    (hg : JetBoundAt m 1 1 g (f x) (fee m)) (h2 : ‖g (f x)‖ ≤ 2) :
    JetBoundAt m 1 (radius i) (fun y => g (f y)) x 4 := by
  have hle := jetSeminorm_comp_shrink hg.smooth (h.jet m x (r_pos i)).smooth
    (by pay []) (by pay []) ((h.small m x (r_pos i)).trans (mul_one _).ge)
  refine ⟨(h.composed hg).smooth, jetNorm_eq.le.trans ?_⟩
  pay [h2, hle, hg.hle]

private theorem fromLabel {g : Label → E} {x : Label}
    (hg : JetBoundAt m 1 (radius i) g x (window i)) :
    jetSeminorm m 1 1 g x ≤ (v i)⁻¹ := by
  conv_lhs => arg 3; rw [← inv_mul_cancel₀ (by pay [] : radius i ≠ 0)]
  exact (jetSeminorm_shrink (by pay []) (by pay [])).trans (by pay [hg.hle])

end

section
variable {f : Label → Sim ℝ} {x : Label}

private theorem Slope.wheel (h : Slope f (stretch i m)⁻¹) (hp : f x ∈ goodSim) :
    JetBoundAt m 1 (radius i) (fun y => lin (f y)) x 4 :=
  h.smallMatrix (jet_lin _ _ hp) (lin_bound hp)

private theorem Slope.reverse (h : Slope f (stretch i m)⁻¹) (hp : f x ∈ goodSim) :
    JetBoundAt m 1 (radius i) (fun y => inverseLin (f y)) x 4 :=
  h.smallMatrix (jet_inv _ _ hp) (inv_bound hp)

private theorem Slope.shift (h : Slope f (stretch i m)⁻¹) (hp : f x ∈ goodSim) :
    JetBoundAt m 1 (radius i) (fun y => vec (f y).2.2) x 4 := by
  have h₀ : ‖(f x).2.2‖ ≤ 1 / 2 := by
    have := (norm_snd_le _).trans ((norm_snd_le _).trans ((dist_eq_norm ..).ge.trans hp))
    simpa using this
  exact ((h.snd.snd.jet m x (r_pos i)).map vec).weaken (by pay [h₀, norm_vec])

end

namespace Flight

variable {d : Label → Stock i m b} {x : Label} {A : ℝ}

/-! First kinematics in the big radius. Allow `u` to cover both the
projected label (when small) and the frozen zero label. -/

section
variable {u : Label → R3} (hd : Flight d x A) (hu : JetBoundAt m 1 (radius i) u x (v i ^ 3))
include hd hu

private theorem anchor :
    JetBoundAt m 1 (radius i) (fun y => (d y).pod.anchor (u y)) x (window i / 512) := by
  have h := hd.dPod.fst
  exact (((h.fst.jet m x (r_pos i)).clm_apply hu).add (h.snd.jet m x (r_pos i))).weaken
    (by pay [hd.arm, hd.center])

private theorem pos :
    JetBoundAt m 1 (radius i) (fun y => (d y).dial.pos (d y).pod (u y)) x (window i / 32) := by
  have h := hd.dFog.snd.fst
  exact (((h.wheel hd.pose).clm_apply (hd.anchor hu)).add (h.shift hd.pose)).weaken
    (by pay [])

private theorem vel :
    JetBoundAt m 1 (radius i) (fun y => (d y).dial.vel (d y).pod (u y)) x (fee m * credit i ^ 8) := by
  have h := hd.dFog.snd.fst
  have hg := hd.dSpeed
  have hr := hd.dPod.snd.fst
  have h₁ := ((h.composed (jet_deriv _ _ hd.pose)).clm_apply
    (hg.jet m x (r_pos i))).clm_apply (hd.anchor hu)
  have h₂ := (h.wheel hd.pose).clm_apply (((hr.fst.jet m x (r_pos i)).clm_apply hu).add
    (hr.snd.jet m x (r_pos i)))
  simp only [Dial.vel, dlin_eq]
  exact ((h₁.add h₂).add ((hg.snd.snd.jet m x (r_pos i)).map vec)).weaken
    (by pay [hd.pod, hd.basic, norm_vec])

end

/-! Finish in unit radius; evaluation on location. -/

private theorem rateJet (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => (d y).dial.α) x 4 :=
  ((JetBoundAt.const (1 : ℝ)).add (hd.dFog.fst.jet m x zero_le_one)).weaken
    (by pay [hd.rate])

-- Both the field and the location vary with the joint parameter!
-- Expand field as fixed + linear variation; compose each at the location.
private theorem field {f : Label → MessageAt i m} {z : Label → R3}
    (ha : credit i ≤ A) (hs : Slope f (stretch i m)⁻¹)
    (hf : JetBoundOn m 1 (v i)⁻¹ (f x) univ A)
    (hz : JetBoundAt m 1 (radius i) z x (window i)) :
    JetBoundAt m 1 1 (fun y => (f y) (z y)) x (2 * A) := by
  obtain ⟨df, hdf, e⟩ := hs
  have h₁ := (hf _ trivial).comp' hz.smooth (fromLabel hz)
  have h₂ := (df.jetAt _).comp' hz.smooth ((fromLabel hz).trans (by pay []))
  conv => arg 4; ext y; rw [e x y]
  exact (h₁.add ((step m x zero_le_one).smul h₂)).weaken (by pay [ha, hdf])

private theorem wide [HarmTheory] (hd : Flight d x A) {z : Label → R3}
    (hz : JetBoundAt m 1 (radius i) z x (window i)) :
    JetBoundAt m 1 1 (fun y => wideEval ((window i)⁻¹ • z y) (d y).dial.wide) x
      (fee m * credit i ^ 2) := by
  have hg := ((hz.const_smul (window i)⁻¹).weaken (show _ ≤ 1 by pay [])).shrink
    (by pay [] : 1 ≤ radius i)
  exact (((jet_wideEval _ _ (mem_closedBall_zero_iff.mpr hg.norm_le)).comp
    (x := x) (f := fun y => (window i)⁻¹ • z y) hg).clm_apply
    (hd.dWide.jet m x zero_le_one)).weaken (by pay [hd.basic])

-- The proxy uses the location in main pose coordinates.
-- Still inside the window even at big radius.
private theorem wind [HarmTheory] (hd : Flight d x A) {z : Label → R3}
    (hz : JetBoundAt m 1 (radius i) z x (window i / 32)) :
    JetBoundAt m 1 1 (fun y => (d y).dial.wind (z y)) x (fee m * credit i ^ 3 * A) := by
  have h := hd.dFog.snd.snd
  have z' := hz.weaken (show _ ≤ window i by pay [])
  have w := hd.wide z'
  have fk := field hd.floor hd.dMail.fst hd.far z'
  have pk := field hd.floor hd.dMail.snd.fst hd.proxy
    (((h.reverse hd.main).clm_apply (hz.sub (h.shift hd.main))).weaken (by pay []))
  exact ((hd.rateJet.smul (w.add fk)).add
    (((h.wheel hd.main).shrink (by pay [])).clm_apply pk)).weaken (by pay [hd.floor])

private theorem inv (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => (d y).dial.inv (d y).pod) x (credit i ^ 2) :=
  ((hd.dPod.snd.snd.jet m x zero_le_one).clm_comp
    ((hd.dFog.snd.fst.reverse hd.pose).shrink (by pay []))).weaken
    (by pay [hd.pod])

private theorem drift [HarmTheory] (hd : Flight d x A) {u : Label → R3}
    (hu : JetBoundAt m 1 (radius i) u x (v i ^ 3)) :
    JetBoundAt m 1 1 (fun y => (d y).dial.drift (d y).pod (u y)) x (fee m * credit i ^ 11 * A) :=
  (hd.inv.clm_apply ((hd.wind (hd.pos hu)).sub ((hd.vel hu).shrink (by pay [])))).weaken
    (by pay [hd.floor])

private theorem dry [HarmTheory] (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => (d y).dry y.1) x (fee m ^ 2 * credit i ^ 12 * A) := by
  have frozen := hd.drift ((JetBoundAt.const (0 : R3)).weaken (by pay []))
  let L := ContinuousLinearMap.fst ℝ R3 ℝ
  -- Inside label bound v use the general estimate. Outside, cloak is zero.
  rcases le_or_gt ‖L x‖ (v i) with hx | hx
  · have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
    have cut := (jet_bump m _ trivial).precomp (z := x) ((cloakScale i)⁻¹ • L)
      (r := 1) (by pay [hL, Room.cloak (i := i)])
    have hu := hd.drift ((JetBoundAt.clm L).weaken (by pay [hL, hx]))
    exact (frozen.add (cut.smul (hu.sub frozen))).weaken (by pay [hd.floor])
  · refine (frozen.weaken (by pay [hd.floor])).congr ?_
    filter_upwards [L.continuous.norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have off : cloak i y.1 = 0 := cloak_eq_zero ((Room.cloak (i := i)).2.trans hy.le)
    rw [Stock.dry, Dial.dry, off, zero_smul, add_zero]

private theorem diffusion (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => (d y).dial.diffusivity (d y).pod) x (credit i ^ 5) := by
  have ht : ‖(transpCLM ℝ : Mat3 →L[ℝ] Mat3)‖ ≤ 1 :=
    (transpCLM ℝ).opNorm_le_bound zero_le_one fun M =>
      (norm_transp M).le.trans (one_mul _).ge
  exact ((hd.rateJet.mul (JetBoundAt.const (scalePower Expo.visc i ^ 2)⁻¹)).smul
    (hd.inv.clm_comp (hd.inv.map_of_le_one (transpCLM ℝ) ht))).weaken
    (by pay [Room.cool (i := i)])

private theorem wet (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => wet b (d y).dial) x (fee m * credit i * A) := by
  simp only [Propulsion.wet, Dial.power, div_eq_mul_inv]
  have h := hd.dFog.snd.fst.composed (jet_dilation _ _ hd.pose)
  exact ((hd.rateJet.mul (h.shrink (by pay []))).smul
    (hd.dMail.snd.snd.jet m x zero_le_one)).weaken (by pay [hd.near, hd.floor])

end Flight

abbrev rate (i m : ℕ) := (credit i * fee m) ^ 16

/-- Main joint-space estimate. -/
theorem Flight.view [HarmTheory] {d : Label → Stock i m b} {x A} (hd : Flight d x A) :
    JetBoundAt m 1 1 (fun y => (d y).view y.1) x (rate i m * A) :=
  (hd.dry.prodMk (hd.diffusion.prodMk hd.wet)).weaken (by pay [hd.floor])

end

/-! ## Chord estimates from the joint jet

Package instantaneous values as normed payloads, priced along
segments. Stretch the segment to length `D` so that the line
parameter moves every input slowly. A unit-radius joint jet through
`k+2` then gives the required chord through `k` in space.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Closed convex domain; take topology and scalar action via
NormedAddCommGroup and NormedSpace (also to speed up elaboration). -/
structure Region (p : E → Prop) : Prop where
  closed : IsClosed {x | p x}
  convex : Convex ℝ {x | p x}

private theorem Region.and {p q : E → Prop} (h : Region p) (k : Region q) :
    Region (fun x => p x ∧ q x) :=
  ⟨h.closed.and k.closed, h.convex.inter k.convex⟩

private theorem Region.fst {p : E → Prop} (h : Region p) :
    Region (fun x : E × F => p x.1) :=
  ⟨h.closed.preimage continuous_fst, fun _ hx _ hy => h.convex hx hy⟩

private theorem Region.snd {p : F → Prop} (h : Region p) :
    Region (fun x : E × F => p x.2) :=
  ⟨h.closed.preimage continuous_snd, fun _ hx _ hy => h.convex hx hy⟩

theorem budgetRegion {a : ℝ} : Region (fun x : E => ‖x‖ ≤ a) := by
  simp only [← mem_closedBall_zero_iff]
  exact ⟨Metric.isClosed_closedBall, convex_closedBall _ _⟩

private theorem mildRegion : Region (fun x => x ∈ mild) :=
  ⟨Metric.isClosed_closedBall, convex_closedBall _ _⟩

end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bounds at positions `0, 1, s` along a segment of length `d`. -/
structure Price (C d s : ℝ) (x y z : X) : Prop where
  bound : ‖x‖ ≤ C
  lip : ‖y - x‖ ≤ C * d
  chord : ‖z - x - s • (y - x)‖ ≤ C * s * d ^ 2

theorem Price.relax {C d s : ℝ} {x y z : X}
    (h : Price C d s x y z) (hd : 0 ≤ d) (hs : 0 ≤ s)
    {C' d'} (hle : C ≤ C') (hd' : d ≤ d') :
    Price C' d' s x y z :=
  ⟨h.bound.trans hle, by pay [hd, h.bound, h.lip, hle, hd'],
    by pay [hd, h.bound, h.chord, hs, hle, hd']⟩

theorem Price.zero {C d s : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    Price C d s (0 : X) 0 0 :=
  ⟨by simpa, by simp; positivity, by simp; positivity⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {D : ℝ}

/-! Pure joint-jet argument giving chord prices; no mention of
raw scales, budgets or kinematics. Here `D` is the *stretched* length,
`along` the inclusion at fraction `t` of that length.
-/

def along (D t : ℝ) (u : R3) : Label := (u, t * D)

private theorem small (k : ℕ) (D t : ℝ) (u : R3) :
    ContDiffAt ℝ k (along D t) u ∧ jetSeminorm k 1 1 (along D t) u ≤ 1 := by
  refine ⟨contDiffAt_id.prodMk contDiffAt_const, ?_⟩
  refine (jetSeminorm_prodMk contDiffAt_id contDiffAt_const).trans ?_
  rw [jetSeminorm_const, add_zero]
  exact jetSeminorm_id.trans (max_eq_right zero_le_one).le

private theorem step_size {t : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) (u : R3) :
    jetNorm k 1 1 (fun y => along D t y - along D 0 y) u ≤ t * D := by
  simp [along, Prod.norm_def, abs_of_nonneg, hD, ht]
  positivity

section
variable {f : Label → E} {A s : ℝ} (hD : 0 ≤ D)
  (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : R3, JetBoundAt (k + 2) 1 1 f (along D t u) A)
include hf

private theorem segmentJet {t : ℝ} (ht : t ∈ Icc 0 1) (u : R3) :
    JetBoundOn (k + 2) 1 1 f (segment ℝ (along D 0 u) (along D t u)) A := by
  rw [segment_eq_image]
  rintro _ ⟨q, hq, rfl⟩
  beta_reduce
  rw [show (1 - q) • along D 0 u + q • along D t u = along D (q * t) u from
    Prod.ext (by simp [along, ← add_smul]) (by simp [along, mul_assoc])]
  exact hf (q * t) ⟨by pay [hq.1, ht.1], by pay [hq.1, hq.2, ht.1, ht.2]⟩ u

include hD

private theorem lip (u : R3) :
    JetBoundAt k 1 1 (fun y => f (along D 1 y) - f (along D 0 y)) u ((k + 1) * A * D) := by
  have z := small k D 0 u
  have o := small k D 1 u
  simpa using ((segmentJet hf (t := 1) ⟨zero_le_one, le_rfl⟩ u).order
    (Nat.le_succ (k + 1))).comp_sub zero_lt_one z.1 o.1 z.2 o.2 (step_size zero_le_one hD u)

private theorem chord (hs : s ∈ Icc 0 1) (u : R3) :
    JetBoundAt k 1 1 (fun y => f (along D s y) - f (along D 0 y) -
        s • (f (along D 1 y) - f (along D 0 y))) u
      (2 * (k + 2 : ℝ) ^ 2 * A * s * D ^ 2) := by
  have rem {t} (ht : t ∈ Icc 0 1) :
      JetBoundAt k 1 1 (fun y => f (along D t y) - f (along D 0 y) -
          t • fderiv ℝ f (along D 0 y) (0, D)) u ((k + 2 : ℝ) ^ 2 * A * (t * D) ^ 2) := by
    have z := small k D 0 u
    have o := small k D t u
    have hs' (y) : along D t y - along D 0 y = t • ((0, D) : Label) := by simp [along]
    simpa only [hs', map_smul, max_self, Real.rpow_one, div_one] using
      (segmentJet hf ht u).comp_rem zero_lt_one z.1 o.1 z.2 o.2 (step_size ht.1 hD u)
  -- Subtract the two remainders (at s, and at 1 times s).
  have ha := (hf _ hs u).nonneg
  have g := (rem hs).sub ((rem (t := 1) ⟨zero_le_one, le_rfl⟩).const_smul s)
  simp only [one_smul, smul_sub, sub_sub_sub_cancel_right] at g ⊢
  exact g.weaken (by pay [ha, hs.1, hs.2, hD])
end

/-- Normalized payload through its `Read` projection.
If the projection admits inexpensive joint jets (after stretching by `w`)
and sees the full payload up to factor 2, obtain chord prices. -/
private theorem price {A w d s : ℝ} (hd : 0 ≤ d) (hw : 1 ≤ w) (hs : s ∈ Icc 0 1)
    (Read : X →ₗ[ℝ] (R3 → E))
    (low : ∀ {x : X} {M}, JetBoundOn k 1 1 (Read x) univ M → ‖x‖ ≤ 2 * M)
    (z : ℝ → X) (f : Label → E)
    (hf : ∀ t ∈ Icc 0 1, ∀ u, JetBoundAt (k + 2) 1 1 f (along (d * w) t u) A)
    (hz : ∀ t ∈ Icc 0 1, Read (z t) = fun u => f (along (d * w) t u)) :
    Price (4 * (k + 2 : ℝ) ^ 2 * A * w ^ 2) d s (z 0) (z 1) (z s) := by
  have o : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have e : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hD : 0 ≤ d * w := by pay [hd, hw]
  have hA := (hf _ o 0).nonneg
  have hk : 1 ≤ (k : ℝ) + 1 ∧ (k : ℝ) + 1 ≤ k + 2 :=
    ⟨by simp, by simp⟩
  constructor
  · refine (low (M := A) ?_).trans (by pay [hw, hA, hk])
    rw [hz _ o]
    intro u _
    have h := small k (d * w) 0 u
    exact ((hf _ o u).order (by omega : k ≤ _)).comp' h.1 h.2
  · refine (low (M := (k + 1 : ℝ) * A * (d * w)) ?_).trans ?_
    · rw [map_sub, hz _ o, hz _ e]
      exact fun u _ => lip hD hf u
    · pay [hw, hA, hk, hd]
  · refine (low (M := 2 * (k + 2 : ℝ) ^ 2 * A * s * (d * w) ^ 2) ?_).trans ?_
    · rw [map_sub, map_sub, map_smul, map_sub, hz _ o, hz _ e, hz _ hs]
      exact fun u _ => chord hD hf hs u
    · pay [hw, hA, hk, hd, hs.1]

-- Package the criterion: just check a uniform joint bound on lines of small slope.
private theorem onSegment {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A w s : ℝ} (hw : 1 ≤ w) (hs : s ∈ Icc 0 1)
    (Read : X →ₗ[ℝ] (R3 → E))
    (low : ∀ {x : X} {M}, JetBoundOn k 1 1 (Read x) univ M → ‖x‖ ≤ 2 * M)
    (out : Y → X) {P : Set Y} (hP : Region fun d => d ∈ P) (F : Y → R3 → E)
    (hF : ∀ d ∈ P, Read (out d) = F d)
    (hjoint : ∀ (d : Label → Y) (x), Slope d w⁻¹ → d x ∈ P →
      JetBoundAt (k + 2) 1 1 (fun y => F (d y) y.1) x A)
    {x y : Y} (hx : x ∈ P) (hy : y ∈ P) :
    Price (4 * (k + 2 : ℝ) ^ 2 * A * w ^ 2) ‖y - x‖ s
      (out x) (out y) (out (x + s • (y - x))) := by
  let D := ‖y - x‖ * w
  let dir := D⁻¹ • (y - x)
  have small : ‖dir‖ ≤ w⁻¹ := by pay [hw]
  have eq : D • dir = y - x := by
    by_cases h : y - x = 0
    · simp [dir, h]
    unfold dir
    rw [smul_smul, mul_inv_cancel₀, one_smul]
    exact mul_ne_zero (norm_ne_zero_iff.mpr h) (by pay [hw])
  let path (t : ℝ) := x + t • (y - x)
  have mem {t} (ht : t ∈ Icc 0 1) : path t ∈ P := hP.convex.add_smul_sub_mem hx hy ht
  let d (p : Label) := x + p.2 • dir
  have atPath (t u) : d (along D t u) = path t := by simp only [d, along, mul_smul, eq, path]
  have slow : Slope d w⁻¹ := ⟨dir, small, fun _ _ => by simp [d, sub_smul]⟩
  have H := price (A := A) (norm_nonneg (y - x)) hw hs Read low
    (fun t => out (path t)) (fun p => F (d p) p.1)
    (fun t ht u => hjoint _ _ slow ((atPath ..).symm ▸ mem ht))
    (fun t ht => (hF _ (mem ht)).trans (funext fun u =>
      congrArg (fun z => F z u) (atPath t u).symm))
  simpa [path] using H

end

/-! ## Apply to our throttle -/

/-- Instantaneous throttle, norming full drift through `b`, dry through `k`. -/
abbrev Slice (k b : ℕ) := (Sm b × Mat3) × Sm k

variable {k b : ℕ}

/-- Observe the slice; we can recover both full and dry drifts. -/
def observe : Slice k b →ₗ[ℝ] (R3 → View b) where
  toFun x u := (x.2 u, x.1.2, x.1.1 - x.2.atOrder b)
  map_add' x y := funext fun u => by simp [add_sub_add_comm]
  map_smul' c x := funext fun u => by simp [smul_sub]

theorem observe_low (hb : b ≤ k) {x : Slice k b} {A}
    (h : JetBoundOn k 1 1 (observe x) univ A) :
    ‖x‖ ≤ 2 * A := by
  have h₁ : ‖x.2‖ ≤ A := (Sm.norm_le_iff _).mpr h.fst
  have h₂ : ‖x.1.2‖ ≤ A := (h.snd.fst 0 trivial).norm_le
  have h₃ : ‖x.1.1 - x.2.atOrder b‖ ≤ A := (h.snd.snd 0 trivial).norm_le
  have h₄ : ‖x.1.1‖ ≤ 2 * A := by
    rw [← sub_add_cancel x.1.1 (x.2.atOrder b)]
    pay [h₁, h₃, x.2.norm_atOrder_le hb]
  rw [Prod.norm_def, Prod.norm_def]
  pay [h₁, h₂, h₄]

/-- Put a sufficiently regular field into `Sm`. -/
def pack (f : R3 → R3) : Sm 0 :=
  Classical.epsilon fun z => ⇑z = f

theorem pack_eq {f : R3 → R3} (hf : ∀ n, BoundedContDiff n f) : ⇑(pack f) = f :=
  Classical.epsilon_spec (p := fun z : Sm 0 => ⇑z = f) ⟨Sm.mk f hf, rfl⟩

open scoped Costs

variable [Scale] [Params] {i m : ℕ}

namespace Stock

/-- Slice from stock. If the data fit, it really gives the instantaneous
formula, as shown below by observing it.

Constructed from pod and dial only, so different grades (even
on data outside the constraints) are definitionally compatible. -/
def out (k : ℕ) (d : Stock i m b) : Slice k b :=
  let dry := pack d.dry
  ((dry.atOrder b + wet b d.dial, d.dial.diffusivity d.pod), dry.atOrder k)

def regrade (k : ℕ) (d : Stock i m b) : Stock i k b :=
  (d.pod, d.data.regrade k b)

/-- Convex pricing domain. -/
def box (i m b : ℕ) (A : ℝ) : Set (Stock i m b) :=
  {d | d.Fits ∧ ‖d‖ ≤ A}

theorem boxRegion (A) : Region (fun d => d ∈ box i m b A) := by
  simp only [box, Set.mem_ofPred_eq, fits_iff]
  exact (budgetRegion.fst.fst.fst.and (budgetRegion.snd.fst.fst.and
    (mildRegion.fst.fst.snd.and (budgetRegion.fst.and budgetRegion.fst.snd)))).and budgetRegion

variable [Room i] {d : Stock i m b} {A : ℝ}

theorem inRange (ha : credit i ≤ A) (hd : d ∈ box i m b A) : d.Range A :=
  ⟨hd.1, ha, (d.data.far.jetOn.shrink (by pay [])).weaken (by pay [hd.2]),
    (d.data.proxy.jetOn.shrink (by pay [])).weaken (by pay [hd.2]), by pay [hd.2]⟩

variable [HarmTheory]

/-- Instantaneous bound in the current grade (consider stationary flight). -/
theorem Range.view (h : d.Range A) : JetBoundOn m 1 1 d.view univ (rate i m * A) := by
  intro u _
  have f : Flight (fun _ => d) (along 0 0 u) A := h.flight (slope_const d (by pay []))
  obtain ⟨a, b⟩ := small m 0 0 u
  exact f.view.comp' a b

-- All-grade spatial regularity: regrade, allow any necessary cost and apply.
theorem Fits.pack (h : d.Fits) : ⇑(pack d.dry) = d.dry :=
  pack_eq fun k => by
    have hm : (d.regrade k).Fits := ⟨h.arm, h.center, h.fog, h.pod, h.basic⟩
    exact ⟨_, (inRange (le_max_left ..) ⟨hm, le_max_right ..⟩).view.fst⟩

theorem Fits.observe (k) (h : d.Fits) : observe (d.out k) = d.view := by
  funext u
  refine Prod.ext (congrFun h.pack _) (Prod.ext rfl ?_)
  exact add_sub_cancel_left _ _

abbrev cost (i m : ℕ) (A : ℝ) :=
  (credit i * fee m) ^ 64 * A

/-- Chord price, at full strength through the measured near-field grade. -/
theorem price (hb : b ≤ k) (ha : credit i ≤ A) {s : ℝ} (hs : s ∈ Icc 0 1)
    {x y} (hx : x ∈ box i (k + 2) b A) (hy : y ∈ box i (k + 2) b A) :
    Price (cost i (k + 2) A) ‖y - x‖ s (out k x) (out k y) (out k (x + s • (y - x))) := by
  have h : 1 ≤ stretch i (k + 2) := by pay []
  have kpay : (k : ℝ) + 2 ≤ fee (k + 2) := by
    refine le_trans ?_ (le_fee (k + 2))
    simp
  exact (onSegment (A := rate i (k + 2) * A) h hs observe (observe_low hb)
    (out k) (boxRegion A) Stock.view (fun d hd => hd.1.observe _)
    (fun _ _ sf hd => ((inRange ha hd).flight sf).view) hx hy).relax
      (norm_nonneg _) hs.1 (by pay [Nat.cast_nonneg (α := ℝ) k, kpay, ha]) le_rfl

end Stock
end StableCascade.CascadeTransport.Raw.Propulsion

end

end OAI.MathematicalPhysics.NavierStokes
