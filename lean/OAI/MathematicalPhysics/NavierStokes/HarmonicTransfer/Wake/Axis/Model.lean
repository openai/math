module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PhaseLiftedCharacteristic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.Charge
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Integer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake.Axis
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

/-!
## Detecting lifted fields by sampling

The pullback of a physical equation to the phase chart supplies data
where the independent phase is given by the coordinates. At a fixed phase
we get a fine lattice of time samples (unless the sampling line vanishes,
when we already have all phases). Thus for fields slow in time, zero at
the sampled points implies zero.
-/

@[expose] public section

open BroadInversion.Bridge (PhysPt place)
open BroadInversion.Ray (slack)

/-- Region of true equations, where axial cutoff is one. -/
def wake : Set Site := {x ∈ chart | Hot x}

/-- Within the time tile. -/
def patch : Set Site := {x ∈ fatTile.dom | Hot x}

lemma patch_sub : patch ⊆ wake := fun _ hx => ⟨tileMem hx.1, hx.2⟩

lemma openWake : IsOpen wake :=
  openChart.inter (isOpen_lt continuous_const z.continuous)

lemma openPatch : IsOpen patch :=
  fatTile.isOpen.inter (isOpen_lt continuous_const z.continuous)

lemma Pickup.At.patch {g : Pickup} {p} (h : g.At p) : g.site p ∈ patch :=
  ⟨h.tile, h.hot⟩

variable {x : Site}

private abbrev gap := ‖kd‖⁻¹

/-! ### Fine sampling -/

private lemma roundPhase (a : 𝓡) : ∃ e, wave e = 1 ∧ ‖e - a‖ ≤ 1 := by
  have hp : 0 < 2 * cpi := mul_pos (by norm_num) cpi_pos
  obtain ⟨k, hk, h⟩ := exists_cInt_shift a hp
  refine ⟨_, wave_two_pi_mul hk, ?_⟩
  rw [norm_sub_rev]
  simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg _) h

private lemma tick_eq (x : Site) (r : 𝓡) :
    x + r • et = here (t x + r) (z x) (y x) (q x) (φ x) := by
  rcases x with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩
  simp [et, here]

private lemma tick (hx : x ∈ patch) {r : 𝓡} (hr : ‖r‖ ≤ 1) : x + r • et ∈ patch := by
  have ta : t x + r ∈ timeTile.dom :=
    Time.shift (show t x ∈ timeTile.dom from hx.1.1.1.1.1)
      (by rw [add_sub_cancel_left]; exact hr.trans (by tfast))
  rw [tick_eq]
  exact ⟨⟨⟨⟨⟨ta, trivial⟩, hx.1.1.1.2⟩, hx.1.1.2⟩, trivial⟩, hx.2⟩

/-- Physical coordinates of a site with given angles. -/
def mark (x : Site) (θ ψ : 𝓡) := place (surf x) θ ψ (q x)

lemma Sample.pick {θ ψ : 𝓡} (hs : Sample (mark x θ ψ) (φ x)) (hx : x ∈ patch) :
    ∃ g : Pickup, g.At (mark x θ ψ) ∧ g.site (mark x θ ψ) = x := by
  obtain ⟨g, hg, e⟩ := hs
  have eq : g.site (mark x θ ψ) = x := Prod.ext rfl e.symm
  exact ⟨g, ⟨⟨BroadInversion.Bridge.placeY_mem.mpr hx.1.1.1, hx.1.1.2⟩, eq.symm ▸ hx.2, hg⟩, eq⟩

private lemma nearby (hx : x ∈ patch) :
    ∃ (r : 𝓡) (g : Pickup) (p : PhysPt), ‖r‖ ≤ gap ∧ g.At p ∧ g.site p = x + r • et := by
  obtain ⟨l, hl⟩ := Line.exists_valid (q x)
  let a := φ x - l.ω * (z x / q x - t x)
  obtain ⟨r, e, he, hr, eq⟩ :
      ∃ r e : 𝓡, (wave e = 1 ∨ l = 0) ∧ ‖r‖ ≤ gap ∧ e - a = l.ω * r := by
    rcases hl with hv | ⟨hz, _⟩
    · obtain ⟨e, he, hr⟩ := roundPhase a
      have hp : l.ω ≠ 0 := norm_pos_iff.mp (lt_trans one_pos hv.one_lt)
      refine ⟨(e - a) / l.ω, e, .inl he, ?_, (mul_div_cancel₀ _ hp).symm⟩
      rw [norm_div, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) hr).trans
        (inv_anti₀ (by tfast) hv.norm_ge)
    · exact ⟨0, a, .inr hz, by rw [norm_zero]; tfast, by simp⟩
  let x' := here (t x + r) (z x) (y x) (q x) (φ x)
  have e' : x + r • et = x' := tick_eq ..
  have hp : x' ∈ patch := e' ▸ tick hx (hr.trans (by tfast))
  have hs : l.ω * (z x / q x - (t x + r)) + e = φ x := by
    rw [← sub_sub, mul_sub, ← eq]
    unfold a
    ring
  have sample : Sample (mark x' 0 0) (φ x') := by
    refine ⟨⟨l, e, he⟩, hl, ?_⟩
    change φ x = l.ω * (z x / q x - (t x + r)) + l.m * 0 + l.r * 0 + e
    simpa only [mul_zero, add_zero] using hs.symm
  obtain ⟨g, h, eq'⟩ := sample.pick hp
  exact ⟨r, g, _, hr, h, eq'.trans e'.symm⟩

/-! ### Sampling determines slow equations -/

/-- Reduced cap so that macro geometry has bounds for these directions too. -/
abbrev partialCap := box ξ 1 slack⁻¹ ‖B‖⁻¹ 1

lemma partial_sub : partialCap ⊆ cap :=
  box_mono le_rfl le_rfl (by tfast) le_rfl le_rfl

private lemma unitTime : et ∈ partialCap := by
  refine ⟨⟨⟨⟨show ‖(1 : 𝓡)‖ ≤ ξ by rw [norm_one]; tfast,
    zero_ball zero_le_one⟩, zero_ball ?_⟩, zero_ball ?_⟩, zero_ball zero_le_one⟩ <;> tfast

abbrev Testable (f : Site → 𝓡) := JReg patch partialCap f

namespace Testable

variable {f g : Site → 𝓡}

lemma detect_zero (hf : Testable f)
    (h : ∀ (g : Pickup) p, g.At p → f (g.site p) = 0)
    (hx : x ∈ patch) : f x = 0 := by
  obtain ⟨A, j⟩ := hf.jetNorm
  have thick : JetThick patch {et} := by
    rintro y hy _ rfl s hs
    exact tick hy hs.le
  refine norm_le_zero_iff.mp ((AbsorptionTest.boundsOn (fun y => ‖f y‖) patch).absorb_zero
    (by tfast : gap < 1) ⟨A, fun _ hy => (j _ hy).norm⟩ ?_ x hx)
  intro M hM hb y hy
  have promote := hf.reg.interp openPatch Subset.rfl thick.step
    (fun _ hz => (j _ hz).mono_set (singleton_subset_iff.mpr unitTime)) hb
  obtain ⟨r, g, p, hr, hp, e⟩ := nearby hy
  rw [← norm_neg, ← zero_sub, ← h g p hp, e]
  have seg (s) (hs : s ∈ uIcc 0 r) : y + s • et ∈ patch :=
    tick hy ((dc_norm_step hs).trans (hr.trans (by tfast)))
  refine le_trans (hf.reg.ni.dc_dirDerivWithin hf.reg.diff seg ?_)
    (mul_le_mul_of_nonneg_right hr hM.le)
  intro s hs
  rw [dirDerivWithin_of_mem_nhds (openPatch.mem_nhds (seg _ hs))]
  exact ((promote _ (seg _ hs)).cd (mem_singleton _)).norm

lemma direction (hf : Testable f) (v) : Testable (dirDerivWithin univ v f) := by
  have m : partialCap ∈ 𝓝 0 := by
    unfold partialCap box
    refine prod_mem_nhds (prod_mem_nhds (prod_mem_nhds
      (prod_mem_nhds (um_box_mem_nhds ?_) (um_box_mem_nhds one_pos))
      (um_box_mem_nhds ?_)) (um_box_mem_nhds ?_))
      (um_box_mem_nhds one_pos) <;> tfast
  obtain ⟨r, hr, hm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  obtain ⟨_, j⟩ := hf.jetNorm
  exact ⟨hf.reg.cds_univ openPatch [v], _,
    fun _ hx => (j _ hx).dirDerivWithin_of_ball_subset hr hm v⟩

lemma detect (hf : Testable f) (hg : Testable g)
    (h : ∀ (r : Pickup) p, r.At p → f (r.site p) = g (r.site p))
    (hx : x ∈ patch) : f x = g x :=
  sub_eq_zero.mp (detect_zero (hf.sub hg) (fun r p hp => sub_eq_zero.mpr (h r p hp)) hx)

lemma read {F} (hf : Packet F) : Testable (readout F) :=
  ⟨(read_reg _).mono (fun _ h => h.1), _, fun _ hx =>
    (read_jet hf hx.1 hx.2.lit).mono_set partial_sub⟩

variable (s : Stream)

lemma speed : Testable s.wind.u :=
  ⟨s.wind.regU.mono (fun _ h => (patch_sub h).1), _, fun _ hx =>
    (s.wind.jetU (patch_sub hx).1).mono_set partial_sub⟩

lemma velocity : Testable s.wind.w :=
  ⟨s.wind.regW.mono (fun _ h => (patch_sub h).1), E, fun _ hx =>
    ((s.wind.jetW _ (patch_sub hx).1).mono_set partial_sub).mono
      (div_le_self (by tfast) (one_le_zSpan _))⟩

lemma drift (hf : Testable f) : Testable (s.drift f) := by
  have e : s.drift f = fun x =>
      dirDerivWithin univ et f x + s.wind.u x * dirDerivWithin univ ez f x +
        s.wind.w x * dirDerivWithin univ eQ f x := by
    funext x
    rw [Stream.drift, s.slide_eq]
    simp only [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul]
    rfl
  rw [e]
  exact ((hf.direction _).add ((speed s).mul (hf.direction _))).add
    ((velocity s).mul (hf.direction _))

lemma div : Testable s.div :=
  ((speed s).direction _).add ((velocity s).direction _)

end Testable

/-! ### Mass conservation in the lift -/

namespace Stream.Plays

variable {s : Stream} {r : Motion}
open TrigonometricField Motion

lemma continuity (hr : s.Plays r) {m} (hm : Packet m)
    (he : r.m = Packet.playQ m)
    (hc : dt r.m + dz r.j + da (r.m * r.v) + Motion.dq (r.m * r.w) = 0)
    (hx : x ∈ patch) :
    s.drift (readout m) x + readout m x * s.div x = 0 := by
  refine Testable.detect_zero ((Testable.drift s (Testable.read hm)).add
    ((Testable.read hm).mul (Testable.div s))) ?_ hx
  have e : r.D r.m + r.m * (dz r.u + da r.v + Motion.dq r.w) = 0 :=
    (cont_expand_fld r.m r.u r.v r.w).symm.trans hc
  intro g p hp
  have m_eq (p) (hp : g.At p) : r.m p = readout m (g.site p) := by
    rw [he, hp.read_eq hm]
  have d := hr.drift_at hp r.m
    ((read_reg _).regAt (fatTile.isOpen.mem_nhds hp.tile)) m_eq
  apply (algebraMap 𝓡 𝓒).injective
  rw [map_add, map_mul, map_zero, ← d, ← m_eq p hp, ← hr.div_at hp]
  exact congrArg (fun f : PhysQ => f p) e

end Stream.Plays

end

/-!
## Newtonian description

A stronger description for a stream in the wake:

* a slow radius profile;
* a momentum replacing angular velocity;
* a slow acceleration law.

The momentum and acceleration will not require the speed coordinate (`q`)
as an extra variable. This is important because we want to follow
trajectories back to much smaller axial coordinate, but retain smooth
dependence at the larger scale. The momentum is conserved and we can
differentiate through the acceleration at the larger scale.

We use states `t,z,y,U,L` (axial velocity U, momentum L). Product layout
is the same as in `Site`; `U` and `L` name the last two projections.
-/

@[expose] public section

open BroadInversion.Ray (slack Surf)
open BroadInversion.Jac (longWake)

variable {x : Site}

lemma surface_mem (hx : x ∈ wake) : surf x ∈ longWake :=
  ⟨hx.1.times, hx.1.layer, hx.2.deep⟩

abbrev surfaceCap : Set Surf := (ball ξ ×ˢ ball ξ) ×ˢ ball slack⁻¹

/-- Squared radius data, extended early. -/
structure SurfaceData where
  area : Surf → 𝓡
  areaReg : RegularOn area longWake
  areaError : ∀ x ∈ longWake, JetBound surfaceCap (fun x => area x - 1) x E

abbrev State := (Surf × 𝓡) × 𝓡
abbrev U : State →L[𝓡] 𝓡 := q
abbrev L : State →L[𝓡] 𝓡 := φ

def states : Set State := (longWake ×ˢ {a | ‖a‖ = 1}) ×ˢ ball E
abbrev stateCap := box ξ ξ slack⁻¹ 1 E

variable {u : State}

lemma velocity_jet (hu : u ∈ states) : JetBound stateCap U u 1 :=
  (CJetOffset.of_clm _ zero_le_one (fun _ h => h.1.2)).cjet (le_of_eq hu.1.2)

lemma momentum_jet (hu : u ∈ states) : JetBound stateCap L u E :=
  (CJetOffset.of_clm _ (by tfast) (fun _ h => h.2)).cjet hu.2

structure Setting extends Stream, SurfaceData

namespace Setting
variable (s : Setting)

def momentum (x) := s.area (surf x) * s.v x

/-- Factor converting angular momentum to angular velocity. -/
def factor (u : State) := (s.area (surf u))⁻¹

end Setting

section

def Setting.state (s : Setting) (x : Site) : State :=
  ((surf x, s.wind.u x), s.momentum x)

/-! ### The axioms and basic consequences -/

structure Newton extends Setting where
  force : State → 𝓡
  accel : ∀ u ∈ states, JetBound stateCap force u (E / ξ)
  ax : ∀ x ∈ wake, toSetting.toStream.drift toSetting.toStream.wind.u x = force (toSetting.state x)
  torque : ∀ x ∈ wake, toSetting.toStream.drift toSetting.momentum x = 0

end

namespace Setting

variable (s : Setting) {r : Surf}

lemma area_jet (hr : r ∈ longWake) : JetBound surfaceCap s.area r 1 :=
  (s.areaError r hr).of_sub_one (by tfast)

lemma area_unit (hr : r ∈ longWake) : ‖s.area r‖ = 1 :=
  um_eq_one ((s.areaError r hr).norm.trans_lt (by tfast))

lemma area_ne (hr : r ∈ longWake) : s.area r ≠ 0 :=
  norm_ne_zero_iff.mp ((s.area_unit hr).trans_ne one_ne_zero)

lemma reg_factor : RegularOn s.factor states :=
  (s.areaReg.comp (by fun_prop) (fun _ h => h.1.1)).inv (fun _ h => s.area_ne h.1.1)

lemma factor_error (hu : u ∈ states) :
    JetBound stateCap (fun u => s.factor u - 1) u E :=
  ((s.areaError _ hu.1.1).inv_sub_one (by tfast)).comp_linear surf (fun _ h => h.1.1)

lemma jet_factor (hu : u ∈ states) : JetBound stateCap s.factor u 1 :=
  (s.factor_error hu).of_sub_one (by tfast)

lemma reg_momentum : RegularOn s.momentum wake :=
  (s.areaReg.comp (by fun_prop) (fun _ => surface_mem)).mul
    (s.reg.mono (fun _ h => h.1))

private lemma project {x} (hx : x ∈ partialCap) : surf x ∈ surfaceCap :=
  ⟨⟨hx.1.1.1.1, le_trans (show ‖z x‖ ≤ 1 from hx.1.1.1.2) (by tfast)⟩, hx.1.1.2⟩

lemma jet_momentum (hx : x ∈ wake) : JetBound partialCap s.momentum x E :=
  (((s.area_jet (surface_mem hx)).comp_linear surf (fun _ => project)).mul
    ((s.jet hx.1).mono_set partial_sub)).mono (one_mul _).le

lemma test_momentum : Testable s.momentum :=
  ⟨s.reg_momentum.mono patch_sub, E, fun _ hx => s.jet_momentum (patch_sub hx)⟩

lemma state_mem (hx : x ∈ wake) : s.state x ∈ states :=
  ⟨⟨surface_mem hx, s.wind.unorm hx.1⟩, (s.jet_momentum hx).norm⟩

lemma state_reg : RegularOn s.state wake :=
  (RegularOn.prod (by fun_prop) (s.wind.regU.mono (fun _ h => h.1))).prod s.reg_momentum

lemma state_jet (hx : x ∈ wake) : PositiveOrderJetBound partialCap s.state x stateCap :=
  ((PositiveOrderJetBound.of_clm (Q := surfaceCap) surf
    ⟨⟨zero_ball (by tfast), zero_ball (by tfast)⟩, zero_ball (by tfast)⟩
    (fun _ => project)).prod ((s.wind.jetU hx.1).mono_set partial_sub).toOffset.toMap).prod
      (s.jet_momentum hx).toOffset.toMap

lemma vel_eq (hx : x ∈ wake) :
    s.v x = s.momentum x * s.factor (s.state x) := by
  rw [momentum, factor, mul_comm (s.area _), mul_assoc]
  change _ = _ * (_ * (s.area (surf x))⁻¹)
  rw [mul_inv_cancel₀ (s.area_ne (surface_mem hx)), mul_one]

end Setting

end

/-!
## From a slow reference to Newtonian descriptions

Construct the acceleration law as a polynomial in state variables
with slow coefficients, via the identities for the Jacobi calculation.
We need only a coarse estimate here; e.g., in the axial equation the
radial acceleration multiplies a small slope so we can bound it by 1.

This description is first read off at physical-phase samples; we use
detection for equations in the full phase chart.
-/

namespace Reconstruct
open BroadInversion.Jac TrigonometricField

variable {x : Site} {s : Setting} {g : Pickup} {p : BroadInversion.Bridge.PhysPt}

private lemma macro_sub : surfaceCap ⊆ macroCap := by
  rintro r ⟨⟨ht, hz⟩, hy⟩
  refine ⟨?_, le_trans (show ‖r.2‖ ≤ _ from hy) (by tfast)⟩
  rw [Prod.norm_def]
  exact le_trans (show _ ≤ ξ from max_le ht hz) (by tfast)

variable (n : Milieu)

/-- Read any reference coefficient priced in the Jacobi calculus
as a regular state expression. Unlike the later reading in ray
coordinates, we don't need a small spin scale here. -/
lemma at_state (h : s.Plays n.b.l) {f r} (hf : n.Coef f r) :
    ∃ a : State → 𝓒, RegularOn a states ∧
      (∀ u ∈ states, JetBound stateCap a u (r 1)) ∧
      ∀ (g : Pickup) p, g.At p → f p = a (s.state (g.site p)) := by
  induction hf with
  | mono _ he ih =>
    obtain ⟨_, b, j, e⟩ := ih
    exact ⟨_, b, fun u hu => (j u hu).mono (he _ (by tfast) le_rfl), e⟩
  | one =>
    exact ⟨_, .const 1, fun _ _ => (JetBound.const 1).mono (by simp), fun _ _ _ => rfl⟩
  | neg _ ih =>
    obtain ⟨_, b, j, e⟩ := ih
    exact ⟨_, b.neg, fun u hu => (j u hu).neg,
      fun g p hp => congrArg Neg.neg (e g p hp)⟩
  | add _ _ i k =>
    obtain ⟨_, b, j, e⟩ := i
    obtain ⟨_, b', j', e'⟩ := k
    exact ⟨_, b.add b', fun u hu => (j u hu).add (j' u hu),
      fun g p hp => congrArg₂ (· + ·) (e g p hp) (e' g p hp)⟩
  | mul _ _ i k =>
    obtain ⟨_, b, j, e⟩ := i
    obtain ⟨_, b', j', e'⟩ := k
    exact ⟨_, b.mul b', fun u hu => (j u hu).mul (j' u hu),
      fun g p hp => congrArg₂ (· * ·) (e g p hp) (e' g p hp)⟩
  | off hf =>
    exact ⟨_, .const 0, fun _ _ => JetBound.zero le_rfl,
      fun _ _ hp => hf _ hp.mem hp.hot.deep⟩
  | slow hf =>
    obtain ⟨a, b, j, e⟩ := hf
    exact ⟨fun u => a (surf u), b.comp (by fun_prop) (fun _ hu => hu.1.1),
      fun u hu => (j (surf u) hu.1.1).comp_linear surf (fun _ hv => macro_sub hv.1.1),
      fun _ _ hp => e _ hp.mem hp.hot.deep⟩
  | axial =>
    exact ⟨_, (show RegularOn U states by fun_prop).ofReal,
      fun _ hu => (velocity_jet hu).ofReal, fun _ _ hp => (h.matching hp).u⟩
  | angular =>
    exact ⟨_, ((show RegularOn L states by fun_prop).mul s.reg_factor).ofReal,
      fun _ hu => (((momentum_jet hu).mul (s.jet_factor hu)).mono (by tfast)).ofReal,
      fun _ _ hp => (h.matching hp).v.trans
        (congrArg _ (s.vel_eq (patch_sub hp.patch)))⟩

lemma accel_tile (h : s.Plays n.b.l) :
    ∃ a : State → 𝓡, (∀ u ∈ states, JetBound stateCap a u (E / ξ)) ∧
      ∀ x ∈ patch, s.drift s.wind.u x = a (s.state x) := by
  obtain ⟨f, hf, jf, ef⟩ := at_state n h (n.cDu.mono (s := fun _ => E / ξ)
    (fun _ _ _ => by tfast))
  refine ⟨_, fun _ hu => (jf _ hu).cre, fun x hx => ?_⟩
  have m : Testable (fun x => cre (f (s.state x))) :=
    ⟨(hf.cre.comp s.state_reg (fun _ => s.state_mem)).mono patch_sub, _,
      fun _ hx => ((jf _ (s.state_mem (patch_sub hx))).comp (s.state_jet (patch_sub hx))).cre⟩
  apply (Testable.drift s.toStream (Testable.speed _)).detect m _ hx
  intro g p hp
  have he := ef _ _ hp
  rw [Milieu.D, h.drift_at hp _ (s.wind.regU.regAt (openChart.mem_nhds hp.chart))
    (fun _ hy => (h.matching hy).u)] at he
  rw [← he, cre_ofReal]

lemma dormant (s : Setting) (hx : x ∈ wake) (he : InverseSweeps.Plain (t x)) :
    s.drift s.wind.u x = 0 ∧ s.drift s.momentum x = 0 := by
  have ha : ∀ᶠ y in 𝓝 x, s.wind.u y = q y ∧ s.momentum y = 0 := by
    filter_upwards [openChart.mem_nhds hx.1, (t.continuous.tendsto x) (Iio_mem_nhds he)]
      with y hy he
    have h := s.early hy he
    rw [s.speed_eq, h.1, add_zero, Setting.momentum, h.2.1, mul_zero]
    exact ⟨rfl, rfl⟩
  constructor
  · rw [Stream.drift, via (HasRegularDerivAlongAt.id.clm q) (ha.mono (fun _ => And.left))]
    exact (s.early hx.1 he).2.2
  · exact via (.const 0) (ha.mono (fun _ => And.right))

lemma accel (h : s.Plays n.b.l) :
    ∃ a : State → 𝓡, (∀ u ∈ states, JetBound stateCap a u (E / ξ)) ∧
      ∀ x ∈ wake, s.drift s.wind.u x = a (s.state x) := by
  obtain ⟨a, j, eq⟩ := accel_tile n h
  let m := Time.start + emissionTimescale
  refine ⟨fun u => Time.step m (t u) * a u, ?_, ?_⟩
  · intro u hu
    have k : JetBound stateCap (fun u => Time.step m (t u)) u 1 :=
      (Time.jet_step m _).comp_linear t (fun _ hv =>
        le_trans (show ‖t _‖ ≤ ξ from hv.1.1.1.1) (by tfast))
    exact (k.mul (j _ hu)).mono (one_mul _).le
  · intro x hx
    change _ = Time.step m (t x) * _
    by_cases ht : x ∈ fatTile.dom
    · rw [← eq _ ⟨ht, hx.2⟩]
      rcases le_or_gt m (t x) with hm | hm
      · rw [Time.step_one hm, one_mul]
      · rw [(dormant s hx hm).1, mul_zero]
    · have h := not_tile hx.1 ht
      rw [(dormant s hx (InverseSweeps.plain_start.mono h.le)).1, Time.step_zero _, zero_mul]
      unfold m; linarith [show 0 < emissionTimescale from cpowN_pos _]

lemma geometry : ∃ r : SurfaceData,
    ∀ (g : Pickup) p, g.At p → r.area (surf (g.site p)) = cre (n.C p) := by
  obtain ⟨a, h, j, e⟩ := n.smoothC
  refine ⟨⟨_, h.cre.add (.const 1), ?_⟩, ?_⟩
  · intro x hx
    simp only [add_sub_cancel_right]
    exact ((j _ hx).cre.mono_set macro_sub).mono (by tfast)
  · intro g p hp
    change cre (a (drop p)) + 1 = _
    rw [← e p hp.mem hp.hot.deep, TrigonometricField.sub_apply,
      map_sub, one_apply, cre_one, sub_add_cancel]

/-! ### Angular momentum -/

lemma angular (h : s.Plays n.b.l)
    (ha : ∀ (g : Pickup) p, g.At p → s.area (surf (g.site p)) = cre (n.C p))
    {f} (hf : Packet f) (hs : n.C * n.v = Packet.playQ f) :
    (∀ x ∈ patch, s.momentum x = readout f x) ∧ (∀ x ∈ wake, s.drift s.momentum x = 0) := by
  have eq : ∀ x ∈ patch, s.momentum x = readout f x := by
    intro x hx
    apply s.test_momentum.detect (Testable.read hf) _ hx
    intro g p hp
    have ev : n.v p = s.v (g.site p) := (h.matching hp).v
    have e := hp.read_eq hf
    rw [← hs, TrigonometricField.mul_apply, ev] at e
    rw [Setting.momentum, ha g p hp]
    simpa [cre_mul] using congrArg cre e
  refine ⟨eq, fun x hx => ?_⟩
  by_cases ht : x ∈ fatTile.dom
  · apply (Testable.drift s.toStream s.test_momentum).detect_zero _ ⟨ht, hx.2⟩
    intro g p hp
    have m_eq : ∀ y, g.At y → (n.C * n.v) y = s.momentum (g.site y) :=
      fun y hy => by rw [hs, eq _ hy.patch, hy.read_eq hf]
    have e : n.b.l.D (n.C * n.v) p + (BroadInversion.Jac.pull n.b.pa) p +
        n.r p * da n.z p = 0 :=
      congrArg (fun f : PhysQ => f p) n.refOk.angular
    have hz := s.reg_momentum.regAt (openWake.mem_nhds (patch_sub hp.patch))
    rw [n.off_pa p hp.mem hp.hot.deep, n.axis_z p hp.mem hp.hot.deep, mul_zero,
        add_zero, add_zero, h.drift_at hp _ hz m_eq] at e
    exact (algebraMap 𝓡 𝓒).injective (e.trans (map_zero _).symm)
  · exact (dormant s hx (InverseSweeps.plain_start.mono (not_tile hx.1 ht).le)).2

end Reconstruct

open Reconstruct

public lemma describe {i x b v f m}
    (h : BroadInversion.Paths.Ready i x b v f m) :
    ∃ s : Newton, s.Plays x.l ∧ ∀ y ∈ patch, s.momentum y = readout f y := by
  let n : BroadInversion.Jac.Milieu := ⟨x, h.ok, h.slow⟩
  obtain ⟨r, hr⟩ := geometry n
  let s : Setting := ⟨⟨b, v, h.vel_z, h.vel_a⟩, r⟩
  have hp : s.Plays n.b.l := ⟨h.axial, h.turn, h.drift⟩
  obtain ⟨eq, d⟩ := angular n hp hr h.angular h.momentum
  obtain ⟨a, j, w⟩ := accel n hp
  exact ⟨⟨s, a, j, w, d⟩, hp, eq⟩

end HarmonicTransfer.Wake.Axis
end

end OAI.MathematicalPhysics.NavierStokes
