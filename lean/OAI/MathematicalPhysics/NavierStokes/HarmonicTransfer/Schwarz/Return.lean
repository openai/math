module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Widths
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigExtract
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Returning the cylinder signal

Read through the eye, decompose the physical angular samples into a
packet, window them and integrate the mean flux. For the latter,
we have been given the requisite bound directly as a primitive.

This builds both through-field corrections in the solver (one from
the global-self discrepancy, one from incident changes).

The `EchoAPI` proof here has three parts:

* scalar signal operator: cut and optionally take primitive;
* estimate spatial derivatives at the eye;
* read, take angular coefficients, send.

## Sending a signal through a window

The feedback return reads potential and radial velocity data near
center. Before returning to the cylinder, we cut this signal off
at an intermediate axial scale. But first, in the radial mean, we
integrate the signal axially. We have an estimate for this special
primitive from a disk flux test.

Here is the corresponding scalar operator. `button` is the optional
integration; `dim` is our large-scale cutoff; `stroke` is their
combination.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

section
variable [Scale]

namespace Relay

open Segment Set Filter
open scoped Topology

variable {s : Segment} {x : 𝓡 × 𝓡} {M : ℝ}

abbrev room : ℝ := scalePowerNorm 0.103
abbrev hear (x : 𝓡 × 𝓡) := ‖x.2‖ ≤ scalePowerNorm 0.104
abbrev seat (x : 𝓡 × 𝓡) := ‖x.2‖ ≤ scalePowerNorm 0.102

def dim (x : 𝓡 × 𝓡) : 𝓒 := ccut (ns 0.103) x.2

theorem dim_jet (x) : JetBound {v | ‖v.2‖ ≤ room} dim x 1 :=
  ((cjet_ccut_of_le (by tfast) (by tfast : room ≤ ‖ns 0.103‖) _).comp_snd (fun _ h => h)).ofReal

theorem seated (hx : seat x) : dim =ᶠ[𝓝 x] fun _ => 1 := by
  have h : ‖x.2‖ < ‖ns 0.103‖ := lt_of_le_of_lt hx (by tfast)
  filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  rw [dim, ccut_eq_one_of_lt (by tfast) hy, map_one]

theorem unheard (hx : ¬ hear x) : dim =ᶠ[𝓝 x] fun _ => 0 := by
  have h : ‖ns 0.103‖ < ‖x.2‖ := lt_of_le_of_lt (by tfast) (not_le.mp hx)
  filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [dim, ccut_eq_zero_of_lt (by tfast) hy, map_zero]

section Button

def button (b : Bool) (f : TrigonometricField s.slab) (x : 𝓡 × 𝓡) : 𝓒 :=
  match b with
  | false => f x
  | true => intervalIntegral 0 x.2 fun w => f (x.1, w)

def send (b : Bool) (f : TrigonometricField s.slab) (x : 𝓡 × 𝓡) : 𝓒 :=
  dim x * button b f x

theorem slice (f : TrigonometricField s.slab) (hx : x ∈ s.slab.dom) {I} :
    NearlyInternalOn (fun w => f (x.1, w)) I :=
  (f.reg.comp ((RegularOn.const _).prod .id) (fun _ _ => ⟨hx.1, trivial⟩)).ni

theorem reg_send (b) (f : TrigonometricField s.slab) : RegularOn (send b f) s.slab.dom := by
  refine ((regular_ccut _).after RegularOn.id.snd).ofReal.mul (g := button b f) ?_
  cases b
  · exact f.reg
  · exact RegularOn.ci (f.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd)
      (fun _ h => ⟨h.1.1, trivial⟩)) (.const _) RegularOn.id.snd
      (.of_isOpen s.slab.isOpen) s.slab.isOpen.uniqueDiffOn

variable {f : TrigonometricField s.slab} {R X : ℝ}

theorem button_jet (hx : x ∈ s.slab.dom) (ha : hear x)
    (hX : X ≤ room)
    (he : JetBound (ball R ×ˢ ball X) f x M)
    (hf : ∀ w, ‖w‖ ≤ scalePowerNorm 0.104 → JetBound (ball R) (fun t => f (t, w)) x.1 M) :
    JetBound (ball R ×ˢ ball X) (button true f) x (scalePowerNorm 0.104 * M) := by
  -- First the integral with endpoint held fixed at x.2: uses pure
  -- time estimates, since axial widths may change along the path.
  have j : JetBound (ball R ×ˢ ball X)
    (fun y => intervalIntegral 0 x.2 fun w => f (y.1, w)) x (scalePowerNorm 0.104 * M) :=
    (JetBound.ci
      (f.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ h => ⟨h.1.1, trivial⟩))
      s.slab.isOpen hx fun w hw =>
        (hf w ((dc_norm_step hw).trans ha)).comp_fst (fun _ h => h.1)).mono
      (mul_le_mul_of_nonneg_right (by rwa [sub_zero]) he.nonneg)
  -- Then continue integrating near x.2: only joint data at x.
  let flip := (ContinuousLinearEquiv.prodComm 𝓡 𝓡 𝓡).toContinuousLinearMap
  have g : RegularOn (fun p => f (p.2, p.1)) (univ ×ˢ s.tile.dom) :=
    f.reg.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ h => ⟨h.2, trivial⟩)
  have k := g.cjet_intervalIntegral_first (A := M)
    (Q := ball R) isOpen_univ s.tile.isOpen ordConnected_univ
    (mem_univ x.2) (x := (x.2, x.1)) ⟨trivial, hx.1⟩
    (by
      rintro w hw
      simp only [uIcc_self, mem_singleton_iff] at hw
      subst w
      exact he.comp_linear flip (x := (x.2, x.1)) fun _ h => ⟨h.2, mem_closedBall_zero_iff.mp h.1⟩)
    (hX.trans (by tfast : room ≤ scalePowerNorm 0.104)) (by rw [sub_self, norm_zero]; tfast)
  refine (j.add_same (k.comp_linear flip fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2, h.1⟩)).congr ?_
  filter_upwards [s.slab.isOpen.mem_nhds hx] with y hy
  exact (intervalIntegral_add_adjacent (slice f hy) (slice f hy)).symm

theorem silent (b) (f : TrigonometricField s.slab) (ha : ¬ hear x) :
    send b f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [unheard ha] with y hy
  rw [send, hy, zero_mul]

theorem send_jet (b) (hx : x ∈ s.slab.dom)
    (hX : X ≤ room)
    (he : hear x → JetBound (ball R ×ˢ ball X) f x M)
    (hf : ∀ w, ‖w‖ ≤ scalePowerNorm 0.104 → JetBound (ball R) (fun t => f (t, w)) x.1 M) :
    JetBound (ball R ×ˢ ball X) (send b f) x (scalePowerNorm 0.104 * M) := by
  have hm := (hf 0 (norm_zero.trans_le (by tfast))).nonneg
  by_cases ha : hear x
  · have j : JetBound (ball R ×ˢ ball X) dim x 1 := (dim_jet x).mono_set fun _ h => le_trans h.2 hX
    refine (j.mul (g := button b f) ?_).mono (one_mul _).le
    cases b
    · exact (he ha).mono (le_mul_of_one_le_left hm (by tfast))
    · exact button_jet hx ha hX (he ha) hf
  · refine ((JetBound.const 0).mono (by rw [norm_zero]; exact mul_nonneg (by tfast) hm)).congr ?_
    exact silent _ _ ha

theorem send_cap (b) (f : TrigonometricField s.slab) (hx : x ∈ s.slab.dom) :
    JetBound s.slab.cap (send b f) x (scalePowerNorm 0.104 * ‖f‖) := by
  exact send_jet b hx (X := yaw) (by tfast) (fun _ => f.jet hx)
    fun w _ => (f.jet (x := (x.1, w))
      ⟨hx.1, trivial⟩).left fun _ h => ⟨h, norm_zero.trans_le (by tfast)⟩

end Button

theorem apply_send (b) (f : TrigonometricField s.slab) (hx : x ∈ s.slab.dom) :
    TrigonometricField.build s.slab (send b f) x = send b f x :=
  TrigonometricField.build_apply ⟨reg_send b f, _, fun _ => send_cap b f⟩ hx

def strokeₗ (b : Bool) : TrigonometricField s.slab →ₗ[𝓡] TrigonometricField s.slab where
  toFun f := TrigonometricField.build _ (send b f)
  map_add' f g := TrigonometricField.ext fun x hx => by
    rw [TrigonometricField.add_apply, apply_send _ _ hx, apply_send _ _ hx, apply_send _ _ hx,
      send, send, send, ← mul_add]
    cases b
    · rfl
    · rw [button, button, button, ← intervalIntegral_add (slice f hx) (slice g hx)]
      rfl
  map_smul' c f := TrigonometricField.ext fun x hx => by
    rw [RingHom.id_apply, TrigonometricField.smul_apply,
      apply_send _ _ hx, apply_send _ _ hx, send, send,
      ← mul_smul_comm]
    cases b
    · rfl
    · rw [button, button, ← intervalIntegral_smul (slice f hx)]
      rfl

theorem stroke_bound (b) (f : TrigonometricField s.slab) :
    ‖strokeₗ b f‖ ≤ scalePowerNorm 0.104 * ‖f‖ := TrigonometricField.norm_le fun _ hx => by
  rw [show strokeₗ b f = TrigonometricField.build _ (send b f) from rfl, apply_send _ _ hx]
  exact (send_cap b f hx).norm

def stroke (b : Bool) : TrigonometricField s.slab →L[𝓡] TrigonometricField s.slab :=
  (strokeₗ b).mkContinuous _ (stroke_bound b)

variable {f : TrigonometricField s.slab}

theorem stroke_eq (b) (f : TrigonometricField s.slab) (hx : x ∈ s.slab.dom) :
    stroke b f =ᶠ[𝓝 x] send b f :=
  mem_of_superset (s.slab.isOpen.mem_nhds hx) fun _ h => apply_send b f h

theorem stroke_star (b) (f : TrigonometricField s.slab) : stroke b (star f) = star (stroke b f) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [TrigonometricField.star_apply, (stroke_eq _ _ hx).self_of_nhds, (stroke_eq _ _ hx).self_of_nhds,
    send, send, star_mul', show star (dim x) = dim x by simp [dim]]
  congr 1
  cases b
  · rfl
  · exact intervalIntegral_clm (slice f hx) (starL' 𝓡).toContinuousLinearMap

theorem stroke_sync (b) {s' : Segment} {g : TrigonometricField s'.slab}
    (hx : x ∈ s.slab.dom) (hx' : x ∈ s'.slab.dom)
    (h : ∀ w, f (x.1, w) = g (x.1, w)) :
    stroke b f x = stroke b g x := by
  rw [(stroke_eq _ _ hx).self_of_nhds, (stroke_eq _ _ hx').self_of_nhds, send, send]
  congr 1
  cases b
  · exact h x.2
  · exact congrArg (intervalIntegral 0 x.2) (funext h)

theorem stroke_false (hx : x ∈ s.slab.dom) (hp : seat x) :
    stroke false f x = f x := by
  rw [(stroke_eq _ _ hx).self_of_nhds, send, (seated hp).self_of_nhds, one_mul, button]

theorem stroke_true (hx : x ∈ s.slab.dom) (hp : seat x) :
    TrigonometricField.pd (0, 1) (stroke true f) x = f x := by
  have hd := hasDerivWithinAt_intervalIntegral ordConnected_univ
    (slice f hx) (mem_univ 0) (mem_univ x.2)
  rw [hasDerivWithinAt_univ] at hd
  let g (z : 𝓡) := (x.1, z)
  have hg : HasDerivAt g (0, 1) x.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  refine ((stroke true f).along hg hx).unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [hg.continuousAt.eventually (stroke_eq true f hx),
    hg.continuousAt.eventually (seated hp)] with y hy h
  rw [hy, send, h, one_mul, button]

/-! ## Estimates -/

def Mellows (f : TrigonometricField s.slab) :=
  ∃ M, ∀ x ∈ s.slab.dom, hear x → JetBound (s.directions x) f x M

def Quiet (f : TrigonometricField s.slab) (M : ℝ) :=
  ∀ x ∈ s.slab.dom, JetBound (s.directions x) f x M

theorem Quiet.sharpen {B} (h : Quiet f B) (hb : ∀ x ∈ s.slab.dom, ‖f x‖ ≤ M) :
    Quiet f M := by
  obtain ⟨ht, hz⟩ := rates_iff.mpr ⟨_, h⟩
  exact fun _ hx => (Segment.jet ht hz hx).mono (TrigonometricField.norm_le hb)

theorem stroke_quiet (b) (hf : Mellows f) (hM : 0 ≤ M)
    (h : ∀ x ∈ s.slab.dom, hear x → ‖button b f x‖ ≤ M) : Quiet (stroke b f) M := by
  obtain ⟨A, hf⟩ := hf
  refine Quiet.sharpen (B := scalePowerNorm 0.104 * A) ?_ ?_
  · intro x hx
    exact (send_jet b hx ((run_le hx.1).trans (by tfast)) (hf x hx) fun w hw =>
      (hf (x.1, w) ⟨hx.1, trivial⟩ hw).left fun _ h => ⟨h, Neck.zero_mem_steps
        (zero_le_one.trans (run_one hx.1))⟩).congr (stroke_eq _ _ hx)
  · intro x hx
    rw [(stroke_eq _ _ hx).self_of_nhds]
    by_cases he : hear x
    · exact um_mul_left (dim_jet x).norm (h x hx he)
    · rwa [(silent _ _ he).self_of_nhds, norm_zero]

theorem Quiet.axial (h : Quiet f M) : Quiet (TrigonometricField.pd (0, 1) f) M :=
  fun x hx => TrigonometricField.jet_pd hx (h x hx) (of_small hx.1 (by simp) (by simp))

theorem stroke_axial (hf : Mellows f)
    (hb : ∀ x ∈ s.slab.dom, hear x → ‖f x‖ ≤ cost 6)
    (h : ∀ x ∈ s.slab.dom, hear x → ‖TrigonometricField.pd (0, 1) f x‖ ≤ cost (-1.7)) :
    Quiet (TrigonometricField.pd (0, 1) (stroke false f)) (cost (-1.7)) := by
  have q := stroke_quiet false hf (by tfast : 0 ≤ cost 6) hb
  refine q.axial.sharpen fun x hx => ?_
  rw [TrigonometricField.pd_germ hx (stroke_eq _ _ hx)]
  by_cases he : hear x
  · change ‖dirDerivWithin _ _ (fun y => dim y * f y) _‖ ≤ _
    rw [(dim_jet x).reg.cdr.dirDerivWithin_mul
      (f.jet hx).reg.cdr, ← TrigonometricField.pd_apply _ _ hx]
    refine um_add ?_ (um_mul_left (dim_jet x).norm (h x hx he))
    rw [norm_mul]
    have dc := ((dim_jet x).dirDerivWithin_of_smul_mem (c := ns 0.103) (v := (0, 1)) (by tfast)
      (by show ‖ns 0.103 * 1‖ ≤ room; tfast)).norm
    exact (mul_le_mul dc (hb x hx he) (norm_nonneg _) (by tfast)).trans (by tfast)
  · rw [dirDerivWithin_congr_near (silent _ _ he), dirDerivWithin_const, norm_zero]
    tfast

end Relay

/-!
## Potential smallness read off from velocities

Spatial derivatives of the potential in collar coordinates are
controlled simply by velocities via the vacuum equations. Pull
this through to the eye for turning a potential into feedback.
-/

namespace Eye

variable {s : Segment}

theorem three (y : Face × 𝓡) {d} (hd : d ∈ Neck.box 0 1 1 ×ˢ Column.heightTile.cap)
    {f : TrigonometricField s.skin.sky} {M : ℝ}
    (h : ‖s.column.dh f y‖ ≤ M) (x : ‖s.column.dx f y‖ ≤ M)
    (a : ‖s.column.da f y‖ ≤ M) :
    ‖TrigonometricField.pd d f y‖ ≤ M := by
  rcases d with ⟨⟨⟨t, p⟩, q⟩, r⟩
  have e : t = 0 := norm_le_zero_iff.mp hd.1.1.1
  have he : (((t, p), q), r) =
      r • ((0, 1) : Face × 𝓡) + p • (Face.ex, 0) + q • (Face.ea, 0) := by
    simp [e, Face.ex, Face.ea]
  rw [he]
  simp only [TrigonometricField.pd_add_dir, TrigonometricField.pd_smul_dir,
    TrigonometricField.add_apply, TrigonometricField.smul_apply]
  exact um_add (um_add (um_smul_left (le_trans (le_of_lt hd.2) (by tfast)) h)
    (um_smul_left hd.1.1.2 x)) (um_smul_left hd.1.2 a)

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

open Bow.Eye in
theorem gentle {a : Sky} (ha : Clear a) {x : Face} (hx : x ∈ s.skin.dom) (he : Relay.hear x.1)
    {d} (hd : d ∈ Neck.box 0 1 1) :
    ‖TrigonometricField.pd d (scan (a s).φ) x‖ ≤ cost (-1.7) := by
  have k : Core (point x) := locate_core hx.1.1 (le_trans he (by tfast))
  let y := view x
  have j : Site s.skin y.1 y.2 := ⟨k, mem hx⟩
  have m : y.1 ∈ ringZone s (scalePowerNorm 0.104) :=
    ⟨j.mem.1, locate_le hx.1.1 (by tfast) he⟩
  have vel : ‖((a s).via fun f => f y).v‖ ≤ cost (-1.7) := by
    rw [show y = eye x.1.1 x.1.2 x.2 from (eye_eq_view k _).symm]
    exact ha.vel s _ hx.1.1 _ he _
  obtain ⟨vr, vza⟩ := max_le_iff.mp vel
  obtain ⟨vz, va⟩ := max_le_iff.mp vza
  rw [scan, TrigonometricField.pd_pull_apply _ _ _ hx]
  apply three y ((window (by constructor <;> tfast) x).maps [d] (by simpa using hd) (by simp))
  · exact (congrArg norm (j.gh (ha.vac s) m)).trans_le vr
  · exact (congrArg norm (j.gx (ha.vac s) m)).trans_le
      (um_add (um_mul_left ((norm_X j.core).trans (by tfast)) vr)
        (um_mul_left (norm_Z j.core).le vz))
  · exact (congrArg norm (j.ga (ha.vac s) m)).trans_le (um_mul_left j.radius.le va)

end Eye

namespace Relay

open Label Packet Set Filter
open scoped Topology
variable {s : Segment} {x : 𝓡 × 𝓡}

/-! ## Angular coefficients -/

theorem mean {p : Packet s.slab} {f : TrigonometricField s.skin} (hf : Represents p f)
    (hx : x ∈ s.slab.dom) : p 0 x = intervalIntegral 0 1 (fun u => f (x, 2 * cpi * u)) := by
  simpa [TrigonometricField.ac] using hf.coeff 0 hx

/-! ## The tube -/

abbrev key (b : Bool) (i : Label) := if i = 0 then b else false

/-- Send each angular coefficient. Take primitive only for radial mean. -/
def waveguide (b : Bool) : Packet s.slab →L[𝓡] Packet s.slab :=
  Pack.diag (fun i => stroke (key b i))
    (by tfast : 0 ≤ scalePowerNorm 0.104) (fun _ => stroke_bound _)

theorem waveguide_apply (b) (p : Packet s.slab) (i) :
    waveguide b p i = stroke (key b i) (p i) := rfl

-- For the mean, remember the axial derivative in packet reduction.
theorem pull_red {p : Packet s.slab} (ang : Angular p) (b) (i) :
    red (waveguide b p) i = if i = 0 then TrigonometricField.pd (0, 1) (stroke b (p i))
                              else stroke false (p i) := by
  rw [red_apply, waveguide_apply, key]
  by_cases h : i = 0
  · subst i
    simp only [map_zero, ↓reduceIte, cr_zero, inv_one, one_smul]
    rfl
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hm : m i = 0
  · have hi : i ≠ ofAngle (m i) := by rw [hm, map_zero]; exact h
    rw [ite_eq_left hm, ang i hi, map_zero, map_zero, smul_zero]
  · rw [ite_eq_right hm]

theorem potential (p : Packet s.slab)
    (hx : x ∈ s.slab.dom) (hp : seat x) (θ) :
    eval x θ (waveguide false p) = eval x θ p := by
  refine eval_congr fun i => ?_
  rw [waveguide_apply, key, ite_self]
  exact stroke_false hx hp

theorem radial {p : Packet s.slab} (ang : Angular p)
    (hx : x ∈ s.slab.dom) (hp : seat x) (θ) :
    eval x θ (red (waveguide true p)) = eval x θ p := by
  refine eval_congr fun i => ?_
  rw [pull_red ang]
  split
  · exact stroke_true hx hp
  · exact stroke_false hx hp

/-! ## Sky fields -/

local instance : Double Segment.slab where
  pre _ hx he := ⟨Segment.mem_pre hx.1 he, trivial⟩

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

def read (f : TrigonometricField s.skin.sky) : Packet s.slab :=
  TrigonometricField.extractAngular (Eye.scan f)

theorem read_rep {f : TrigonometricField s.skin.sky} (hf : f.Trig (Face.ea, 0)) :
    Represents (read f) (Eye.scan f) :=
  (Eye.scan_trig hf).represents rfl

theorem read_fit {f : ∀ s : Segment, TrigonometricField s.skin.sky}
    (ch : Chord (Face.ea, 0) f)
    (z : ∀ s : Segment, s.column.Over {y | y ∈ s.skin.dom ∧ Overlap y.1.1} (f s) 0) :
    Trace.Fits (fun s => read (f s)) := by
  have rep s := read_rep (ch.trig s)
  constructor
  · intro s
    have h := (rep s).star
    rw [← Eye.scan_star, ch.real] at h
    exact h.unique (rep s)
  · intro s i hi
    exact (rep s).angular i (fun e => hi (by rw [e, tl_ofAngle]))
  · intro i x hx he
    by_cases hi : i = ofAngle (m i)
    · have hx' := Double.pre hx he
      rw [hi, (rep _).coeff _ hx', (rep _).coeff _ hx]
      refine congrArg _ (funext fun θ => ?_)
      rw [Eye.scan_at _ ⟨hx', trivial⟩, Eye.scan_at _ ⟨hx, trivial⟩]
      exact ch.sync _ (Eye.mem ⟨hx, trivial⟩) he
    · rw [(rep _).angular i hi, (rep _).angular i hi]
      rfl
  · intro s i x hx ho
    exact norm_le_zero_iff.mp ((rep s).angular.bound hx (fun θ => by
      have hy := Eye.mem (s := s) (p := (x, θ)) ⟨hx, trivial⟩
      rw [(rep s).eval_eq _ hx, Eye.scan_at _ ⟨hx, trivial⟩]
      exact le_of_eq_of_le (congrArg norm (z s _ ⟨hy.1, ho⟩ _ hy.2))
        (show ‖(0 : 𝓒)‖ ≤ 0 from norm_zero.le)) i)

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem waveguide_fit (b) {p : Trace} (hp : p.Fits) :
    Trace.Fits (fun s => waveguide b (p s)) where
  real s := by
    refine Pack.ext fun i => ?_
    rw [Pack.star_apply, waveguide_apply, waveguide_apply, ← stroke_star,
      ← Pack.star_apply, hp.real]
    simp only [key, neg_eq_zero]
  low s i hi := by rw [waveguide_apply, hp.low s i hi, map_zero]
  sync i x hx he := by
    rw [waveguide_apply, waveguide_apply]
    exact stroke_sync _ (Double.pre hx he) hx (fun w => hp.sync i _ ⟨hx.1, trivial⟩ he)
  blank s i x hx ho := by
    rw [waveguide_apply, stroke_sync _ (g := 0) hx hx (fun _ => hp.blank s i _ ⟨hx.1, trivial⟩ ho),
      map_zero]; rfl

theorem read_disc {f : 𝓡 → TrigonometricField s.skin.sky} (h : Disc f)
    (hf : ∀ z, ‖z‖ < 1 → (f z).Trig (Face.ea, 0)) :
    Disc (fun z => read (f z)) :=
  Represents.disc rfl (h.map (Eye.scan.restrictScalars 𝓡))
    (fun z hz => read_rep (hf z hz))

/-! ## Evidence from clear sky -/

variable {a : Sky}
section
variable (ha : Clear a)
include ha

theorem signal_pot (i) (hx : x ∈ s.slab.dom) (he : hear x) :
    JetBound (s.directions x) (read (a s).φ i) x (cost 6) :=
  (read_rep (ha.chord.φ.trig _)).jet rfl hx (fun θ =>
    (ha.pot s _ hx.1 _ he θ).congr (Eye.scan_eye _ hx (le_trans he (by tfast)) θ)) i

theorem signal_vel (i) : Mellows (read (a s).v.r i) := by
  obtain ⟨M, h⟩ := ha.radial s
  refine ⟨M, fun x hx he => (read_rep (ha.chord.r.trig _)).jet rfl hx (fun θ => ?_) i⟩
  exact (h _ hx.1 _ he θ).congr (Eye.scan_eye _ hx (le_trans he (by tfast)) θ)

theorem vel_bound (i : Label) (hx : x ∈ s.slab.dom) (he : hear x) :
    ‖read (a s).v.r i x‖ ≤ cost (-1.7) := by
  have rp := read_rep (ha.chord.r.trig s)
  refine rp.angular.bound hx (fun θ => ?_) i
  have e := (Eye.scan_eye (a s).v.r hx (le_trans he (by tfast)) θ).self_of_nhds
  beta_reduce at e
  rw [rp.eval_eq _ hx, e]
  exact (max_le_iff.mp (ha.vel s _ hx.1 _ he θ)).1

theorem axial_tiny (i : Label) (hx : x ∈ s.slab.dom) (he : hear x) :
    ‖TrigonometricField.pd (0, 1) (read (a s).φ i) x‖ ≤ cost (-1.7) := by
  have rp := (read_rep (ha.chord.φ.trig s)).pd rfl (0, 1)
  rw [← Packet.pd_apply]
  exact rp.angular.bound hx (fun θ => by
    rw [rp.eval_eq _ hx]
    exact Eye.gentle ha ⟨hx, trivial⟩ he (by simp [Neck.box, Neck.steps])) i

theorem angle_tiny (i : Label) (hi : i ≠ 0) (hx : x ∈ s.slab.dom) (he : hear x) :
    ‖read (a s).φ i x‖ ≤ cost (-1.7) := by
  have rp := read_rep (ha.chord.φ.trig s)
  by_cases hm : m i = 0
  · rw [rp.angular i (by rw [hm, map_zero]; exact hi), TrigonometricField.zero_apply, norm_zero]
    tfast
  have ang := rp.da rfl
  have h := ang.angular.bound hx (B := cost (-1.7)) (fun θ => by
    rw [ang.eval_eq _ hx]
    exact Eye.gentle ha ⟨hx, trivial⟩ he (by simp [Neck.box, Neck.steps])) i
  rwa [da_apply, TrigonometricField.smul_apply, norm_smul, norm_im_eq hm, one_mul] at h

theorem heart (hx : x ∈ s.slab.dom) (he : hear x) :
    ‖button true (read (a s).v.r 0) x‖ ≤ cost (-1.7) := by
  rw [button]
  refine le_of_eq_of_le (congrArg norm ?_) (ha.mean s _ hx.1 _ he)
  refine intervalIntegral_congr fun w hw => ?_
  have hw' : (x.1, w) ∈ s.slab.dom := ⟨hx.1, trivial⟩
  rw [mean (read_rep (ha.chord.r.trig s)) hw']
  congr 1
  ext u
  exact (Eye.scan_eye _ hw' ((dc_norm_step hw).trans (le_trans he (by tfast))) _).self_of_nhds

theorem pot : Trace.Small (fun s => waveguide false (read (a s).φ)) (cost 6) := by
  intro s i
  rw [waveguide_apply, key, ite_self]
  exact stroke_quiet _ ⟨_, fun _ => signal_pot ha _⟩ (by tfast)
    (fun _ hx he => (signal_pot ha _ hx he).norm)

theorem grad : Trace.Small (fun s => red (waveguide false (read (a s).φ))) (cost (-1.7)) := by
  intro s i
  have mel : Mellows (read (a s).φ i) := ⟨_, fun _ => signal_pot ha _⟩
  rw [pull_red (read_rep (ha.chord.φ.trig s)).angular]
  split
  · exact stroke_axial mel (fun _ hx he => (signal_pot ha _ hx he).norm)
      (fun _ => axial_tiny ha i)
  · exact stroke_quiet _ mel (by tfast) (fun _ => angle_tiny ha i ‹_›)

theorem flux : Trace.Small (fun s => waveguide true (read (a s).v.r)) (cost (-1.7)) := by
  intro s i
  rw [waveguide_apply]
  by_cases hi : i = 0
  · subst i
    rw [key, ite_eq_left rfl]
    exact stroke_quiet _ (signal_vel ha _) (by tfast) (fun _ => heart ha)
  rw [key, ite_eq_right hi]
  exact stroke_quiet _ (signal_vel ha _) (by tfast) (fun _ => vel_bound ha i)

end

variable [Capacity]

def returnEcho (a : Sky) (g : Cap.Goal) : Common :=
  (fun s => waveguide false (read (a s).φ),
   fun s => waveguide true (read (a s).v.r), g)

theorem fit (ha : Clear a) {g : Cap.Goal} (slow : ∀ l, Cap.Slow .wide (g l))
    (small : ‖g‖ ≤ cost (-1.7)) :
    (returnEcho a g).Fits (cost 6) (cost (-1.7)) :=
  ⟨waveguide_fit false (read_fit ha.chord.φ (fun s => (ha.blank s).φ)),
   waveguide_fit true (read_fit ha.chord.r (fun s => (ha.blank s).r)),
   pot ha, grad ha, flux ha, slow, small⟩

theorem returns (ha : Clear a) (g : Cap.Goal) (s) :
    AtRing (scalePowerNorm 0.102) (a s) ((returnEcho a g).pair s) := by
  intro t ht x hx θ
  have hc : Core x := hx.trans (by tfast)
  have hx' : (t, boost t x) ∈ s.slab.dom := ⟨ht, trivial⟩
  have hp : seat (t, boost t x) := boost_le ht hc (by tfast) hx
  have p := read_rep (ha.chord.φ.trig s)
  have r := read_rep (ha.chord.r.trig s)
  constructor
  · exact (((potential _ hx' hp θ).trans (p.eval_eq _ hx' θ)).trans
      (Eye.scan_boost (ha.chord.φ.periodic s) ht hc θ)).symm
  · exact (((radial r.angular hx' hp θ).trans (r.eval_eq _ hx' θ)).trans
      (Eye.scan_boost (ha.chord.r.periodic s) ht hc θ)).symm

theorem disc {a : 𝓡 → Sky} {g : 𝓡 → Cap.Goal}
    (ha : ∀ z, ‖z‖ < 1 → Clear (a z)) (da : Disc a) (dg : Disc g) :
    Disc (fun z => returnEcho (a z) (g z)) := by
  unfold returnEcho
  refine Disc.prodMk (Disc.pi fun s =>
    (read_disc (da.apply s).fst (fun z hz => (ha z hz).chord.φ.trig s)).map
      (waveguide false)) ?_
  exact Disc.prodMk (Disc.pi fun s =>
    (read_disc (da.apply s).snd.fst (fun z hz => (ha z hz).chord.r.trig s)).map
      (waveguide true)) dg

abbrev relay : Echo := ⟨returnEcho⟩

attribute [local instance] relay

theorem relay_valid : EchoAPI where
  echo_fit := fit
  echo_tell _ _ := rfl
  echo_ring := returns
  echo_disc := disc

end Relay
end

public section

theorem step_echo : WStep (FarApart Capacity EmissionCurve.Props) (Echo : EchoAPI) := by
  filter_upwards
  intros
  exact ⟨Relay.relay, Relay.relay_valid⟩

end
end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
