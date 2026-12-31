module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Ticket
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProofsFilm
public import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Frame estimates for strong strokes

Paper III, §§RD, RO. The frame is at some point in the script
(after some of the strong strokes). Continuing along the script
means updating by the next shear.

* Stroke calculations. The `Key` selects a phase; the amplitude
  can vary in space. Also handle families (near-internality).
* The invariant (`Track`, `TrackAt`): prices along the journey,
  control of variation and sector clearance. Thus good estimates
  for the instantaneous response to the next stroke.
* Frame drift. The primitive defining the shear
  goes through earlier (possibly deeper) price regimes.
* Sector behavior through temporal arcs. The critical
  stroke (fast clock) must respect a sweep bound.
* Spin update through strokes: an axial coefficient.
  On the long journey this gives the flatness we need,
  and controls how we pass through radial tilts.
-/

open OAI.Analysis AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo
variable [Scale]

/-! ## The stroke operations -/

variable [p : Params]

/-- A history (frame or stress) as a function also of position. -/
abbrev History := AsymptoticVector3 → Path

/-- The phase wave pushed through the frame. -/
def dual (F : History) (w : Key) (x : AsymptoticVector3) (t : 𝓡) :=
  (F x t)⁻¹ᵀ *ᵥ w.k x

/-- Receive a covector in the instantaneous tangent response. -/
def echo (F : History) (w : Key) (x : AsymptoticVector3) (t : 𝓡) (v : AsymptoticVector3) :=
  Stroke.projector (dual F w x t) *ᵥ ((F x t)⁻¹ᵀ *ᵥ v)

/-- Unit response vector. -/
def unitN (F : History) (w : Key) (x : AsymptoticVector3) (t : 𝓡) :=
  echo F w x t (E.frame x).kx

/-- Stroke of amplitude a at this label. -/
def light (F : History) (w : Key) (x : AsymptoticVector3) (a : 𝓡) :=
  Stroke.flash (F x) (w.k x) (a • (E.frame x).kx)

/-- Unit stress probe (square of `unitN`, see `unitProbe_eq`). -/
def unitProbe (F : History) (w : Key) : History :=
  fun x => probe grid (E.frame x) w.j w.c (F x)

/-- Data for inserting one shear. The amplitude `a` includes
the `ν⁻¹` factor. -/
structure Shear where
  key : Key
  a : AsymptoticVector3 → 𝓡

namespace Shear

def stroke (s : Shear) (F : History) (x) := light F s.key x (s.a x)

def advance (s : Shear) (j : Journey) (F : History) : History :=
  fun x => (s.stroke F x).child j.start

def pass (s : Shear) (j : Journey) (F S : History) : History :=
  fun x => (s.stroke F x).pass j.start (S x)

end Shear

section
variable {F : History} {w : Key} {x : AsymptoticVector3} {t : 𝓡}

@[simp] theorem light_F (a) : (light F w x a).F = F x := rfl

theorem light_n (a) : (light F w x a).n t =
    a • ((F x t)⁻¹ *ᵥ unitN F w x t) := by
  show ((F x t)⁻¹ * Stroke.projector (dual F w x t) * (F x t)⁻¹ᵀ)
    *ᵥ (a • (E.frame x).kx) = _
  rw [mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

theorem light_N (a) (h : (F x t).det = 1) :
    (light F w x a).N t = a • unitN F w x t := by
  rw [Stroke.N, light_n, mulVec_smul, light_F, mulVec_mulVec,
    mul_inv_of_det_one h, one_mulVec]

theorem unitProbe_eq (h : (F x t).det = 1) :
    unitProbe F w x t = vecMulVec (unitN F w x t) (unitN F w x t) := by
  have e := light_N (w := w) 1 h
  rw [one_smul, light, one_smul] at e
  rw [← e]
  rfl

theorem arg_n (a : 𝓡) (r : ℝ) :
    arg r ((light F w x a).n t) = a • ((bar r (F x t))⁻¹ *ᵥ unitN F w x t) := by
  rw [light_n, arg, mulVec_smul, mulVec_mulVec, bar, Matrix.mul_inv_rev]

theorem dual_scaled (r) :
    dual F w x t = (bar r (F x t))⁻¹ᵀ *ᵥ cov r (w.k x) :=
  (mul_cov ..).symm

end

/-! ## Families of strokes

Maintain joint NI not just on label × time, also in other
parameters so we can sum over tags and slopes. We'll specialize
the rules for families of flashes. -/

section Families

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}
variable {x : X → AsymptoticVector3}

section
omit p
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]

/-- Joint NI of histories evaluated at a family of labels. -/
def PathsNI (j : Journey) (D : Set X) (x : X → AsymptoticVector3)
    (f : X → AsymptoticVector3 → 𝓡 → Y) :=
  NearlyInternalOn (fun q => f q.1 (x q.1) q.2) (D ×ˢ j.U)

namespace PathsNI

variable {j : Journey} {f : X → AsymptoticVector3 → 𝓡 → Y}

theorem ni (h : PathsNI j D x f) :
    NearlyInternalOn (fun q => f q.1 (x q.1) q.2) (D ×ˢ j.U) := h

theorem at_time (h : PathsNI j D x f) {t} (ht : t ∈ j.U) :
    NearlyInternalOn (fun i => f i (x i) t) D :=
  h.ni.holdRight ht

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem add {g} (h : PathsNI j D x f) (k : PathsNI j D x g) :
    PathsNI j D x (fun i y t => f i y t + g i y t) := h.ni.add k.ni

theorem weighted (h : PathsNI j D x f) {c : X → AsymptoticVector3 → 𝓡}
    (hc : NearlyInternalOn (fun i => c i (x i)) D) :
    PathsNI j D x (fun i y t => c i y • f i y t) :=
  hc.liftLeft.smul h.ni

end PathsNI
end

variable [Farm] {j : Journey}

structure Labels (D : Set X) (x : X → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn x D
  mem : MapsTo x D W

/-- A bundle of paths indexed internally (evaluated at a
corresponding label family). -/
structure FrameNI (j : Journey) (D : Set X) (x : X → AsymptoticVector3) (F : X → History) : Prop
    extends Labels D x, Trip j where
  bundle : Family.Bundle D j.U (fun i => F i (x i))

structure KeyNI (D : Set X) (w : X → Key) : Prop where
  index : NearlyInternalOn (fun i => (w i).j) D
  tilt : NearlyInternalOn (fun i => (w i).c) D
  good : ∀ i ∈ D, (w i).Good

structure ShearNI (D : Set X) (x : X → AsymptoticVector3) (s : X → Shear) : Prop where
  key : KeyNI D (fun i => (s i).key)
  amp : NearlyInternalOn (fun i => (s i).a (x i)) D

variable {F S : X → History} {w : X → Key} {s : X → Shear}

theorem Labels.start (h : Labels D x) (hj : Trip j) :
    FrameNI j D x (fun _ => j.F) := by
  refine ⟨h, hj, ⟨fun i hi => ⟨hj.openU, hj.ok.ord, ?_, hj.ok.det _ (h.mem hi)⟩, ?_⟩⟩
  · exact hj.ok.F.holdLeft (h.mem hi)
  · exact hj.ok.F.ni.comp (h.ni.liftLeft.prod NearlyInternalOn.id.snd)
      (fun _ hi => ⟨h.mem hi.1, hi.2⟩)

theorem FrameNI.pull {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {T : Set Z}
    (h : FrameNI j D x F) {i : Z → X} (hi : NearlyInternalOn i T) (hm : MapsTo i T D) :
    FrameNI j T (fun z => x (i z)) (fun z => F (i z)) :=
  ⟨⟨h.ni.comp hi hm, h.mem.comp hm⟩, h.toTrip,
    ⟨fun _ hz => h.bundle.span _ (hm hz),
      h.bundle.ni.comp (hi.liftLeft.prod NearlyInternalOn.id.snd) (fun _ hz => ⟨hm hz.1, hz.2⟩)⟩⟩

section
omit [Farm]

theorem KeyNI.ν (h : KeyNI D w) : NearlyInternalOn (fun i => (w i).ν) D :=
  Family.ν grid h.index

theorem KeyNI.const (D : Set X) {w : Key} (h : w.Good) : KeyNI D (fun _ => w) :=
  ⟨.const _, .const _, fun _ _ => h⟩

end

variable [Plan] [Planned] [Separated p] [Kit]

theorem Labels.tri (h : Labels D x) : NearlyInternalOn (fun i => E.frame (x i)) D :=
  (((NearlyInternalOn.const _).prod Kit.axes.R_price.reg.ni.neg).prod
    Kit.axes.D_price.reg.ni).comp h.ni
    (fun _ hi => Planned.zone (h.mem hi))

theorem KeyNI.phase (h : KeyNI D w) (hx : Labels D x) : NearlyInternalOn (fun i => (w i).k (x i)) D :=
  Family.wave grid hx.tri h.index h.tilt

namespace FrameNI
variable (hf : FrameNI j D x F)
include hf

/-- Unit probe. -/
theorem probe (hw : KeyNI D w) :
    PathsNI j D x (fun i => unitProbe (F i) (w i)) :=
  have n := (hf.bundle.staff (hw.phase hf.toLabels) (Family.kx hf.toLabels.tri)
    (fun _ hi => (hw.good _ hi).ne (hf.mem hi))).N
  n.vecMulVec n

theorem staff (hs : ShearNI D x s) :
    Family.Staff D j.U (fun i => (s i).stroke (F i) (x i)) :=
  hf.bundle.staff (hs.key.phase hf.toLabels) (hs.amp.smul (Family.kx hf.toLabels.tri))
    (fun _ hi => (hs.key.good _ hi).ne (hf.mem hi))

theorem advance (hs : ShearNI D x s) :
    FrameNI j D x (fun i => (s i).advance j (F i)) :=
  ⟨hf.toLabels, hf.toTrip, (hf.staff hs).child hf.ok.start⟩

theorem pass (hs : ShearNI D x s) (hS : PathsNI j D x S) :
    PathsNI j D x (fun i => (s i).pass j (F i) (S i)) :=
  (hf.staff hs).pass hf.ok.start (f := fun i => S i (x i)) hS

end FrameNI
end Families

/-! ## The frame invariant -/

abbrev roof := pr 328.25

def Journey.rate (j : Journey) (F : History) : History := fun x => dirDerivWithin j.U 1 (F x)

/-- Eulerian generator `dot F / F`. -/
def Journey.strain (j : Journey) (F : History) (x) (t) :=
  j.rate F x t * (F x t)⁻¹

section
omit p

theorem inverse_price {r e P : ℝ} {F : 𝓡 → AsymptoticMatrix3}
    (hf : MovingDomain.TwinFare e (fun z => bar r (F z)) P)
    (hd : ∀ z ∈ MovingDomain.slit, (F z).det = 1) :
    MovingDomain.TwinFare e (fun z => (bar r (F z))⁻¹) (P ^ 2) :=
  hf.adjugate.congr (fun z hz => inv_of_det_one ((det_bar ..).trans (hd z hz)))

variable {y : 𝓡 → AsymptoticVector3} {P e : ℝ}

private theorem keel_projector (h : MovingDomain.Keel y) (hy : MovingDomain.TwinFare e y (P * ‖y 0‖))
    (hne : ∀ z ∈ MovingDomain.slit, y z ≠ 0) (hP : 1 ≤ P) :
    MovingDomain.TwinFare e (fun z => Stroke.projector (y z)) (P ^ 4) := by
  have hi : MovingDomain.TwinFare e (fun z => (y z ⬝ᵥ y z)⁻¹) (P ^ 2 * ‖y 0 ⬝ᵥ y 0‖⁻¹) := by
    refine TwinFare.inv ?_ ?_
      (fun z hz => (asymptoticVector_dot_self_pos (hne z hz)).ne') (one_le_pow₀ hP)
    · rw [norm_dotProduct_self, ← mul_pow, sq]
      exact hy.dot hy
    · rw [norm_dotProduct_self]
      exact h.dot_inv
  rw [norm_dotProduct_self] at hi
  unfold Stroke.projector
  jets
  rw [norm_one]
  trop [hP]

end

variable [Farm]

/-- The frame as far as we've gone along a script.
`fast` sets the arc widths. `P` is the running premium. -/
structure TrackAt (j : Journey) (fast : Bool) (F : History) (P : ℝ) : Prop
    extends Trip j where
  floor : pr 325.2 ≤ P
  top : P ≤ roof
  bundle : Family.Bundle W j.U F
  axis : ∀ x ∈ Journey.W, ∀ t ∈ j.U, F x t *ᵥ (E.frame x).d = j.axis x t
  frame {l r} : Ticket j fast l r →
    MovingDomain.TwinFare l.discount (fun z => bar r (F (l.X z) (l.T z))) P
  rate {l r} : Ticket j fast l r →
    Fare (fun z => bar r (j.rate F (l.X z) (l.T z))) P
  /-- The generator of the motion on a temporal arc
  (parameter z) is near a mild shear matrix. -/
  sector {l r} : Ticket j fast l r → l.v = 0 →
    ∃ J, RankOneShear.Shear J ∧
      Fare (fun z => l.w • j.strain F l.x (l.T z) - J) (pr 326)⁻¹

/-- The same at full price. -/
abbrev Track (j : Journey) (fast : Bool) (F : History) :=
  TrackAt j fast F roof

namespace TrackAt

variable {j : Journey} {fast : Bool} {F : History} {P : ℝ}
variable (hf : TrackAt j fast F P)
include hf

theorem family : FrameNI j W id (fun _ => F) :=
  ⟨⟨.id, fun _ h => h⟩, hf.toTrip, hf.bundle⟩

theorem det (x) (hx : x ∈ Journey.W) : ∀ t ∈ j.U, (F x t).det = 1 :=
  (hf.bundle.span x hx).det

theorem reg (x) (hx : x ∈ Journey.W) : RegularOn (F x) j.U :=
  (hf.bundle.span x hx).reg

theorem good {x} (hx : x ∈ Journey.W) (w : Key) (b) : (light F w x b).Good j.U :=
  (hf.bundle.span x hx).flash ..

theorem stroke (s : Shear) {x} (hx : x ∈ Journey.W) : (s.stroke F x).Good j.U :=
  hf.good hx _ _

theorem rate_child (s : Shear) {x} (hx : x ∈ Journey.W) {t} (ht : t ∈ j.U) :
    j.rate (s.advance j F) x t = (s.stroke F x).rate j.start (j.rate F x) t :=
  (hf.stroke _ hx).dirDerivWithin_child hf.ok.start ht

theorem full : Track j fast F :=
  { hf with
    floor := hf.floor.trans hf.top
    top := le_rfl
    frame := fun k => (hf.frame k).mono hf.top
    rate := fun k => (hf.rate k).mono hf.top }

variable [Separated p]

theorem one : 1 ≤ P := by trop [hf.floor]

theorem narrow : TrackAt j true F P := by
  cases fast
  · exact
      { hf with
        frame := fun k => hf.frame k.widen
        rate := fun k => hf.rate k.widen
        sector := fun k => hf.sector k.widen }
  · exact hf

variable {l : Line} {r : ℝ} (k : Ticket j fast l r)
include k

omit [Separated p] in
theorem vector (hv : l.v = 0) (v : AsymptoticVector3) :
    Fare (fun z => F l.x (l.T z) *ᵥ v) (P * ‖arg r v‖) := by
  simpa only [mul_arg, l.temporal hv] using
    (hf.frame k).fare.mulVec (LineExtensionBound.const _ (arg r v))

/-- On temporal arcs the dual wave is formed using
a fixed covector. Integrating the sector bound gives
clearance, just as for the tilts (`LeadingFrame.rel_turn`). -/
theorem fixed [SectorTheory] (hv : l.v = 0) (v : AsymptoticVector3) :
    MovingDomain.Keel (fun z => (F l.x (l.T z))⁻¹ᵀ *ᵥ v) := by
  let u t := (F l.x t, j.rate F l.x t)
  have det := hf.det _ k.space
  have hd (t) (ht : t ∈ j.U) : HasDerivAt (F l.x) (j.rate F l.x t) t :=
    ((hf.reg _ k.space).diff _ ht).hasDerivWithinAt.hasDerivAt
      (k.toTrip.openU.mem_nhds ht)
  have file : MovingDomain.HasLineExtensionBound MovingDomain.solo (fun z => F l.x (l.T z)) := by
    have a := (hf.frame k).fare.matMul (LineExtensionBound.const _ (scale r)⁻¹)
    simp only [l.temporal hv, bar_unscale] at a
    exact a.filed
  obtain ⟨J, hj, move⟩ := hf.sector k hv
  have turn := LeadingFrame.rel_turn (p := u) det hd (fun _ => k.in_time) file hj move (by tfast)
  exact (turn.pole (fun _ hz => det _ (k.in_time hz)) v).1

variable [YardLaws]

theorem det_arc {z} (hz : z ∈ MovingDomain.slit) :
    (F (l.X z) (l.T z)).det = 1 :=
  hf.det _ (k.in_space hz) _ (k.in_time hz)

theorem inv :
    MovingDomain.TwinFare l.discount (fun z => (bar r (F (l.X z) (l.T z)))⁻¹) (P ^ 2) :=
  inverse_price (hf.frame k) (fun _ => hf.det_arc k)

/-! ### Dual wave -/

variable [Plan] [Planned] [Kit] {w : Key}

theorem wave (hw : w.Good) :
    MovingDomain.TwinFare l.discount (fun z => dual F w (l.X z) (l.T z)) (P ^ 3 * w.fee r) := by
  simp only [dual_scaled r]
  jets [hf.inv k, k.borrow (hw.wave k.one)]
  trop [hf.floor, w.fee_one k.one]

theorem lower (hw : w.Good) {z} (hz : z ∈ MovingDomain.slit) :
    w.fee r ≤ P ^ 2 * ‖dual F w (l.X z) (l.T z)‖ := by
  let G := bar r (F (l.X z) (l.T z))
  have recov : Gᵀ *ᵥ dual F w (l.X z) (l.T z) = cov r (w.k (l.X z)) := by
    rw [dual_scaled r, mulVec_mulVec, ← transpose_mul,
      inv_mul_of_det_one ((det_bar ..).trans (hf.det_arc k hz)), transpose_one, one_mulVec]
  have a := hw.lower (k.in_space hz) k.one
  rw [← recov] at a
  have b : ‖G‖ ≤ P := (hf.frame k).fare.bound hz
  have c := norm_mulVec_le Gᵀ (dual F w (l.X z) (l.T z))
  rw [norm_transpose] at c
  trop [a, b, c, hf.floor]

/-- Twin fare in units of the actual center value. -/
theorem relative (hw : w.Good) :
    MovingDomain.TwinFare l.discount (fun z => dual F w (l.X z) (l.T z))
      (P ^ 5 * ‖dual F w (l.X 0) (l.T 0)‖) :=
  (hf.wave k hw).mono (by trop [hf.lower k hw MovingDomain.zero_mem_slit, hf.one])

variable [SectorTheory]

theorem clear (hw : w.Good) :
    MovingDomain.Keel (fun z => dual F w (l.X z) (l.T z)) := by
  rcases k.kind with ⟨hz, -⟩ | ⟨hv, -⟩
  · have small : l.discount * P ^ 5 < 1 := by
      rw [Line.static hz]
      trop [hf.top, hf.one]
    exact (Keel.const _).perturb_rel
      (by rw [mul_assoc]; exact (hf.relative k hw).diff l.nonneg) small
  · simp only [l.temporal hv]
    exact hf.fixed k hv _

theorem projection (hw : w.Good) :
    MovingDomain.TwinFare l.discount
      (fun z => Stroke.projector (dual F w (l.X z) (l.T z))) (P ^ 20) := by
  rw [show 20 = 5 * 4 from rfl, pow_mul]
  exact keel_projector (hf.clear k hw) (hf.relative k hw)
    (fun _ hz => norm_pos_iff.mp (by trop [hf.lower k hw hz, w.fee_one k.one]))
    (one_le_pow₀ hf.one)

/-! ### Response estimates -/

/-- Price for unit response relies on the vertical *covector*
being very cheap in depth units. -/
theorem response (hw : w.Good) :
    MovingDomain.TwinFare l.discount (fun z => unitN F w (l.X z) (l.T z)) (P ^ 22 / r ^ 2) := by
  apply TwinFare.congr
    (f := fun z => Stroke.projector (dual F w (l.X z) (l.T z)) *ᵥ
      ((bar r (F (l.X z) (l.T z)))⁻¹ᵀ *ᵥ cov r Polar.Z))
  · jets [hf.projection k hw, hf.inv k]
    rw [norm_cov_Z (by trop [k.one])]
    trop [k.one, hf.one]
  · intro z hz
    simp only [unitN, echo, kx_eq (k.in_space hz), mul_cov]

theorem probe_price (hw : w.Good) :
    Fare (fun z => unitProbe F w (l.X z) (l.T z)) (P ^ 44 / r ^ 4) :=
  (((hf.response k hw).fare.vecMulVec (hf.response k hw).fare).mono
    (by trop [k.one, hf.one])).congr (fun _ hz => unitProbe_eq (hf.det_arc k hz))

/-- Receive covectors with a normalized price. -/
theorem echo_price (hw : w.Good) {v : 𝓡 → AsymptoticVector3} {A}
    (hv : Fare (fun z => cov r (v z)) A) :
    Fare (fun z => echo F w (l.X z) (l.T z) (v z)) (P ^ 22 * A) := by
  unfold echo
  simp only [← mul_cov r (F _ _)]
  jets [(hf.inv k).fare, (hf.projection k hw).fare]
  trop [hv.nonneg, hf.one]

end TrackAt

/-! ## Preparing to take a stroke -/

/-- The wave and amplitude are paid. This will also be
used with very small `A`, including for weak final strokes. -/
structure Lit (s : Shear) (A : ℝ) : Prop where
  key : s.key.Good
  amp : MovingDomain.LineExtensionBound (land (ball 405)) s.a A

/-- A stroke as in the strong script; quoted here at
full price. -/
structure Strong (s : Shear) : Prop where
  key : s.key.Firm
  amp : MovingDomain.LineExtensionBound (land (ball 405)) s.a roof

variable {j : Journey} {fast : Bool} {F : History}
  {s : Shear} {A P : ℝ}

theorem Strong.lit (hs : Strong s) : Lit s roof := ⟨hs.key.toGood, hs.amp⟩

theorem Lit.family (hs : Lit s A) : ShearNI W id (fun _ => s) :=
  ⟨.const _ hs.key, hs.amp.ni⟩

/-- Arc width constraint. The second clause bounds the
curl swept out on the arc by 1 up to arbitrarily small
standard losses. For straight strokes, see `Key.axial`. -/
def Sweep (s : Shear) (j : Journey) (fast : Bool) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ j.U, ∀ w ∈ j.width fast t,
    let inc := w * (s.a x * s.key.ν)
    ‖inc‖ ≤ pr 308 ∧
    ∀ c : ℝ, 1 < c → j.D x t * |inc| ≤ fixed c

variable {l : Line} {r : ℝ}

section
variable [Separated p]

/-- With the lower frame prices (before the critical stroke),
the normalized strain is itself very small. -/
private theorem cold (k : Ticket j fast l r)
    (frame : MovingDomain.TwinFare l.discount (fun z => bar r (F (l.X z) (l.T z))) P)
    (det : ∀ z ∈ MovingDomain.slit, (F (l.X z) (l.T z)).det = 1)
    (rate : Fare (fun z => bar r (j.rate F (l.X z) (l.T z))) P)
    (low : P ≤ pr 325.8) (hv : l.v = 0) :
    Fare (fun z => l.w • j.strain F l.x (l.T z)) (pr 326)⁻¹ := by
  have b := (LineExtensionBound.const _ l.w).smul
    (rate.matMul (inverse_price frame det).fare)
  simp only [bar_ratio, l.temporal hv] at b
  exact b.mono (by trop [k.fee, rate.nonneg, low])

/-- Before the first stroke. -/
theorem Trip.start [YardLaws] (hj : Trip j) (fast) :
    TrackAt j fast j.F (pr 325.2) := by
  have frame {l r} (k : Ticket j fast l r) :
      MovingDomain.TwinFare l.discount (fun z => bar r (j.F (l.X z) (l.T z))) (pr 325.2) := by
    apply TwinFare.of_pos l.nonneg
    · exact k.base.F.mono (by tfast)
    simp only [l.centerX, l.centerT]
    exact (k.base.move.mono (le_mul_of_one_le_right l.nonneg (by tfast))).congr
      (fun _ _ => (sub_mul ..).symm)
  have rate {l r} (k : Ticket j fast l r) :
      Fare (fun z => bar r (j.rate j.F (l.X z) (l.T z))) (pr 325.2) :=
    k.base.dot.mono (by tfast)
  have h : Labels W id := ⟨.id, fun _ g => g⟩
  refine ⟨hj, le_rfl, by tfast, (h.start hj).bundle, fun _ _ _ _ => rfl,
    frame, rate, fun k hv => ⟨0, .zero, ?_⟩⟩
  simp only [sub_zero]
  exact cold k (frame k) (fun _ hz => hj.ok.det _ (k.in_space hz) _ (k.in_time hz))
    (rate k) (by tfast) hv

end

/-! ## Drift of one stroke -/

section
omit p [Farm]

private theorem frame_gain (s : Stroke) (V : AsymptoticMatrix3) (a t : 𝓡) (r : ℝ) :
    bar r (V * s.H a t) - bar r V =
      vecMulVec (bar r V *ᵥ arg r (s.l a t)) (cov r s.k) := by
  rw [mul_arg, Stroke.H, Matrix.mul_add, mul_one, mul_vecMulVec,
    bar, add_mul, bar, add_sub_cancel_left, vecMulVec_mul, ← mulVec_transpose]
  rfl

private theorem rate_gain (s : Stroke) (V : Path) (a t : 𝓡) (r : ℝ) :
    bar r (s.rate a V t) - bar r (V t) =
      vecMulVec ((bar r (V t)) *ᵥ arg r (s.l a t)) (cov r s.k) +
        vecMulVec (s.N t) (cov r s.k) := by
  rw [← frame_gain, Stroke.rate]
  simp only [bar, cov, mulVec_transpose, add_mul, vecMulVec_mul]
  abel

end

section
omit [Farm]
variable {x : AsymptoticVector3} {t : 𝓡}

private theorem curl_echo (w : Key) (hd : (F x t).det = 1) (v) :
    dual F w x t ⨯₃ echo F w x t v = F x t *ᵥ (w.k x ⨯₃ v) := by
  rw [echo, Stroke.projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    map_sub, map_smul, map_smul, cross_self, smul_zero, smul_zero, sub_zero]
  rw [dual, cross_mulVec, transpose_transpose,
    ← inv_of_det_one (by simp [hd]), nonsing_inv_nonsing_inv _ (by simp [hd])]

end

variable [Separated p] [Plan] [Planned] [Kit]

namespace TrackAt
variable (hf : TrackAt j fast F P)
include hf

theorem slip (hs : Lit s A) : j.Joint (fun x => (s.stroke F x).n) :=
  (hf.family.staff (s := fun _ => s) hs.family).n

variable [SectorTheory] [YardLaws]
variable (k : Ticket j fast l r) (hs : Lit s A)
include k hs

theorem n_price :
    MovingDomain.TwinFare l.discount (fun z => arg r ((s.stroke F (l.X z)).n (l.T z)))
      (P ^ 24 * A / r ^ 2) := by
  simp only [Shear.stroke, arg_n]
  jets [hf.inv k, hf.response k hs.key, k.borrow hs.amp]
  trop [k.one, hf.one, hs.amp.nonneg]

theorem N_price :
    Fare (fun z => (s.stroke F (l.X z)).N (l.T z)) (P ^ 22 * A / r ^ 2) :=
  (((k.borrow hs.amp).fare.smul (hf.response k hs.key).fare).mono
    (by trop [k.one, hf.one, hs.amp.nonneg])).congr
    (fun _ hz => light_N _ (hf.det_arc k hz))

/-- Primitive of the stroke. When integrating, the
earlier prices still apply in the current scale. -/
theorem primitive :
    MovingDomain.TwinFare l.discount (fun z => arg r ((s.stroke F (l.X z)).l j.start (l.T z)))
      (P ^ 24 * A / r ^ 2) := by
  have hn : j.Joint (fun x t => arg r ((s.stroke F x).n t)) :=
    (NearlyInternalOn.const _).mulVec (hf.slip hs)
  refine (k.twin_intervalIntegral k.ok.start k.discount hn (hf.n_price k hs).fare ?_).congr ?_
  · intro t ht
    have hd : r ≤ j.depth t := k.depth ▸ k.ok.early k.time ht
    have a := hf.n_price (k.freeze (k.toTrip.before k.time ht)) hs
    simp only [Line.freeze_X, Line.freeze_T] at a
    have b := ((TwinFare.const _ _).mono (arg_rate k.one hd)).mulVec a
    refine ((b.mono ?_).loosen (l.freeze t).nonneg ?_).congr (fun _ _ => arg_shift ..)
    · trop [hf.one, hs.amp.nonneg, k.one, hd]
    · rw [Line.static (by rfl)]
      exact l.floor
  · intro z hz
    have n := ((hf.slip hs).along (k.in_space hz)).mono (k.toTrip.before (k.in_time hz))
    exact (intervalIntegral_const_mulVec n _).symm

theorem drift :
    MovingDomain.TwinFare l.discount
      (fun z =>
        bar r (s.advance j F (l.X z) (l.T z)) - bar r (F (l.X z) (l.T z)))
      (P ^ 26 * A * s.key.fee r / r ^ 2) := by
  refine ((((hf.frame k).mulVec (hf.primitive k hs)).outer
    (k.borrow (hs.key.wave k.one))).mono ?_).congr ?_
  · trop [hf.floor, k.one, s.key.fee_one k.one, hs.amp.nonneg]
  · exact fun _ _ => frame_gain (s.stroke F _) _ _ _ _

theorem drift_rate :
    Fare (fun z =>
        bar r (j.rate (s.advance j F) (l.X z) (l.T z)) -
        bar r (j.rate F (l.X z) (l.T z)))
      (P ^ 26 * A * s.key.fee r / r ^ 2) := by
  have wave := (k.borrow (hs.key.wave k.one)).fare
  have m := ((hf.rate k).mulVec (hf.primitive k hs).fare).vecMulVec wave
  have n := hf.N_price k hs
  refine ((m.add (n.vecMulVec wave)).mono ?_).congr ?_
  · trop [hf.floor, k.one, s.key.fee_one k.one, hs.amp.nonneg]
  · intro z hz
    dsimp only
    rw [hf.rate_child _ (k.in_space hz) (k.in_time hz)]
    exact rate_gain _ _ _ _ _

end TrackAt

/-! ## Curl and sweep -/

variable {x : AsymptoticVector3} {t : 𝓡}

/-- Curl input of a stroke. -/
theorem Key.curl (w : Key) (hx : x ∈ Journey.W) (a : 𝓡) :
    w.k x ⨯₃ (a • (E.frame x).kx) =
      a • (w.ν • Polar.D x - (w.c * grid.α) • (E.frame x).y) := by
  rw [map_smul, GramTriple.kx, frame_sign hx, neg_one_smul, map_neg,
    cross_cross_eq_smul_sub_smul', w.eval_d hx, dotProduct_comm _ (w.k x), w.eval_y hx, neg_sub]
  rfl

theorem Key.axial {w : Key} (hx : x ∈ Journey.W) (hc : w.c = 0) (a : 𝓡) :
    w.k x ⨯₃ (a • (E.frame x).kx) = (a * w.ν) • Polar.D x := by
  rw [w.curl hx, hc, zero_mul, zero_smul, sub_zero, smul_smul]

private def pulse (F : History) (s : Shear) (w : 𝓡) (x : AsymptoticVector3) (t : 𝓡) :=
  vecMulVec ((w * s.a x) • unitN F s.key x t) (dual F s.key x t)

namespace TrackAt
variable (hf : TrackAt j fast F P)
include hf

private theorem mild
    (hx : x ∈ Journey.W) (ht : t ∈ j.U) (hc : s.key.c = 0) {w : 𝓡}
    (hs : ∀ c : ℝ, 1 < c → j.D x t * |w * (s.a x * s.key.ν)| ≤ AsymptoticField.fixed c) :
    RankOneShear.Shear (pulse F s w x t) := by
  -- The shear's size is exactly given by the length of its curl:
  -- its two factors are perpendicular.
  let u := (w * s.a x) • unitN F s.key x t
  let K := dual F s.key x t
  have hk : K ⬝ᵥ u = 0 := by
    rw [dotProduct_smul, unitN, echo, Stroke.projector_tan, smul_zero]
  refine ⟨u, K, rfl, (dotProduct_comm ..).trans hk, fun c hi => ?_⟩
  have e : u = echo F s.key x t ((w * s.a x) • (E.frame x).kx) := by
    simp only [u, unitN, echo, mulVec_smul]
  rw [mul_comm, ← clen_cross K u hk, e, curl_echo _ (hf.det _ hx _ ht),
    Key.axial hx hc, mulVec_smul, mul_assoc, clen_smul, mul_comm]
  rw [Journey.D, ← hf.axis _ hx _ ht] at hs
  exact hs c hi

variable [SectorTheory] [YardLaws]

/-- The normalized strain increment is exactly `pulse`.
Thus on a temporal arc the child's normalized strain is
its center shear plus a small error. -/
private theorem child_sector
    (low : P ≤ pr 325.8) (h : s.key.Firm) (clock : Sweep s j fast)
    (k : Ticket j fast l r) (hv : l.v = 0) :
    ∃ J, RankOneShear.Shear J ∧
      Fare (fun z => l.w • j.strain (s.advance j F) l.x (l.T z) - J) (pr 326)⁻¹ := by
  obtain ⟨cost, sweep⟩ := clock _ k.space _ k.time _ k.width
  refine ⟨_, hf.mild k.space k.time h.straight sweep, ?_⟩
  have u := cold k (hf.frame k) (fun _ => hf.det_arc k) (hf.rate k) low hv
  have f := hf.wave k h.toGood
  rw [h.fee_eq k.one] at f
  have g := hf.response k h.toGood
  simp only [l.temporal hv] at f g
  have d : Fare (fun z => pulse F s l.w l.x (l.T z) - pulse F s l.w l.x l.t) (pr 326)⁻¹ := by
    have e := (((TwinFare.const _ (l.w * s.a l.x)).smul g).outer f).diff l.nonneg
    rw [l.centerT] at e
    exact e.mono (by trop [cost, h.ν, low, l.nonneg, l.ceiling, k.one, hf.one])
  refine (u.add_same d).congr ?_
  intro z hz
  dsimp only
  rw [← add_sub_assoc, Journey.strain, hf.rate_child s k.space (k.in_time hz),
    Shear.advance, (hf.stroke s k.space).gradient k.ok.start (k.in_time hz),
    smul_add, ← smul_vecMulVec, Shear.stroke, light_N _ (hf.det _ k.space _ (k.in_time hz)),
    smul_smul]
  rfl

/-- Advancing through one full-strength stroke. -/
theorem advance (low : P ≤ pr 325.8)
    (h : s.key.Firm) (amp : MovingDomain.LineExtensionBound (land (ball 405)) s.a A)
    (hA : 1 ≤ A) (clock : Sweep s j fast)
    {Q} (hq : Q ≤ roof) (hQ : P ^ 26 * A ≤ Q) :
    TrackAt j fast (s.advance j F) Q := by
  have hs : Lit s A := ⟨h.toGood, amp⟩
  have gain (r : ℝ) (hr : 1 ≤ r) :
      max (P ^ 26 * A * s.key.fee r / r ^ 2) P ≤ Q := by
    rw [h.fee_eq hr]
    trop [hr, hQ, hf.one, hA]
  refine ⟨hf.toTrip, by trop [hf.floor, hQ, hA], hq,
    (hf.family.advance (s := fun _ => s) hs.family).bundle, ?_, ?_, ?_,
    hf.child_sector low h clock⟩
  · intro x hx t ht
    have e : (s.stroke F x).k ⬝ᵥ (E.frame x).d = 0 := Key.off h.straight hx
    exact ((s.stroke F x).child_tangent _ _ e).trans (hf.axis _ hx _ ht)
  · intro l r k
    exact (((hf.drift k hs).add (hf.frame k)).mono (gain _ k.one)).congr
      (fun _ _ => (sub_add_cancel ..).symm)
  · intro l r k
    exact (((hf.drift_rate k hs).add (hf.rate k)).mono (gain _ k.one)).congr
      (fun _ _ => (sub_add_cancel ..).symm)

end TrackAt

/-- The sweep constraint is automatic for lower-cost strokes. -/
theorem Trip.slow [YardLaws] (hj : Trip j) (h : Lit s (pr 325.1)) (fast) :
    Sweep s j fast := by
  intro x hx t ht w hw
  have k := hj.day hx ht hw
  have small : ‖w‖ ≤ (pr 326.5)⁻¹ := k.fee
  refine ⟨by trop [small, h.amp.bound hx, h.key.ν], fun c hc => ?_⟩
  have a := ((hj.start fast).vector k rfl (E.frame x).d).bound MovingDomain.zero_mem_slit
  simp only [Line.centerT, Line.day] at a
  refine ((le_abs_self _).trans
    (MovingDomain.abs_lt_of_slit (MovingDomain.slit_of_norm_lt ?_)).le).trans
    (by simpa using fixed_le.mpr hc.le)
  rw [norm_mul, Journey.D, norm_clen]
  change ‖j.F x t *ᵥ (E.frame x).d‖ * _ < 1
  trop [small, h.amp.bound hx, h.key.ν, a, (d_arg k.one).bound hx, k.one]

/-! ## Spin along the script

Through a fixed label on the long journey. Initially the
axial vector for the frame has polar direction. Straight
strokes preserve this and just add a spin coefficient.
For tilted strokes we'll come in with spin zero; then
we control the residual radial component. -/

variable {b : 𝓡} {w : Key}

def radial (j : Journey) (F : History) (x : AsymptoticVector3) (t : 𝓡) :=
  Polar.dr x ⬝ᵥ axial ((F x t)ᵀ * j.rate F x t)

def Wheel (j : Journey) (F : History) (x : AsymptoticVector3) (v : AsymptoticVector3) :=
  ClockAgreement.HasSpin j.U v (F x) (j.rate F x)

/-- Axial coefficient b. -/
abbrev Bearing (j : Journey) (F : History) (x : AsymptoticVector3) (b : 𝓡) :=
  Wheel j F x (b • Polar.D x)

omit [Separated p] [Kit] in
theorem start_bearing (hx : x ∈ Journey.W) :
    Bearing long long.F x (Reserve.spin x) :=
  Planned.wedge x hx

/-- Spin clearance for a key at this frame. -/
def OpenKey (j : Journey) (F : History) (x : AsymptoticVector3) (w : Key) :=
  ∃ b, Bearing j F x b ∧ (w.c = 0 ∨ b = 0)

private theorem Wheel.radial_eq {v} (h : Wheel j F x v) (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    radial j F x t = - ((E.frame x).ky ⬝ᵥ v) := by
  rw [radial, axial_mul_eq _ _ (h.eq t ht), ky_eq hx, neg_dotProduct, neg_neg]

theorem Bearing.radial_zero (h : Bearing j F x b)
    (hx : x ∈ Journey.W) (ht : t ∈ j.U) : radial j F x t = 0 := by
  rw [h.radial_eq hx ht, dotProduct_smul, show Polar.D x = (E.frame x).d from rfl,
    GramTriple.ky_d, smul_zero, neg_zero]

theorem Key.clearance (w : Key) (hx : x ∈ Journey.W) (hc : w.c = 0 ∨ b = 0) :
    w.k x ⬝ᵥ (b • Polar.D x) = 0 := by
  change _ ⬝ᵥ (b • (E.frame x).d) = 0
  rw [dotProduct_smul, w.eval_d hx]
  rcases hc with h | h <;> simp [h]

theorem Bearing.turned (h : Bearing j F x b)
    (hx : x ∈ Journey.W) (hf : Track j fast F)
    (hs : s.key.Good) (hc : s.key.c = 0 ∨ b = 0) :
    Wheel j (s.advance j F) x
      (b • Polar.D x + s.key.k x ⨯₃ (s.a x • (E.frame x).kx)) := by
  have hp : ClockAgreement.PathOK j.U (F x) := ⟨hf.reg x hx, hf.det x hx⟩
  have ht := (hp.flash hf.ok.ord hf.toTrip.openU.uniqueDiffOn hf.ok.start (hs.ne hx)
    (s.key.clearance hx hc) (s.a x • (E.frame x).kx)).1
  have ha : (s.stroke F x).Tangent j.U j.start (j.rate F x)
      (fun _ => s.a x • (E.frame x).kx) (s.stroke F x).n :=
    (ClockAgreement.turn_iff h).mp ht
  refine ⟨fun t ht v => ?_⟩
  rw [hf.rate_child s hx ht]
  exact (ClockAgreement.HasSpin.child (s := s.stroke F x) h ha).eq t ht v

theorem OpenKey.after (h : OpenKey j F x s.key)
    (hx : x ∈ Journey.W) (hf : Track j fast F)
    (hs : s.key.Good) {t} (ht : t ∈ j.U) :
    radial j (s.advance j F) x t = s.a x * (s.key.c * grid.α) := by
  obtain ⟨b, hb, hc⟩ := h
  rw [(hb.turned hx hf hs hc).radial_eq hx ht, s.key.curl hx, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp [show Polar.D x = (E.frame x).d from rfl, GramTriple.ky_d, (frame_valid hx).ky_y]

theorem OpenKey.flat (h : OpenKey j F x w)
    (hx : x ∈ Journey.W) (hw : w.Good) {t} (ht : t ∈ j.U)
    {u v} (hu : w.k x ⬝ᵥ u = 0) (hv : w.k x ⬝ᵥ v = 0) :
    u ⬝ᵥ (DifferentialLayer.beta (F x t, j.rate F x t) *ᵥ v) = 0 := by
  obtain ⟨b, hb, hc⟩ := h
  exact hb.flat (hw.ne hx) (w.clearance hx hc) t ht u v hu hv

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
