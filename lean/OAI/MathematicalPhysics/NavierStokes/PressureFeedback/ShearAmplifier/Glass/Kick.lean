module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Beam
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Rotation

/-!
# Positioning kick

The lens is specified by one focus time and one (binned) slope.
We work all the way to actual short-path strokes, at first for one
label. This file establishes the design, strength and geometry
through the whole excursion:

* pole in the kick flag; its clearing on the two passes;
* exact centering and terminal flag;
* column bounds (also for tapered kick);
* shape size information for spatial pricing.

For the peak and temporal low-pricing assertions, see Peak.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

variable [Scale]

/-!
## Normalized rate rotation

The shape coordinates `(η,r)` are quotient-plane upper-half-plane
coordinates. A determinant-one flag change acts by Möbius transformation.
On the normalized tangent it acts by a rotation even when the new pole is
approached; we need both the size bound and the angle.

This is verified on the Gram formulas (`PlaneKinematics.Spin`). In particular the same code works
for the time derivative and for retarded/advanced tests.
-/

section
open PlaneKinematics.Shape Spin

lemma r_pos {g : Shape} (hg : g.Pos) : 0 < g.r := div_pos hg.1 hg.2

lemma r_shift (g : Shape) (x) : (g.shift x).r = g.r := rfl
lemma rho_shift (g v : Shape) (x y) : rho (g.shift x) (v.shift y) = rho g v := rfl
lemma phi_shift (g v : Shape) (x y) : phi (g.shift x) (v.shift y) = phi g v + y / g.r :=
  add_div ..

lemma over_r {g : Shape} (hg : g.Pos) (amp) : amp * g.Q / g.r = amp * g.D := by
  rw [r]
  field_simp [hg.1.ne', hg.2.ne']

def inject (amp : 𝓡) (g v : Shape) := v.shift (amp * g.Q)

lemma drift {g : Shape} (hg : g.Pos) (amp z : 𝓡) (v) :
    phi (g.shift z) (inject amp g v) = phi g v + amp * g.D := by
  rw [inject, phi_shift, over_r hg]

variable [Params] [Trip]
open Trip

/-- Shape through the sleeve with tracked velocity. -/
structure Rolls (g v : 𝓡 → Shape) : Prop extends Moves g where
  dot : ∀ t ∈ road, HasDerivAt g (v t) t

namespace Rolls

variable {g v k : 𝓡 → Shape} (h : Rolls g v) {t : 𝓡}

include h

lemma r_dot (ht : t ∈ road) :
    HasDerivAt (fun s => (g s).r) (rho (g t) (v t) * (g t).r) t := by
  obtain ⟨hq, hd⟩ := h.pos t ht
  have q : HasDerivAt (fun s => (g s).Q) (v t).Q t := (h.dot t ht).fst.fst
  have d : HasDerivAt (fun s => (g s).D) (v t).D t := (h.dot t ht).snd
  refine (q.div d hd.ne').congr_deriv ?_
  rw [rho, r]
  field_simp [hq.ne', hd.ne']

lemma r_dial : Dial (fun t => (g t).r) (fun t => rho (g t) (v t) * (g t).r) :=
  Dial.of_deriv h.r_reg.ni fun _ => h.r_dot

lemma rotate {f : Flag} (hf : f.det = 1) (m : Moves k)
    (rel : ∀ t ∈ road, k t = f.rotate (g t)) :
    Rolls k (fun t => f.drotate (g t) (v t)) :=
  ⟨m, fun _ ht =>
    (HasRegularDerivAlongAt.comp_hasDerivAt (cd_rotate (h.pos _ ht) hf _)
      (h.dot _ ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (open_road.mem_nhds ht) rel)⟩

lemma hor {a} (m : Moves k)
    (rel : ∀ t ∈ road, k t = hor a launch g t) :
    Rolls k (fun t => inject a (g t) (v t)) := by
  refine ⟨m, ?_⟩
  intro t ht
  have j := h.dot t ht
  have q : HasDerivAt (fun s => (g s).Q) (v t).Q t := j.fst.fst
  have e : HasDerivAt (fun s => (g s).η) (v t).η t := j.fst.snd
  have d : HasDerivAt (Shape.hor a launch g) (inject a (g t) (v t)) t :=
    (q.prodMk (e.add ((h.T_dial.dot _ ht).const_mul a))).prodMk
      (show HasDerivAt (fun s => (g s).D) (v t).D t from j.snd)
  exact d.congr_of_eventuallyEq (Filter.eventually_of_mem (open_road.mem_nhds ht) rel)

end Rolls

lemma Beam.TruePath.rolls {b : Beam} (h : b.TruePath) (a) : Rolls (b.g a) (b.v a) :=
  ⟨h.moves a, fun _ => h.g_dot a⟩

end

variable [p : Params] [HarmonicTransfer.FarApart]

variable [Trip]
open Trip Beam GramTriple Loom Spin

variable {t : 𝓡}

/-! ## Lens strength and geometry -/

/-- Unbinned prescription. -/
def request (o : Beam) (f : 𝓡) := S * o.T α turn / (o.g α f).D

lemma price {o : Beam} (h : o.TruePath) {f} (time : f ∈ focusRange) :
    Band ‖request o f‖ (bp * ‖S‖) (cap 600) := by
  have w := focus_wide time
  have d := (h.all .base (route (wide_tape w))).D
  unfold request
  constructor <;> trop [d, h.turn_size .base, after_dwell w.1]

/-- Aiming data: raw path, focus moment, slope parameter. The whole two-shot
design is a function of these. -/
structure Fix where
  o : Beam
  f : 𝓡
  b : 𝓡

abbrev δ := α₂ - α

namespace Fix

variable (d : Fix)

structure Law : Prop where
  true : d.o.TruePath
  time : d.f ∈ focusRange
  bin : ‖d.b - request d.o d.f‖ ≤ KernelSynthesis.error

/-- Lens strength: ties pivot exactly at the turn (`balance`). -/
def L := d.b / d.o.T α turn

/-- Factor in the final real shift; norm one. -/
def h := 1 + δ * d.b

def pivot := kicker d.b
def tip := incline d.b δ
def mount₁ := mount d.o.e α
def mountP := d.mount₁.rotate d.pivot
def mount₂ := mount d.o.e α₂

omit p [HarmonicTransfer.FarApart] [Trip] in
lemma pivot_det : d.pivot.det = 1 := kicker_det _

omit [HarmonicTransfer.FarApart] [Trip] in
lemma tip_det : d.tip.det = 1 := incline_det ..

/-! ### Design and script

* Strong stroke to `F₁`, kick (possibly tapered by a scalar `m`) to `F₂ m`.
* After the strong stroke, switch **frame**: the lens mount (`mount₁`)
  changes by flag `pivot` to `mountP`. After kick, change by `tip` to `mount₂`.
* Thus after the raw shape, the shapes for the full shots are:
  `g₁` (charged lens), `gP` (pivot), `gK` (kick), `g₂` (end).
  And their time derivatives (`v₁`, etc.) go along for the ride.
-/

def F₁ := d.o.lens α d.L

def g₁ := shapeOf d.F₁ d.mount₁
def gP := shapeOf d.F₁ d.mountP

def v₁ (t) := inject d.L (d.o.g α t) (d.o.v α t)
def vP (t) := d.pivot.drotate (d.g₁ t) (d.v₁ t)

/-- Choose kick coefficient to *center on* the precise pole at focus. -/
def C := (δ / d.h - (d.gP d.f).η) / pathT d.gP d.f

def kick : Sharp.Shot := (tangentSlope α d.b, d.C)

def F₂ (m : 𝓡) := Shot.move (d.kick.slope, m * d.C) d.o.e launch d.F₁

def gK := shapeOf (d.F₂ 1) d.mountP
def g₂ := shapeOf (d.F₂ 1) d.mount₂
def vK (t) := inject d.C (d.gP t) (d.vP t)
def v₂ (t) := d.tip.drotate (d.gK t) (d.vK t)

/-- Packed peak data (for consumption in this program, not an estimate). -/
def focus : Focus :=
  ((d.f, (d.h ^ 2 * (d.gP d.f).r)⁻¹), ((d.o.g α d.f).D, d.L))

/-- Real part displacement in the penultimate chart. -/
def X (t) := (d.gK t).η - δ / d.h

namespace Law

variable {d} (H : d.Law)
include H

section

omit [HarmonicTransfer.FarApart]

lemma f_wide : d.f ∈ PressureLaw.wide := focus_wide H.time
lemma f_mem : d.f ∈ road := route (wide_tape H.f_wide)
lemma f_gate : gate ≤ d.f := wide_gate H.f_wide

end
lemma d_star : Band ‖(d.o.g α d.f).D‖ 1 (cap 600) := by
  constructor <;> trop [(H.true.all .base H.f_mem).D, after_dwell H.f_wide.1]

lemma bin_size : Band ‖d.b‖ (bp * ‖S‖) (cap 600) := by
  constructor <;> trop [price H.true H.time, H.bin]

lemma denominator : ‖1 - α * d.b‖ = 1 := by trop [H.bin_size]
lemma licensed : 1 - α * d.b ≠ 0 := norm_pos_iff.mp (by trop [H.denominator])

lemma hinge : ‖d.h‖ = 1 := by
  unfold h
  trop [H.bin_size]

lemma pivoted : d.h ≠ 0 := norm_pos_iff.mp (by trop [H.hinge])

lemma power : Band ‖d.L‖ ‖S‖ (cap 601) := by
  unfold L
  constructor <;> trop [H.bin_size, H.true.turn_size .base]

lemma cost : ‖d.L‖ ≤ spn 1.062 := by trop [H.power]

/-- Lens phase speed at focus, up to errors and rotation. -/
lemma tuned : ‖d.L * (d.o.g α d.f).D - S‖ ≤ spn (-0.99) := by
  have hd := ((H.true.moves α).pos _ H.f_mem).2
  have nz := H.true.turn_pos .base
  rw [L, show _ * _ - S =
    (d.b - request d.o d.f) / d.o.T α turn * (d.o.g α d.f).D from ?_]
  · trop [H.true.turn_size .base, H.bin, H.d_star]
  · unfold request
    field_simp

lemma bright : 0 < d.L := by
  have star := ((H.true.moves α).pos _ H.f_mem).2
  have h : S - d.L * (d.o.g α d.f).D < S :=
    col_lt S_pos.le (by rw [norm_sub_rev]; trop [H.tuned])
  exact pos_of_mul_pos_left (sub_lt_self_iff _ |>.mp h) star.le

lemma balance : d.L * d.o.T α turn = d.b :=
  div_mul_cancel₀ _ (H.true.turn_pos .base).ne'

omit [HarmonicTransfer.FarApart] in
lemma hit₁ : Hit d.mount₁ d.o.F d.F₁ d.L := H.true.lens_hit .base _

lemma hit₂ (m) : Hit d.mountP d.F₁ (d.F₂ m) (m * d.C) := by
  have hit := H.hit₁.post.launch_hit (kick_axis H.true.unit H.licensed (m * d.C))
  rw [kick_amp H.true.unit H.licensed] at hit
  exact hit

lemma full : Hit d.mountP d.F₁ (d.F₂ 1) d.C := by simpa using H.hit₂ 1

/-! ### Shape relations -/
omit [HarmonicTransfer.FarApart] in
lemma paid (ht : t ∈ road) :
    d.g₁ t = (d.o.g α t).shift (d.L * d.o.T α t) := H.hit₁.shape _ ht

omit [HarmonicTransfer.FarApart] in
lemma spun (ht : t ∈ road) :
    d.gP t = d.pivot.rotate (d.g₁ t) :=
  H.hit₁.valid.rotate_push_shape d.pivot (H.hit₁.post.det t ht)

lemma tapped (ht : t ∈ road) :
    d.gK t = (d.gP t).shift (d.C * pathT d.gP t) :=
  H.full.shape _ ht

lemma unveiled (ht : t ∈ road) :
    d.g₂ t = d.tip.rotate (d.gK t) := by
  have eq : d.mountP.rotate d.tip = d.mount₂ := return_tilt ..
  rw [g₂, ← eq]
  exact H.full.valid.rotate_push_shape d.tip (H.full.post.det t ht)

omit [HarmonicTransfer.FarApart] in
lemma rolls₁ : Rolls d.g₁ d.v₁ :=
  (H.true.rolls α).hor (H.hit₁.post.moves H.hit₁.valid) H.hit₁.shape

lemma rollsP : Rolls d.gP d.vP :=
  H.rolls₁.rotate d.pivot_det (H.hit₁.post.moves H.full.valid) (fun _ => H.spun)

lemma rollsK : Rolls d.gK d.vK :=
  H.rollsP.hor (H.full.post.moves H.full.valid) H.full.shape

lemma rolls₂ : Rolls d.g₂ d.v₂ :=
  H.rollsK.rotate d.tip_det (H.full.post.moves (mount_valid H.true.unit α₂))
    (fun _ => H.unveiled)

omit [HarmonicTransfer.FarApart] in
lemma D_p (ht : t ∈ road) : (d.gP t).D = (d.o.g α t).D := by
  rw [H.spun ht, Flag.rotate_D, H.paid ht, Shape.shift_D]

lemma D_see (ht : t ∈ road) : (d.g₂ t).D = (d.o.g α t).D := by
  rw [H.unveiled ht, Flag.rotate_D, H.tapped ht, Shape.shift_D, H.D_p ht]

/-! ### Clearing estimates in the pivot chart -/

lemma arms (ht : t ∈ road) :
    U (d.g₁ t) d.pivot.x = (d.o.g α t).η + d.L * (d.o.T α t - d.o.T α turn) ∧
    Spin.V (d.g₁ t) d.pivot.x = (d.o.g α t).r := by
  simp only [H.paid ht, U, Spin.V, pivot, kicker, Flag.x, Shape.shift_η, r_shift, one_mul]
  constructor
  · linear_combination H.balance
  · trivial

omit [HarmonicTransfer.FarApart] in
lemma pivot_Q (ht : t ∈ road) :
    (d.gP t).Q = (d.o.g α t).Q / bore (d.g₁ t) d.pivot := by
  rw [H.spun ht, rotate_Q (H.rolls₁.pos t ht), H.paid ht, Shape.shift_Q]

lemma spread (ht : t ∈ road) :
    R t ^ 3 / mag t / cap 352 ≤ max ‖(d.o.g α t).r‖ ‖(d.o.g α t).η‖ := by
  have z := normal_length _ (H.true.valid α ht)
  rw [← Beam.g, d.o.Y_eq] at z
  have c := H.true.day t ht
  have y := area _ (H.true.valid 0 ht)
  trop [z, c.x, c.d, y, norm_X (d.o.tri 0 t), (H.true.all .base ht).X]

lemma thin (ht : t ∈ road) (first : t ≤ crest) :
    ‖(d.o.g α t).η‖ ≤ cap 651 * R t ^ 3 / mag t := by
  refine (norm_η (d.o.tri α t)).trans ?_
  rw [d.o.Y_eq]
  trop [norm_Y (d.o.tri 0 t), H.true.first t ht first, (H.true.all .base ht).X]

/-- On the first swing, the lens term in `arms` is smaller than
the scale for the raw (`η`,`r`) pair. -/
lemma clear_first (ht : t ∈ road) (first : t ≤ crest) :
    Band ‖(d.gP t).Q‖ (R t ^ 4)⁻¹ (cap 652) := by
  have e := H.true.first_size .base ht first
  have miss : ‖d.L * (d.o.T α t - d.o.T α turn)‖ < R t ^ 3 / mag t / cap 352 := by
    trop [trough first, e, H.true.elapsed .base ht, H.true.turn_size .base, H.power]
  rw [H.pivot_Q ht, norm_div, bore_norm, (H.arms ht).1, (H.arms ht).2]
  have f := H.true.all .base ht
  constructor <;> trop [f.Q, f.r, H.spread ht, H.thin ht first, miss]

/-- After recoil there's a new term at scale `‖S‖ * bp`, which
prevails once raw depth gets sufficiently small. In the competition
regime the imaginary component (`r`) averts cancellation. -/
lemma clear_last (ht : t ∈ road) (last : crest ≤ t) :
    Band ‖(d.gP t).Q‖
      ((R t / max (R t ^ 3) (‖S‖ * bp)) ^ 2) (cap 652) := by
  have f := H.true.all .base ht
  have lag := H.true.second_size .base ht last
  rw [H.pivot_Q ht, norm_div, bore_norm, (H.arms ht).1, (H.arms ht).2]
  constructor <;> trop [H.power, lag, f.Q, f.r, f.η, H.spread ht]

/-- Late the lens dominates, so the rotation is nearly the identity
and the kick needed is weak. -/
lemma saturated (ht : t ∈ road) (late : gate ≤ t) :
    Band ‖U (d.g₁ t) d.pivot.x‖ (‖S‖ * bp) (cap 652) ∧
      ‖Spin.V (d.g₁ t) d.pivot.x‖ ≤ spn 13 := by
  rw [(H.arms ht).1, (H.arms ht).2]
  have f := H.true.all .base ht
  constructor
  · constructor <;>
      trop [f.η, H.true.second_size .base ht (last_gate late), H.power, after_gate late]
  · trop [f.r, after_gate late]

lemma late_r (ht : t ∈ road) (late : gate ≤ t) :
    Band ‖(d.gP t).r‖ (R t ^ 3 / (‖S‖ * bp) ^ 2) (cap 653) := by
  rw [norm_r, H.D_p ht]
  constructor <;>
    trop [H.clear_last ht (last_gate late), (H.true.all .base ht).D, after_gate late]

lemma late_η (ht : t ∈ road) (late : gate ≤ t) :
    ‖(d.gP t).η‖ ≤ bp⁻¹ := by
  have y : U (d.g₁ t) d.pivot.y = -1 ∧ Spin.V (d.g₁ t) d.pivot.y = 0 := by
    simp [U, Spin.V, pivot, kicker, Flag.y]
  rw [H.spun ht, rotate_η (H.rolls₁.pos t ht), y.1, y.2, mul_zero, add_zero]
  trop [H.saturated ht late]

/-! ### Kick strength and aim -/
lemma quick (ht : t ∈ road) :
    ‖(d.gP t).Q‖ ≤ cap 652 / P ^ 4 := by
  rcases le_total t crest with f | l
  · trop [H.clear_first ht f, trough f]
  · trop [H.clear_last ht l]

lemma elapsed (ht : t ∈ road) :
    ‖pathT d.gP t‖ ≤ cap 652 / P ^ 4 := by
  obtain ⟨s, hs, e⟩ := H.rollsP.T_step ht
  rw [e]
  trop [H.quick hs, short_tour ht launch_mem]

/-- There is such ample time on the *pivot* clock that we can
afford focusing by a weak kick (`brake`). -/
lemma parked :
    Band ‖pathT d.gP d.f‖ (P ^ 4)⁻¹ (cap 653) := by
  have diff : R launch ≠ R turn := by
    rw [enter, park]
    exact ne_of_gt (by tfast)
  have i : uIcc launch turn ⊆ uIcc launch d.f := uIcc_subset_uIcc left_mem_uIcc
    (mem_uIcc.mpr (Or.inl ⟨launch_le, turn_gate.trans H.f_gate⟩))
  obtain ⟨s, hs, r, c⟩ := H.rollsP.T_dial.listen launch_mem H.f_mem
    (fun _ h => (H.rollsP.pos _ h).1.le) i diff _ right_mem_uIcc
  rw [show pathT d.gP launch = 0 from intervalIntegral_same .., sub_zero] at c
  rw [park] at r
  have fare := H.clear_first (subroad launch_mem H.f_mem (i hs))
    (((uIcc_of_le launch_le).subset hs).2.trans turn_le)
  exact ⟨by trop [fare, c, r.2], by trop [H.elapsed H.f_mem]⟩

lemma brake : ‖d.C‖ ≤ (cap 719)⁻¹ := by
  unfold C
  trop [H.late_η H.f_mem H.f_gate, H.parked, H.hinge]

lemma bullseye : d.X d.f = 0 := by
  have nz : pathT d.gP d.f ≠ 0 := norm_pos_iff.mp (by trop [H.parked])
  rw [X, H.tapped H.f_mem, Shape.shift_η, C, div_mul_cancel₀ _ nz]
  ring

end Law

/-! ### Column bounds through both strokes -/

section
omit [HarmonicTransfer.FarApart] [Trip]

lemma pivot_x : d.mountP.x = d.mount₁.y - d.b • d.mount₁.x := by
  simp [mountP, rotate_x, pivot, leg, kicker, Flag.x]
  abel

lemma pivot_y : d.mountP.y = - d.mount₁.x := by
  simp [mountP, rotate_y, pivot, leg, kicker, Flag.y]

lemma pivot_d : d.mountP.d = d.mount₁.d := rotate_d ..

end

def plane (t) := d.mountP.push (d.F₁ t)
def image (t) := d.mount₂.push (d.F₂ 1 t)

/-- Column pricing scale for the vertical. -/
abbrev spanY (t) := max ((R t) ^ 2) (bp / R t)

/-- For horizontal. -/
abbrev spanX (t) := max (R t)⁻¹ ((R t) ^ 2 / bp)

namespace Law

variable {d} (H : d.Law)
include H

lemma normals :
    d.mountP.ky ⬝ᵥ d.mount₁.x = -1 ∧ d.mountP.ky ⬝ᵥ d.mount₁.y = -d.b := by
  have x := d.mountP.ky_x
  have y := H.full.valid.ky_y
  rw [pivot_y, dotProduct_neg, neg_eq_iff_eq_neg] at y
  rw [pivot_x, dotProduct_sub, dotProduct_smul, y, smul_eq_mul, mul_neg_one] at x
  exact ⟨y, sub_eq_zero.mp x⟩

lemma x₁ (ht : t ∈ road) :
    ‖d.F₁ t *ᵥ d.mount₁.x‖ ≤ cap 351.1 * mag t / R t := by
  rw [← push_x, H.hit₁.x ht]
  exact (H.true.all .base ht).x

lemma y₁ (ht : t ∈ road) :
    ‖d.F₁ t *ᵥ d.mount₁.y‖ ≤ cap 701 * spanY t :=
  H.true.y_bound .base H.cost ht

lemma face (ht : t ∈ road) :
    ‖(d.plane t).x‖ ≤ cap 701 * spanY t := by
  rw [plane, push_x, pivot_x, Matrix.mulVec_sub, Matrix.mulVec_smul]
  trop [H.x₁ ht, H.y₁ ht, H.bin_size]

lemma axial (ht : t ∈ road) :
    Band ‖(d.plane t).d‖ (R t)⁻¹ (cap 351.1) := by
  rw [plane, push_d, pivot_d, ← push_d, H.hit₁.d ht]
  exact H.true.d_bound .base ht

lemma kick_axle (ht : t ∈ road) : ‖axle d.F₁ d.mountP t‖ ≤ cap 721 := by
  obtain ⟨s, hs, e⟩ := H.hit₁.post.axle_step H.full.valid ht
  refine e.trans ((axial_price (d.plane s)).trans ?_)
  change _ * ‖(d.gP s).Q‖ ≤ _
  rcases le_total s crest with f | l
  · trop [H.face hs, H.axial hs, H.clear_first hs f, trough f]
  · trop [H.face hs, H.axial hs, H.clear_last hs l]

/-- The second stroke's correction vector. A potentially large
pivoting column is multiplied by a pivot clock controlled at all times;
the axial contribution is also affordable. -/
lemma correction (ht : t ∈ road) :
    ‖offset d.F₁ d.mountP t‖ ≤ cap 722 * spanX t := by
  change ‖pathT d.gP t • (d.plane t).x + axle d.F₁ d.mountP t • (d.plane t).d‖ ≤ _
  trop [H.face ht, H.axial ht, H.elapsed ht, H.kick_axle ht]

variable {m : 𝓡}

lemma x₂ (hm : ‖m‖ ≤ 1) (ht : t ∈ road) :
    ‖d.F₂ m t *ᵥ d.mount₁.x‖ ≤ cap 722 * spanX t := by
  rw [(H.hit₂ m).vec t ht, H.normals.1]
  trop [hm, H.brake, H.correction ht, H.x₁ ht]

lemma y₂ (hm : ‖m‖ ≤ 1) (ht : t ∈ road) :
    ‖d.F₂ m t *ᵥ d.mount₁.y‖ ≤ cap 722 * spanY t := by
  rw [(H.hit₂ m).vec t ht, H.normals.2]
  trop [hm, H.brake, H.bin_size, H.correction ht, H.y₁ ht]

lemma columns (hm : ‖m‖ ≤ 1) (ht : t ∈ road) :
    Columns d.o.e (d.F₂ m t) (R t) := by
  constructor
  · rw [tilt_axis _ _ α, push_x, push_y, ← mount₁]
    trop [H.x₂ hm ht, H.y₂ hm ht]
  · rw [vertical_axis d.o.e _ α, push_y, ← mount₁]
    trop [H.y₂ hm ht]
  · rw [carrier_axis _ _ α, push_d, ← mount₁, ← pivot_d, ← push_d, (H.hit₂ m).d ht, ← plane]
    trop [H.axial ht]

lemma full_columns (ht : t ∈ road) :
    Columns d.o.e (d.F₂ 1 t) (R t) := H.columns norm_one.le ht

lemma valid (ht : t ∈ road) : (d.image t).Valid :=
  H.full.post.valid (mount_valid H.true.unit α₂) ht

lemma image_y (ht : t ∈ road) : ‖(d.image t).y‖ ≤ cap 727 * spanY t := by
  rw [image, mount₂, ← vertical_axis]
  exact (H.full_columns ht).y

/-- Final mounted first length through all depths. -/
lemma window (ht : t ∈ road) :
    (max (R t) (bp / (R t) ^ 2))⁻¹ / cap 727.1 ≤ ‖(d.image t).X‖ ∧
    ‖(d.image t).X‖ ≤ spanX t * cap 727 := by
  have c := H.full_columns ht
  have y := H.image_y ht
  constructor
  · have a := c.d
    rw [carrier_axis _ _ α₂, ← mount₂, ← image] at a
    trop [a, y, area _ (H.valid ht), norm_Y (d.image t)]
  · have x := c.x
    rw [tilt_axis _ _ α₂, ← mount₂, ← image] at x
    trop [x, y, norm_X (d.image t)]

lemma read_clock (ht : t ∈ road) : ‖pathT d.g₂ t‖ ≤ ‖B‖ ^ 2 * cap 728 := by
  obtain ⟨s, hs, e⟩ := H.rolls₂.T_step ht
  rw [e, norm_mul, show d.g₂ s = (d.image s).shape from rfl, norm_Q]
  trop [H.window hs, short_tour ht launch_mem]

lemma read_η (ht : t ∈ road) (late : gate ≤ t) :
    ‖(d.g₂ t).η‖ ≤ ‖B‖ ^ 2 * cap 728 :=
  (norm_η (d.image t)).trans (by
    trop [norm_Y (d.image t), H.image_y ht, H.window ht, after_gate late])

end Law
end Fix

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
