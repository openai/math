module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.PlanarKernelsInAnisotropicFrame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Optics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play

/-! # A quadratic stroke schedule and its instantaneous observables

## Row pairs in the optical geometry -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens Quadratic
open scoped FastVector StrokePay PocketPay

lemma scale_small (p) [Cash p] :
    0 < scale p ∧ scale p ≤ res p / cap p ^ 12 := by
  constructor <;> pay

def strip (F : Motion) (t z : ℝ) := rows (F.B t (axis z))

/-- Row pair in cell units, at cell height z. -/
def panel (p : Cell) (c : R3) (q : Depth) (F : Motion) (t z : ℝ) : Pair :=
  q.d • strip F t (c 2 + p.h * z)

def face (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (x : R3) :=
  panel p c q F t (x 2)

lemma face_eq (p c q F t x) :
    face p c q F t x = q.d • strip F t (cell p c x 2) := rfl

lemma strip_pos (F t z) : 0 < (strip F t z).D :=
  Pair.rows_pos (F.B_mul_D ..)

lemma smooth_strip (F) : ContDiff ℝ ∞ (Function.uncurry (strip F)) :=
  rows.contDiff.comp (F.smooth_B.comp (contDiff_fst.prodMk (smooth_axis.comp contDiff_snd)))

lemma smooth_panel (p c q F t) : ContDiff ℝ ∞ (panel p c q F t) := by
  have h : ContDiff ℝ ∞ (fun z => (t, c 2 + p.h * z)) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id))
  have k := (contDiff_const (c := q.d)).smul ((smooth_strip F).comp h)
  exact k

lemma smooth_face (p c q F t) : ContDiff ℝ ∞ (face p c q F t) :=
  (smooth_panel p c q F t).comp (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).contDiff

lemma transp_plane : transp plane = plane := by
  rw [show plane = 1 - tower from (eq_sub_iff_add_eq.mpr plane_add_tower)]
  change transpCLM ℝ _ = _
  rw [map_sub]
  simp [tower]

lemma rows_plane (M) : rows (plane * M) = rows M := by
  have h (i) (hi : i ≠ 2) : plane (unitVec i) = unitVec i := by
    simp [plane_apply, axis, Ne.symm hi]
  rw [rows_eq, transp_mul, transp_plane, mul_apply_eq_comp, mul_apply_eq_comp,
    h _ (by decide), h _ (by decide), rows_eq]

lemma project_rows (M v) : (rows M).project v = plane (M v) := by
  simp only [rows_eq, Pair.project, dot_transp, dot_unitVec_left]
  rfl

lemma mix_rows (M) (v : R3) : (rows M).mix (v 0) (v 1) = transp (plane * M) v := by
  have h : plane v = v 0 • unitVec 0 + v 1 • unitVec 1 := by
    ext i; fin_cases i <;> simp [plane_apply, axis]
  rw [transp_mul, transp_plane, mul_apply_eq_comp, h, map_add, map_smul, map_smul]
  rfl

lemma face_rows (p c q F t x) :
    face p c q F t x = rows (modelFrame p c q F t x) := by
  rw [modelFrame, screen, map_smul, rows_plane]
  rfl

private lemma model_horiz (p c q F t x) :
    plane * modelFrame p c q F t x = modelFrame p c q F t x := by
  have h : plane * plane = plane := ContinuousLinearMap.ext fun v => rfl
  rw [modelFrame, screen, mul_smul_comm, ← mul_assoc, h]

lemma project_face (p c q F t x v) :
    (face p c q F t x).project v = modelFrame p c q F t x v := by
  rw [face_rows, project_rows, ← mul_apply_eq_comp, model_horiz]

lemma mix_face (p c q F t x) (v : R3) :
    (face p c q F t x).mix (v 0) (v 1) = transp (modelFrame p c q F t x) v := by
  rw [face_rows, mix_rows, model_horiz]

namespace Photo
variable {p : Cell} {R : ℝ} {q : Depth} {F : Motion} {t : ℝ} {c x : R3}
  (h : Photo p R q F t)
include h

lemma panel_pos (c z) : 0 < (panel p c q F t z).D := by
  rw [panel, Pair.D_smul]
  pay [h.pos, strip_pos F t (c 2 + p.h * z)]

lemma strip_eq (z) : q.d • strip F t z = rows (level q F t (axis z)) := by
  rw [← rows_plane, ← h.level_plane, map_smul, rows_plane]
  rfl

lemma strip_fit {z} (hz : |z| ≤ R) :
    (q.d • strip F t z).Fit (cap p) := by
  have hy : ‖axis z‖ ≤ R := (norm_axis z).le.trans hz
  obtain ⟨A, ha, he⟩ := h.level_regular hy
  rw [h.strip_eq]
  exact Pair.fit_rows he (by pay [h.range.1, h.range.2]) (h.level_bound hy) ha

variable [Cash p]

lemma face_fit (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 100) :
    (face p c q F t x).Fit (cap p) :=
  h.strip_fit ((PiLp.norm_apply_le _ _).trans
    ((hc.buffer h.range.1 hx).trans (by pay [h.range.1])))

lemma panel_fit (hc : Site R c) {z} (hz : |z| ≤ p.E ^ 100) :
    (panel p c q F t z).Fit (cap p) := by
  simpa only [face, axis_height] using h.face_fit hc ((norm_axis z).le.trans hz)

lemma face_jet (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 100) :
    JetBoundAt 6 1 (res p) (face p c q F t) x (cap p) := by
  rw [funext (face_rows p c q F t)]
  exact (h.model_jet hc hx).map_of_le_one rows norm_rows

end Photo

/-! ## Single interaction

Model drift at a receptor due to a source placed at horizontal
separation P, before time and rotation averaging. The kernel uses
vertical vorticity on the corresponding source slice.

This section introduces the formula and gives instantaneous size
bounds and smoothness. In particular smoothness in time will hold
without any regularity of depth: scaling homogeneity of the planar
kernel lets us write the model without the depth variables at all.
-/

/-- Anisotropic analog of `far`. -/
def aim (N P : ℝ) (W : R3 → R3) (r : Pair) (x : R3) : R3 :=
  ∫ y in disk N, vorticity W y x • P⁻¹ • r.kernel (ray P y x)

/-- Include the strength factor. -/
def shot (N P : ℝ) (W : R3 → R3) (r : Pair) (x : R3) : R3 :=
  r.strength • aim N P W r x

lemma shot_smul (N P W r x) {a : ℝ} (ha : a ≠ 0) :
    shot N P W (a • r) x = a ^ 2 • shot N P W r x := by
  simp only [shot, aim, Pair.strength_smul, Pair.kernel_smul _ ha, mul_smul]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : R3 → R3} {f : E → R3} {r : E → Pair}

private lemma smooth_k {w : E → R2} (hr : ContDiff ℝ ∞ r) (hw : ContDiff ℝ ∞ w)
    (hd : ∀ x, 0 < (r x).D) :
    ContDiff ℝ ∞ (fun x => (r x).kernel (w x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (Pair.smooth_kernel (hd x) _).comp
      (f := fun y => (r y, w y)) (g := Function.uncurry Pair.kernel) x
      (hr.prodMk hw).contDiffAt

lemma smooth_aim_kernel (P) (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r) (hd : ∀ x, 0 < (r x).D) :
    ContDiff ℝ ∞ (fun v : R2 × E =>
      vorticity W v.1 (f v.2) • P⁻¹ • (r v.2).kernel (ray P v.1 (f v.2))) := by
  have hs : ContDiff ℝ ∞ (fun v : R2 × E => (v.1, f v.2)) :=
    contDiff_fst.prodMk (hf.comp contDiff_snd)
  have hk := smooth_k (hr.comp contDiff_snd) ((smooth_ray P).comp hs) (fun _ => hd _)
  have jb := ((smooth_vorticity hW).comp hs).smul ((contDiff_const (c := P⁻¹)).smul hk)
  exact jb

lemma smooth_shot (N P) (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r) (hd : ∀ x, 0 < (r x).D) :
    ContDiff ℝ ∞ (fun x => shot N P W (r x) (f x)) := by
  have hs : ContDiff ℝ ∞ (fun x => (r x).strength) :=
    contDiff_iff_contDiffAt.mpr fun x => (Pair.smooth_strength (hd x)).comp x hr.contDiffAt
  exact hs.smul (smooth_disk N (smooth_aim_kernel P hW hf hr hd))

end

lemma continuous_aim_kernel (P) {W} (hW : ContDiff ℝ ∞ W) {r : Pair} (hd : 0 < r.D) (x) :
    Continuous (fun y => vorticity W y x • P⁻¹ • r.kernel (ray P y x)) := by
  have jb := (smooth_aim_kernel P hW contDiff_id
    (contDiff_const (c := r)) (fun _ => hd)).continuous.comp
    (continuous_id.prodMk (continuous_const (y := x)))
  exact jb

/-- Cell drift due to one signal, evaluated at cell location x
of a receptor at c. -/
def beam (p : Cell) (P : ℝ) (W : R3 → R3) (c : R3) (F : Motion)
    (t : ℝ) (x : R3) : R3 :=
  p.unit • shot p.N P W (strip F t (cell p c x 2)) x

/-- Reference intensity, for calibration. -/
def intensity (p : Cell) (F : Motion) (t : ℝ) : ℝ :=
  p.unit * (strip F t 0).strength

lemma smooth_beam (p P) {W} (hW : ContDiff ℝ ∞ W) (c F) :
    ContDiff ℝ ∞ (Function.uncurry (beam p P W c F)) := by
  have hh : ContDiff ℝ ∞ (fun v : ℝ × R3 => (v.1, cell p c v.2 2)) :=
    contDiff_fst.prodMk ((EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).contDiff.comp
      ((smooth_cell p c).comp contDiff_snd))
  have jb := (contDiff_const (c := p.unit)).smul (smooth_shot p.N P hW contDiff_snd
    ((smooth_strip F).comp hh) (fun _ => strip_pos ..))
  exact jb

lemma smooth_intensity (p F) : ContDiff ℝ ∞ (intensity p F) :=
  contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun x =>
    (Pair.smooth_strength (strip_pos F x 0)).comp (f := fun y => strip F y 0) x
      ((smooth_strip F).comp (contDiff_id.prodMk (contDiff_const (c := 0)))).contDiffAt)

namespace Photo
variable {p : Cell} {P : ℝ} {W : R3 → R3} {c x : R3}
  {q : Depth} {F : Motion} {t R : ℝ}
  (h : Photo p R q F t)
include h

lemma beam_eq (P W c x) :
    beam p P W c F t x = κ p q • shot p.N P W (face p c q F t x) x := by
  rw [beam, face_eq, shot_smul _ _ _ _ _ h.pos.ne', smul_smul,
    κ, div_mul_cancel₀ _ (pow_ne_zero _ h.pos.ne')]

lemma intensity_eq : intensity p F t = κ p q * (q.d • strip F t 0).strength := by
  rw [intensity, Pair.strength_smul, ← mul_assoc,
    κ, div_mul_cancel₀ _ (pow_ne_zero _ h.pos.ne')]

variable [Cash p]

lemma intensity_bounds :
    κ p q * (cap p ^ 3)⁻¹ ≤ intensity p F t ∧ intensity p F t ≤ κ p q * cap p ^ 3 := by
  rw [h.intensity_eq]
  have hf := h.strip_fit (z := 0) (by pay [h.range.1])
  constructor <;> pay [hf.strength_bounds (Cash.paid (p := p)), h.coupling]

lemma beam_jet (hP : Pitch p.N P) (hW : Shape p.N W) (hc : Site R c)
    (hx : ‖x‖ ≤ 2 * spanN p.N) :
    JetBoundAt 6 1 (scale p) (beam p P W c F t) x (κ p q * cap p ^ 20) := by
  rw [funext (h.beam_eq P W c)]
  have hx' : ‖x‖ ≤ p.E ^ 100 := by pay [hx]
  have hf := h.face_fit hc hx'
  have hj := h.face_jet hc hx'
  have hs := Pair.jet_strength (P := face p c q F t) hf hj (scale_small p) (Cash.paid (p := p))
  have hm := smooth_aim_kernel P hW.smooth contDiff_id (smooth_face p c q F t)
    (fun _ => h.panel_pos ..)
  refine ((hs.smul (jet_disk (M := cap p ^ 11) (by pay []) x hm ?_)).const_smul _).weaken
    (by pay [h.coupling, hP.vol, area_nonneg])
  intro y hy
  have hk := Pair.jet_kernel (P := face p c q F t) hf hj (scale_small p)
    (Cash.paid (p := p)).1 ((hP.ray_jet hy hx).shrink (by pay [])) (hP.far_from_origin hy hx)
  exact (((jet_vorticity (hW.jet _ (mem_univ _))).shrink (by pay [])).smul
    (hk.const_smul P⁻¹)).weaken (by pay [hP.range])

end Photo

/-! ## A quadratic stroke schedule

A stroke suitable for quadratic interaction. Two cumulative effects,
the smear and the beam, have favorable terminal values. This file
gives the certificate we require of the schedule (see also
`Schedule.lean`).
-/

/-- Cumulative diffusion contribution on W. -/
def scatter (p : Cell) (S : Stroke) (W : R3 → R3) (c : R3) (t : ℝ) (x : R3) :=
  ∫ u in S.a..t, smear p W c S.F u x

/-- Cumulative contribution to cell drift per unit signal. -/
def shine (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3) (c : R3) (t : ℝ) (x : R3) :=
  ∫ u in S.a..t, beam p P W c S.F u x

/-- Total intensity, for calibration. -/
def light (p : Cell) (S : Stroke) := ∫ u in S.a..S.b, intensity p S.F u

abbrev fieldZone (r : Rig) := closedBall (0 : R3) r.aperture

/-- Certificate: besides being a legal stroke via the rig,
we have the more specific geometry and averaging we need.
`even` and `round` compare final scatter and shine to
common values and calibrated round values respectively. -/
structure Flight (p : Cell) (r : Rig) (S : Stroke) : Prop where
  rig : r.Good p
  price : r.pay.P ∈ Icc 1 (p.E ^ strokeTiny)
  dur : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1
  fits : r.aperture ∈ Icc 1 r.seat
  flight : r.Play p .quad (fieldZone r) S.a S.b S.F
  arrive : S.F S.b = id
  picture (t) : ∃ q, Photo p r.aperture q S.F t ∧
    q.View p .quad r.pay.P (fieldZone r) S.F t (sidePer p.L)
  flux : light p S ∈ Icc (p.E ^ (-2.852 : ℝ)) (p.E ^ (-2.848 : ℝ))
  even {W c x} : Shape p.N W → Site r.aperture c → ‖x‖ ≤ 2 * spanN p.N →
    ‖scatter p S W c S.b x - scatter p S W 0 S.b x‖ ≤ p.E ^ (-40 : ℝ)
  round {P W w c x} : Chart p.N P W w → Site r.aperture c → ‖x‖ ≤ 2 * spanN p.N →
    ‖shine p S P W c S.b x - light p S • far p.N P W x‖ ≤ p.E ^ (-40 : ℝ)

namespace Flight

variable {p : Cell} {r : Rig} {S : Stroke} (h : Flight p r S)
include h

lemma room : 1 ≤ r.aperture ∧ r.aperture ≤ r.work ∧ r.work ≤ p.L / 100 :=
  ⟨h.fits.1, h.fits.2.trans h.rig.work_min,
    h.rig.support_min.trans ((le_div_iff₀' (by norm_num)).mpr h.rig.room)⟩

lemma guard (t) {x} (hx : x ∈ fieldZone r) : ‖S.F t x‖ ≤ r.work :=
  mem_closedBall_zero_iff.mp (h.flight.reach t (closedBall_subset_closedBall h.fits.2 hx))

lemma zero_site : Site r.aperture 0 := by
  unfold Site
  pay [h.room]

variable [Cash p]

lemma lt : S.a < S.b :=
  sub_pos.mp (lt_of_lt_of_le (by pay) h.dur.1)

omit [Cash p] in
lemma span {t} (ht : t ∈ Icc S.a S.b) : |t - S.a| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (sub_le_sub_right ht.2 _).trans h.dur.2

lemma ok : S.OK p .quad r.pay.P (fieldZone r) r.work where
  duration := h.dur
  start := h.flight.start
  stop := h.flight.stop
  cost := h.price
  frame := h.flight.frame
  guard t _ _ hx := h.guard t hx
  disp x _ := by rw [h.arrive, id_eq, dist_self]; pay
  preheat hf := by cases hf

end Flight
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
