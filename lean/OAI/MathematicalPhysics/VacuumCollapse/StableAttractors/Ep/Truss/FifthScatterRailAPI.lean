module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterRailLaw
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Rail -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK

-- internal

/-!
# Polarization law on installed duct segments

Using the exact polarization and damping analysis (`Rail.Polar`),
we complete the proof of `Rigged.railLaw`. We analyze corrected frames
near each pad, and verify the wire coefficient formula linking two
pads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss

noncomputable section
open scoped Dominance EvRW

set_option autoImplicit false

-- begin internal

section
namespace Rail
open scoped BdRewrite Est VDom

open Fifth ER
open scoped Matrix
open Filter Topology
open scoped Accelerate EstAuto

/-! ## Matrix preliminaries -/

section
variable {n : ℕ} {A B : ℋ (Mat n)} {d : ℝ}

/-- Well-conditioned to within subpowers. -/
structure Conditioned (A : ℋ (Mat n)) : Prop where
  bd : K.Bd 0 A
  lo : K.Lo 0 A.det

namespace Conditioned

lemma det (h : Conditioned A) : K.Mag 0 A.det := ⟨h.bd.det₀, h.lo⟩

lemma ne (h : Conditioned A) : Ev (A.det ≠ 0) := h.lo.ne_zero

lemma inv (h : Conditioned A) : Conditioned A.inv where
  bd := h.bd.mat_inv₀ h.lo
  lo := by simp_rw [Mat.det_inv]; dominance only [h.det]

lemma mul (h : Conditioned A) (g : Conditioned B) : Conditioned (A.mm B) where
  bd := h.bd.mm₀ g.bd
  lo := by simp_rw [Mat.det_mm]; dominance only [h.det, g.det]

lemma of_inv (ha : K.Bd 0 A) (hi : K.Bd 0 A.inv) (hne : Ev (A.det ≠ 0)) :
    Conditioned A := ⟨ha, hi.det_lo hne⟩

lemma neighbor (h : Conditioned B) (hd : d < 0) (e : K.Bd d (A-B)) : Conditioned A := by
  have ha : K.Bd 0 A := by vdom [e, hd, h.bd]
  have m : K.Bd d (A.det - B.det) := by simpa using ha.det_sub h.bd e
  exact ⟨ha, by vdom [m, hd, h.det]⟩

lemma inv_sub (h : Conditioned A) (g : Conditioned B) (e : K.Bd d (A-B)) :
    K.Bd d (A.inv-B.inv) := by
  simpa using h.inv.bd.mat_inv_sub g.inv.bd h.ne g.ne e

end Conditioned
end

variable [Epoch]
local notation "G" => (tensor g0)

/-- End of an installed duct, calibrated against the ideal gate chart.
`A` is the linear part of label transfer in width units. -/
structure Terminal (P : ℋ Pad) (d : ℋ Duct) (A : ℋ (Mat 3)) : Prop where
  setup : ∃ (c : ℋ Chirp) (T : ℋ (X 3 → X 3)),
    Sill.Ready P.sill G P.label c ∧
    Sill.Interface P.sill P.label c d T ∧
    Ev (∃ b, ∀ y, T y = A.mv y + b)
  patch : Sill.Patch P.sill G
  gated : Gated d P.sill
  law : Duct.Delivery d frozenStar g0
  radius : K.Lo (-0.99 * a) d.radius
  axes : Conditioned A
  pos : Ev (0 < A.det)

variable {P : ℋ Pad} {d : ℋ Duct} {A : ℋ (Mat 3)}

namespace Terminal
variable (h : Terminal P d A)
include h

lemma ok : Ev P.label.Ok := by
  obtain ⟨_, _, r, -⟩ := h.setup; exact r.ok

lemma center : Conditioned P.sill.coframe := by
  apply Conditioned.of_inv
  · dominance only [h.patch.coframe]
  · dominance only [h.patch.coframe_inv]
  · exact h.patch.normal.mono fun n => n.frame.det_pos.ne'

lemma axesCond : Conditioned P.label.frame := by
  obtain ⟨_, _, ready, -⟩ := h.setup
  have m : K.Bd 0 (P.sill.frame P.label) := by dominance only [ready.frame]
  constructor
  · apply (h.center.bd.mm₀ m).congr
    evt [h.center.ne] with ne
    rw [Sill.frame, ← Mat.mm_assoc, Mat.mm_inv ne, Mat.one_mm]
  · evrw [h.ok.mono fun o => o.det_frame]
    dominance only

end Terminal

/-- A point in tube coordinates very near passage through the gate. -/
structure At (P : ℋ Pad) (d : ℋ Duct) (A : ℋ (Mat 3)) (q : ℋ (X 4)) : Prop extends
    Terminal P d A where
  here : Duct.Here d q
  time : H.Bd (-0.997) (q 0 - P.sill.time)
  tail : H.Bd (-0.997) (X.tail q)

namespace At
open scoped Price
variable {q : ℋ (X 4)} (h : At P d A q)
include h

lemma sound : Duct.Sound d G q (0.99 * a) (0.99 * a) :=
  (h.gated.near h.here (h.time.mono (by norm_num))).2

local notation "image" => Duct.emb d q
local notation "Ω" => Sill.omega P.sill image
local notation "nearCost" => (-0.997 * a)

lemma close : K.Bd nearCost (image - P.sill.x) := by
  have r : K.Bd (-0.997 * a) (X.cons (q 0 - P.sill.time) (X.tail q)) := by
    have t : K.Bd (-0.997 * a) (q 0 - P.sill.time) := by dominance only [h.time]
    have l : K.Bd (-0.997 * a) (X.tail q) := by dominance only [h.tail]
    est
  have z : K.Bd nearCost (q - X.cons P.sill.time 0) :=
    r.congr (.all (by intro; nth_rw 3 [← X.cons_tail q]; rw [← X.cons_sub, sub_zero]))
  vdom [h.law.clear.lip h.gated.visits h.here, z, h.gated.center]

lemma small : H.Bd (-0.996) (image - P.sill.x) := by dominance only [h.close]

lemma near : Cv (image - P.sill.x) 0 :=
  h.close.cv_of_neg (by linarith only [a_pos])

lemma slow_change {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℋ (X 4 → V)}
    (hf : ∀ z : ℋ (X 4), Cv (z-P.sill.x) 0 → ordinary.Sym ⊤ f z 1 1) :
    K.Bd nearCost (f image - f P.sill.x) := by
  refine .of_dom (h.close.dom.one_segment fun z hz => ?_)
  have c := (h.close.segment_left hz).cv_of_neg (by linarith only [a_pos])
  exact (hf z c).of_ordinary.drift.lower le_top

lemma omega_close : K.Bd nearCost (Ω - 1) := by
  evrw [← h.patch.normal.mono fun n => n.omega]
  exact h.slow_change (fun _ => h.patch.omega)

lemma omega : K.Mag 0 Ω := by
  bdrew [h.omega_close] only [a_pos]
  dominance only

local notation "B" => (chart P.sill)
local notation "F" => (P.target image)

lemma chart_sym {z : ℋ (X 4)} (hz : Cv (z - P.sill.x) 0) :
    ordinary.Sym ⊤ B z 1 1 := by
  have j := (h.patch.coords hz).drift.along_jac (l := ⊤) le_top
  unfold chart; est [h.patch.omega hz]

lemma chart_close : K.Bd nearCost (B image - P.sill.coframe) := by
  apply (h.slow_change (fun _ => h.chart_sym)).congr
  evt [h.patch.normal] with n
  simp [chart, n.omega, Sill.coframe]

lemma chartCond : Conditioned (B image) :=
  h.center.neighbor (by linarith only [a_pos]) h.chart_close

lemma target : Conditioned F :=
  h.chartCond.inv.mul h.axesCond

omit h [Epoch] in
lemma metric_id (s : Sill) (x : X 4) :
    (mink 3).pull (chart s x) = s.model x := by
  unfold Sill.model chart Mat.pull
  rw [Mat.tp_smul, Mat.mm_smul, Mat.smul_mm, Mat.mm_smul, smul_smul, sq]

lemma error : K.Bd (-0.99) (G image - (mink 3).pull (B image)) := by
  have v := h.patch.error (h.small.mono (by norm_num))
  simp_rw [metric_id]; exact (Scale.bd_iff_dom.mpr v.val).mono (by norm_num)

lemma target_col : Ev ((B image).mm F = P.label.frame) := by
  evt [h.chartCond.ne] with n
  rw [Pad.target, ← Mat.mm_assoc, Mat.mm_inv n, Mat.one_mm]

lemma fit : K.Bd (-0.99) ((G image).pull F - nullMink) := by
  bdrew [h.error] only [h.target.bd]
  simp only [← Mat.pull_mm]
  evrw [h.target_col, h.ok.mono fun o => show _ = nullMink from o.nullFrame]
  simp only [sub_self]; exact .zero

lemma metricCond : Conditioned (G image) := by
  refine Conditioned.of_inv ?_ ?_ ?_
  · have m : K.g.Dom (G image) 1 := h.sound.metric.val
    dominance only [m]
  · have m : K.g.Dom (G image).inv 1 := h.sound.metric_inv.val
    dominance only [m]
  · exact h.sound.works.mono fun w => w.temporal.isMetric.det

variable [Ladder]

lemma freq : K.Bd (-0.99) (Ω • d.cov image - (G image).mv ((F).tp 0)) := by
  obtain ⟨c, T, _, k, _⟩ := h.setup
  have p : K.Bd (-0.99) (d.cov image - P.sill.planeCov P.label image) :=
    (Scale.bd_iff_dom.mpr (k.cov h.small).val).mono (by price)
  bdrew [p, h.error] only [h.omega, h.target.bd]
  apply Scale.Bd.zero.congr
  evt [h.target_col] with e
  rw [Mat.pull, Mat.mm_mv, Mat.mm_mv, ← col_mm, e, cov_col, chart, Mat.tp_smul,
    Mat.smul_mv, Sill.planeCov, sub_self]

local notation "kΩ" => (Ω • d.k G image)

lemma lift : K.Bd (-0.99) (kΩ - (F).tp 0) := by
  unfold Duct.k
  simp only [← Mat.mv_smul]
  bdrew [h.freq] only [h.metricCond.inv.bd.dom]
  apply Scale.Bd.zero.congr
  evt [h.metricCond.ne] with n
  rw [Mat.inv_mv_mv n, sub_self]

omit h [Epoch] [Ladder] in
lemma rectifies : Rectifies rectify := by
  have i : NullFrame nullMink (Mat.one 4) := Mat.pull_one _
  obtain ⟨f, hf⟩ := i.local_family
  exact Classical.epsilon_spec (p := Rectifies) ⟨Function.uncurry f, hf⟩

def centerPair : Pair := (nullMink, (Mat.one 4).tp 0)
def data [Cur] (P : Pad) (d : Duct) (q : X 4) : Pair :=
  let x := d.emb q
  ((G x).pull (P.target x), (P.target x).inv.mv (P.sill.omega x • d.k G x))

lemma data_close : K.Bd (-0.99) (data P d q - centerPair) := by
  change K.Bd _ ((G image).pull F - nullMink, (F).inv.mv kΩ - (Mat.one 4).tp 0)
  have k : K.Bd (-0.99) ((F).inv.mv kΩ - (Mat.one 4).tp 0) := by
    bdrew [h.lift] only [h.target.inv.bd.dom]
    apply Scale.Bd.zero.congr
    evt [h.target.ne] with n
    rw [← col_mm, Mat.inv_mm_self n, sub_self]
  est [h.fit]

lemma data_cv : Cv (data P d q) centerPair := by
  have h₀ := h.data_close.cv_of_neg (by norm_num)
  simpa using h₀.add (cv_const (a := centerPair))

lemma frame_close : K.Bd (-0.99) (tipFrame d P q - F) := by
  have c : K.Bd (-0.99) (rectify (data P d q) - Mat.one 4) := by
    rw [← rectifies.1]
    exact h.data_close.post_cv (rectifies.2.1.of_le (by norm_cast)) h.data_cv cv_const
  change K.Bd _ ((F).mm (rectify (data P d q)) - F)
  bdrew [c] only [h.target.bd]; simp_rw [Mat.mm_one, sub_self]; exact .zero

lemma frameCond : Conditioned (tipFrame d P q) :=
  h.target.neighbor (by norm_num) h.frame_close

lemma exact_frame : Ev (Frame (station d q (tipFrame d P q)) Ω) := by
  have r := h.data_cv.ev rectifies.2.2
  evt [h.sound.works, r, h.target.ne, h.omega.2.ne_zero] with w m n o
  dsimp only [data] at m
  have g := w.temporal.isMetric
  have k : (G image).bil kΩ kΩ = 0 := by
    unfold Duct.k
    rw [Mat.bil_smul_left, Mat.bil_smul_right, g.bil_inv_mv, w.eik, smul_zero, smul_zero]
  obtain ⟨f, e⟩ := m (g.symm.pull _) (by rw [Mat.pull_bil, Mat.mv_inv_mv n]; exact k)
  apply station_frame.mpr
  have c : tipFrame d P q = (F).mm (rectify (data P d q)) := rfl
  rw [c, NullFrame, Mat.pull_mm, col_mm]
  exact ⟨f, o, by dsimp only [data]; rw [e, Mat.mv_inv_mv n]⟩

local notation "cap" => (fun _ : Fin 4 => rate)

lemma frame_sym : K.g.Sym ⊤ (tipFrame d P) q cap 1 := by
  have caps : Ev (Duct.cap (0.99*a) (0.99*a) = cap) := .all (by intro; ext; simp [Duct.cap, rate])
  have fit : K.g.Fits ⊤ d.emb q cap 1 := by
    evrw [← caps]
    exact (h.sound.emb_drift le_rfl).fits (fun _ => by
      simp only [Pi.one_apply, one_mul]; dominance only)
  have tgt : K.g.Sym ⊤ (fun q => P.target (d.emb q)) q cap 1 := by
    have b : K.g.Sym ⊤ (B ∘ d.emb) q cap 1 := (h.chart_sym h.near).of_ordinary.comp fit
    have i := b.mat_inv h.chartCond.ne
      (show K.g.Dom (B image).inv 1 by dominance only [h.chartCond.inv.bd])
    exact (i.mm (.const (show K.g.Dom P.label.frame 1 by dominance only [h.axesCond.bd]))).mono
      (by dominance only)
  have dat : K.g.Sym ⊤ (data P d) q cap 1 := by
    have i := tgt.mat_inv h.target.ne
      (show K.g.Dom (F).inv 1 by dominance only [h.target.inv.bd])
    have o := (h.patch.omega h.near).of_ordinary.comp fit
    have k := h.sound.k_pull
    have g := h.sound.metric
    evrw [caps] at k; evrw [caps] at g
    unfold data
    dsimp only [Function.comp_def] at o k g ⊢
    est
  exact (tgt.mm (dat.drift.post_smooth_cv h.data_cv rectifies.2.1)).mono (by dominance only)

lemma tip : Tip d q (tipFrame d P) Ω :=
  ⟨⟨h.exact_frame, h.omega, h.frameCond.bd⟩, h.here, h.sound, h.frame_sym⟩

lemma adapted : Adapted (station d q (tipFrame d P q)) P.label (B image) := by
  let f : ℋ (Mat 4) := tipFrame d P q
  have cl : K.Bd (-0.99) (B image - P.label.frame.mm f.inv) := by
    have e : K.Bd (-0.99) (f.inv - (F).inv) := h.frameCond.inv_sub h.target h.frame_close
    bdrew [e] only [h.axesCond.bd]
    apply Scale.Bd.zero.congr
    evt [h.target_col, h.target.ne] with eqn ne
    rw [← eqn, Mat.mm_assoc, Mat.mm_inv ne, Mat.mm_one, sub_self]
  have m := h.exact_frame.and h.ok
  exact {
    leave := ⟨_, cl, m.mono fun m => m.1.leave m.2⟩
    enter := ⟨_, h.chartCond.inv_sub (h.axesCond.mul h.frameCond.inv) cl,
      m.mono fun m => m.1.enter m.2⟩
  }

end At

namespace Terminal
variable (h : Terminal P d A)
include h

lemma endpoint {t : ℋ ℝ} {y : ℋ (X 3)}
    (hq : Duct.Here d (X.cons t y))
    (ht : H.Bd (-0.997) (t-P.sill.time)) (hy : H.Bd (-0.997) y) :
    At P d A (X.cons t y) :=
  ⟨h, hq, ht, by simpa⟩

lemma seat {y : ℋ (X 3)} (hy : H.Bd (-0.997) y) :
    At P d A (X.cons P.sill.time y) := by
  refine h.endpoint ⟨h.gated.visits.time, ?_⟩ (by simp only [sub_self]; exact .zero) hy
  simp only [X.tail_cons]
  dominance only [hy, h.radius]

theorem endLaw [Ladder] : Pad.EndLaw P d where
  stage hq ht hy := (h.endpoint hq ht hy).adapted
  short {s t y} hs ht ws wt wy := by
    have m : Hop d s t y (tipFrame d P) := by
      refine ⟨h.law, fun r hr => ?_, by vdom [ws, wt]⟩
      have wr : H.Bd (-0.997) (r-P.sill.time) := by
        have e : Ev (|r-s| ≤ |t-s|) := hr.mono Set.abs_sub_left_of_mem_uIcc
        vdom [e, ws, wt]
      exact ⟨_, (h.endpoint (between hs ht hr) wr wy).tip⟩
    exact ⟨m.passing, m.identity, m.weight⟩

end Terminal

/-! ## Label flux at the tips

Differentiate the interface matching to compute the flux. This
accounts also for a possible clock change between different pads.
-/

def block (M : Mat 4) : Mat 3 := fun i j => M i.succ j.succ

def rb (d : Duct) (q : X 4) (F : Mat 4) : Mat 3 :=
  block ((jac d.back (d.emb q)).mm F)

omit [Epoch] in
lemma det_block (M : Mat 4) (a : ℝ) (h : M.tp 0 = a • axis (X 4) 0) :
    M.det = a * (block M).det := by
  have c (i : Fin 4) : M i 0 = if i = 0 then a else 0 := by
    change M.tp 0 i = _; rw [h]; simp
  unfold Mat.det
  rw [Matrix.det_succ_column_zero]
  have e : (block M).toMatrix = M.toMatrix.submatrix Fin.succ Fin.succ := rfl
  simp [c, e]

omit [Epoch] in
lemma density {G₀ F : Mat 4} (h : NullFrame G₀ F) :
    Real.sqrt |G₀.det| * |F.det| = 1 := by
  rw [← Real.sqrt_sq_eq_abs F.det, ← Real.sqrt_mul (abs_nonneg _)]
  have k := congrArg Mat.det h
  rw [Mat.det_pull, nullMink_det] at k
  rw [← abs_of_nonneg (sq_nonneg F.det), ← abs_mul, k]; norm_num

section
variable [Cur]

lemma flux_identity {d : Duct} {q : X 4} {F : Mat 4} {ω : ℝ}
    (hf : Frame (station d q F) ω) (w : d.Works G q)
    (b : DifferentiableAt ℝ d.back (d.emb q))
    (e : DifferentiableAt ℝ d.emb q) :
    d.flux g0 q * |ω * (rb d q F).det| = 1 := by
  let J := jac d.back (d.emb q)
  let v := d.k G (d.emb q) 0 / d.speed q
  have col : (J.mm F).tp 0 = (ω * v) • axis (X 4) 0 := by
    unfold J v
    rw [col_mm, (station_frame.mp hf).2.2, Mat.mv_smul, w.k_back e b, smul_smul]
  have det : J.det * F.det = v * (ω * (rb d q F).det) := by
    rw [← Mat.det_mm, det_block _ _ col]
    unfold rb J; ring
  unfold Duct.flux Duct.det Action.flux
  rw [Raw.mv, invTen_unpack]
  let ρ := Real.sqrt |(G (d.emb q)).det|
  let E := (jac d.emb q).det
  change |E| / _ * (ρ * |d.k G (d.emb q) 0|) * _ = _
  calc
    _ = ρ * |E * (v * (ω * (rb d q F).det))| := by
      rw [abs_mul E, abs_mul v]; unfold v; rw [abs_div, abs_of_pos w.speed]; ring
    _ = ρ * |F.det| := by
      have : E * J.det = 1 := by
        unfold E J
        rw [mul_comm, ← Mat.det_mm, ← jac_comp b e, jac_congr w.back, jac_id, Mat.det_one]
      rw [← det, ← mul_assoc E, this, one_mul]
    _ = 1 := density hf.basis

end

omit [Epoch] in
lemma label_differential (P : Pad) (d : Duct) (r : ℝ) (A : Mat 3)
    {T : X 3 → X 3} (t : ∃ b, ∀ y, T y = A.mv y + b) {x : X 4}
    (k : DifferentiableAt ℝ d.back x) (l : DifferentiableAt ℝ P.sill.coords x) (v : X 4) :
    let error := fun x => T (r • d.labels x) - r • P.sill.plane P.label x
    (jac error x).mv v = r • (A.mv (X.tail ((jac d.back x).mv v)) -
      P.label.proj.mv ((jac P.sill.coords x).mv v)) := by
  obtain ⟨b, t⟩ := t
  let π := X.tailL 3
  let L := P.label.proj.clm
  intro error
  have m : error =
      (fun x => (r • ((A.clm.comp π) ∘ d.back)) x + b) -
        (r • (L ∘ P.sill.coords)) := by
    ext1 x
    dsimp only [error]
    rw [t, Mat.mv_smul]; rfl
  have h := ((((A.clm.comp π).hasFDerivAt.comp x k.hasFDerivAt).const_smul r).add_const b).sub
    ((L.hasFDerivAt.comp x l.hasFDerivAt).const_smul r)
  rw [m, jac_mv, h.fderiv, smul_sub, jac_mv, jac_mv]; rfl

namespace At
variable {q : ℋ (X 4)} (h : At P d A q)
local notation "image" => Duct.emb d q
local notation "Ω" => Sill.omega P.sill image
local notation "B" => (chart P.sill image)
local notation "F" => (P.target image)
local notation "U" => (tipFrame d P q)
include h

lemma label_jac {v : ℋ (X 4)} (hv : K.Bd 0 v) :
    K.Bd (-0.99)
      (Ω • A.mv (X.tail ((jac d.back image).mv v)) - P.label.proj.mv ((B).mv v)) := by
  obtain ⟨_, T, _, k, t⟩ := h.setup
  have b := k.labels h.small
  let err : ℋ (X 4 → X 3) :=
    fun x => T (H.val • d.labels x) - H.val • P.sill.plane P.label x
  have dj : K.g.Dom (jac err image) (K.val ^ (-0.99 : ℝ) * H.val) :=
    (b.drift.along_jac_iso (l := ⊤) le_top).val
  have m := dj.mv hv.dom
  have k₀ : K.Bd (-0.99) (Ω • (H.val⁻¹ • (jac err image).mv v)) := by
    dominance only [m, h.omega]
  apply k₀.congr
  evt [t, h.sound.back.diff le_top, (h.patch.coords h.near).uc.diff le_top] with t k l
  have w := label_differential P d H.val A t k l v
  change (jac err image).mv v = _ at w
  rw [w, inv_smul_smul₀ H.pos.ne', smul_sub, chart, Mat.smul_mv, Mat.mv_smul]

lemma proj : K.Bd 0 P.label.proj := by
  apply Scale.Bd.pi; intro i
  evrw [h.ok.mono fun o => o.proj_eq i]; est [h.axesCond.inv.bd]

variable [Ladder]

lemma block_close : K.Bd (-0.99) (Ω • A.mm (rb d q U) - Mat.one 3) := by
  apply Scale.Bd.pi; intro i
  apply Scale.Bd.pi; intro j
  let c : ℋ (X 4) := (U).tp j.succ
  have hc : K.Bd 0 c := by unfold c; est [h.frameCond.bd]
  let φ : ℋ (X 4 → X 3) := fun v => P.label.proj.mv ((B).mv v)
  let z : ℋ (X 4) := (F).tp j.succ
  have e : K.Bd (-0.99) (φ c - φ z) := by
    unfold φ c z
    bdrew [h.frame_close] only [h.proj, h.chartCond.bd]
    simp only [sub_self]; exact .zero
  have m : K.Bd (-0.99) (Ω • A.mv (X.tail ((jac d.back image).mv c)) - φ z) := by
    apply ((h.label_jac hc).add e).congr
    evt []; unfold φ; abel
  have w : Ev (φ z i = Mat.one 3 i j) := by
    evt [h.target_col, h.ok] with a o
    unfold φ z
    rw [← col_mm, a, Mat.mv_apply, o.proj_eq]
    change (P.label.frame.inv.mm P.label.frame) i.succ j.succ = _
    rw [Mat.inv_mm_self o.nullFrame.det]
    simp [Mat.one_apply]
  simp only [Pi.sub_apply]
  evrw [← w]
  exact m.coord i

lemma flux : K.Bd (-0.997 * a) (d.flux g0 q - A.det) := by
  let R : ℋ (Mat 3) := Ω • A.mm (rb d q U)
  have m : K.Bd (-0.99) (R - Mat.one 3) := h.block_close
  have n : K.Bd 0 (Mat.one 3) := by dominance only
  have r : K.Bd 0 R := by vdom [m, n]
  have delta : K.Bd (-0.99) (R.det - 1) := by simpa using r.det_sub n m
  have p : Ev (0 < R.det) := by
    have : Ev (|R.det - 1| < 1) := by dominance only [delta]
    exact this.mono fun x => by linarith only [(abs_lt.mp x).1]
  have eq : Ev (d.flux g0 q * R.det = Ω ^ 2 * A.det) := by
    evt [p, h.pos, h.exact_frame, h.sound.works, h.sound.back.diff le_top,
      h.sound.emb.diff le_top] with rp ap f w b e
    have id := flux_identity f w b e
    rw [← abs_of_pos rp]
    have rd : R.det = (Ω * (rb d q U).det) * (Ω ^ 2 * A.det) := by
      rw [show R = Ω • _ from rfl, Mat.det_smul, Mat.det_mm]
      ring
    rw [rd, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) ap.le), ← mul_assoc, id, one_mul]
  have zero : K.Bd (-0.997 * a) (d.flux g0 q * R.det - Ω ^ 2 * A.det) := by
    evrw [eq]; simp only [sub_self]; exact .zero
  bdrew [delta, h.omega_close] only [h.law.flux_mag h.here, h.axes.bd, h.omega] at zero
  simpa only [one_pow, one_mul, mul_one] using zero

end At

/-! ## Sliding between clock and cylinder slices -/

omit [Epoch] in
lemma cyl_deriv {d : Duct} {y : X 3} {s : ℝ}
    (e : DifferentiableAt ℝ d.emb (X.cons s y)) :
    HasDerivAt (fun t => d.cyl (X.cons t y)) (d.speed (X.cons s y)) s := by
  have c : HasDerivAt (fun t => X.cons t y) (Pi.single 0 1) s := by
    apply hasDerivAt_pi.mpr; intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hasDerivAt_id' s
    · simpa using hasDerivAt_const s (y j)
  have k := HasFDerivAt.comp_hasDerivAt (f := fun t => X.cons t y) s e.hasFDerivAt c
  exact (hasDerivAt_pi.mp k 0 :)

namespace Terminal
variable {y : ℋ (X 3)} (h : Terminal P d A) (hy : H.Bd (-0.997) y)
include h hy

local notation "s₀" => P.sill.time

lemma cyl : H.Bd (-0.997) (d.cyl (X.cons s₀ y) - s₀) := by
  have v : H.Bd (-0.997) (d.emb (X.cons s₀ y) - P.sill.x) := by
    dominance only [(h.seat hy).close]
  exact v.coord 0

lemma crossing :
    ∃ t : ℋ ℝ, Duct.Here d (X.cons t y) ∧ H.Bd (-0.997) (t-s₀) ∧
      Ev (d.cyl (X.cons t y) = s₀) := by
  have m := (h.seat hy).here
  obtain ⟨t, ht, e⟩ := h.law.clear.cover m
  simp only [X.tail_cons, X.cons_zero] at ht e
  have der : Ev (∀ r ∈ Set.uIcc s₀ t,
      HasDerivAt (fun r => d.cyl (X.cons r y)) (d.speed (X.cons r y)) r) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    exact ((h.law.clear.sound (between m ht hr)).emb.diff le_top).mono cyl_deriv
  obtain ⟨r, hr, v⟩ := Ev.exists_iff.mp (der.mono mvt_uIcc) |>.imp fun _ => Ev.and_iff.mp
  refine ⟨t, ht, ?_, e⟩
  evrw [e] at v
  vdom [v, (h.law.clear.sound (between m ht hr)).speed, h.cyl hy]

open scoped SymbolEst.Linear in
lemma par_close :
    K.Bd (-0.005*a) (d.par G (X.cons s₀ y) - Ray.transport G 0 d.birth s₀ (d.launch y)) := by
  obtain ⟨t, ht, m, e⟩ := h.crossing hy
  have k := (h.seat hy).here
  have w : H.Bd (-0.005) (d.par G (X.cons t y) - d.par G (X.cons s₀ y)) := by
    apply rapid_change (f := fun r => d.par G (X.cons r y)) m; intro r hr
    have n : H.Bd (-0.997) (r-s₀) := by
      have e : Ev (|r-s₀| ≤ |t-s₀|) := hr.mono Set.abs_sub_left_of_mem_uIcc
      dominance only [e, m]
    exact (h.endpoint (between k ht hr) n hy).sound.par.comp (f := fun r => X.cons r y)
      (fits_cap (by unfold rate; est))
  evrw [show Ev (d.par G (X.cons t y) = Ray.transport G 0 d.birth s₀ (d.launch y)) from
    e.mono fun e => by rw [Duct.par, X.tail_cons, e]] at w
  vdom [w]

end Terminal

/-! ## The long transmission between two pads -/

-- seatBasis is the model at center; face is the corrected frame on the clock seat.

def seatBasis (P : Pad) := P.sill.frame P.label

def face [Cur] (d : Duct) (P : Pad) (y : X 3) := tipFrame d P (X.cons P.sill.time y)

def seatOmega (d : Duct) (P : Pad) (y : X 3) :=
  P.sill.omega (d.emb (X.cons P.sill.time y))

def cable [Cur] (d : Duct) (P Q : Pad) (y : X 3) :=
  normLine d P.sill.time Q.sill.time y (face d P y) (face d Q y)

local notation "tol" => (-0.005*a)

/-- Long duct with transmission model `m`. Accuracy is for parallel
transport between center *cylinder times*, as opposed to clock times. -/
structure Wired (d : ℋ Duct) (P Q : ℋ Pad) (m : ℋ Tx) : Prop where
  src : Terminal P d (Mat.one 3)
  dst : Terminal Q d m.A
  birth : Ev (d.birth = P.sill.time)
  gap : K.Lo 0.5 (Real.exp (Q.sill.time - P.sill.time))
  wide : Wide d
  R : K.Bd 0 m.R
  detR : Ev (m.R.det = 1)
  accuracy {y : ℋ (X 3)} : H.Bd (-0.997) y →
    ∃ b : ℋ (X 2), K.Bd 0 b ∧
      K.Bd tol ((Ray.transport G 0 d.birth Q.sill.time (d.launch y)).mm (seatBasis P) -
        ((seatBasis Q).mm (Transmit.spin m.R)).mm (Transmit.tilt b))

variable {y : ℋ (X 3)} [Ladder]

lemma Terminal.face_close (h : Terminal P d A) (hy : H.Bd (-0.997) y) :
    K.Bd tol (face d P y - seatBasis P) := by
  have q := h.seat hy
  have m := q.chartCond.inv_sub h.center q.chart_close
  unfold face
  bdrew [q.frame_close] only
  unfold Pad.target seatBasis Sill.frame
  bdrew [m] only [h.axesCond.bd]
  simp only [sub_self]; exact .zero

namespace Wired
variable {Q : ℋ Pad} {m : ℋ Tx} (h : Wired d P Q m) (hy : H.Bd (-0.997) y)
local notation "s₀" => P.sill.time
local notation "t₀" => Q.sill.time
local notation "ray" => (Ray.transport G 0 d.birth t₀ (d.launch y))
local notation "par" => (d.parallel g0 s₀ t₀ y)
local notation "F" => (face d P y)
local notation "U" => (face d Q y)
local notation "wire" => (cable d P Q y)
include h hy

omit [Ladder] in
lemma par_estimate : K.Bd 0 par ∧ K.Bd tol (par - ray) := by
  have L := h.src.par_close hy
  have id : Ev (Ray.transport G 0 d.birth s₀ (d.launch y) = Mat.one 4) :=
    h.birth.mono fun e => by rw [e, Ray.transport_self]
  evrw [id] at L
  have i : Conditioned (Mat.one 4) := ⟨by dominance only,
    by simp_rw [Mat.det_one]; dominance only⟩
  have j := i.neighbor (by linarith only [a_pos]) L
  have k : K.Bd 0 (d.par G (X.cons t₀ y)) := by
    dominance only [(h.dst.seat hy).sound.par.val]
  refine ⟨k.mm₀ j.inv.bd, ?_⟩
  unfold Duct.parallel
  bdrew [j.inv_sub i L] only [k]
  simp_rw [Mat.inv_one, Mat.mm_one]
  exact h.dst.par_close hy

lemma lifted :
    ∃ b : ℋ (X 2), K.Bd tol ((par).mm F -
      (U).mm ((Transmit.spin m.R).mm (Transmit.tilt b))) := by
  obtain ⟨b, hb, e⟩ := h.accuracy hy
  refine ⟨b, ?_⟩
  have sp : K.Bd 0 (Transmit.spin m.R) := by unfold Transmit.spin; est [h.R]
  have tl : K.Bd 0 (Transmit.tilt b) := by unfold Transmit.tilt; est
  obtain ⟨p, pc⟩ := h.par_estimate hy
  simp only [← Mat.mm_assoc]
  bdrew [h.dst.face_close hy, h.src.face_close hy] only [sp, tl, p]
  bdrew [pc] only [show K.Bd 0 (seatBasis P) from (h.src.center.inv.mul h.src.axesCond).bd]
  exact e

def idx : Fin 2 → Fin 4 := ![1, 2]

omit h hy [Epoch] [Ladder] in
lemma axes_idx (S : Stage) (i : Fin 2) : S.e i = S.F.tp (idx i) := by fin_cases i <;> rfl

def overlap (r : Relay) (L : Mat 4) : Mat 4 :=
  r.dst.F.tp.mm (Mat.mm (unpack r.dst.g) L)

omit h hy [Epoch] [Ladder] in
lemma cross_eq (r : Relay) (i j : Fin 2) :
    r.rotation i j = overlap r (r.parallel.mm r.src.F) (idx i) (idx j) := by
  rw [Relay.rotation, turn, axes_idx, axes_idx, ← col_mm]
  exact (Raw.dot_mv _ _ _).symm

omit h hy [Epoch] [Ladder] in
lemma cross_model (r : Relay) (hf : NullFrame (unpack r.dst.g) r.dst.F)
    (R : Mat 2) (b : X 2) (i j : Fin 2) :
    overlap r (r.dst.F.mm ((Transmit.spin R).mm (Transmit.tilt b))) (idx i) (idx j) = R i j := by
  have eq (M : Mat 4) : overlap r (r.dst.F.mm M) = nullMink.mm M := by
    rw [← hf, Mat.pull, overlap, Mat.mm_assoc, Mat.mm_assoc]
  rw [eq]
  fin_cases i <;> fin_cases j <;> simp [idx, Mat.mm_apply, Fin.sum_univ_four, nullMink,
    Transmit.spin, Transmit.tilt]

lemma rotation : K.Bd tol ((wire).rotation - m.R) := by
  obtain ⟨b, hb⟩ := h.lifted hy
  have D := h.dst.seat hy
  have v : K.Bd 0 (wire).dst.F := D.frameCond.bd
  have g : K.Bd 0 (unpack (wire).dst.g) := D.metricCond.bd
  have r : K.Bd tol (overlap wire ((par).mm F) -
      overlap wire ((U).mm ((Transmit.spin m.R).mm (Transmit.tilt b)))) := by
    unfold overlap
    bdrew [hb] only [v, g]
    simp only [sub_self]; exact .zero
  refine Scale.Bd.pi fun i => Scale.Bd.pi fun j => ((r.coord (idx i)).coord (idx j)).congr ?_
  evt [D.exact_frame] with f
  simp only [Pi.sub_apply, cross_eq, ← cross_model wire f.basis m.R b i j]
  rfl

lemma det : Ev (0 < (wire).rotation.det) := by
  have r := h.rotation hy
  have n : K.Bd 0 (wire).rotation := by vdom [r, h.R]
  have k := n.det_sub h.R r
  evrw [h.detR] at k
  have : Ev (|(wire).rotation.det - 1| < 1) := by dominance only [k]
  exact this.mono fun x => by linarith only [(abs_lt.mp x).1]

omit h hy [Epoch] [Ladder] in
lemma sqrt_change {x z : ℋ ℝ} (hx : Ev (0 < x)) (hz : Ev (0 < z)) {d : ℝ}
    (diff : K.Bd d (x-z)) : K.Bd (d/2) (Real.sqrt x - Real.sqrt z) := by
  have : Ev ((Real.sqrt x - Real.sqrt z)^2 ≤ |x-z|) := by
    evt [hx, hz] with x0 z0
    have sqx := Real.sq_sqrt x0.le
    have sqz := Real.sq_sqrt z0.le
    rcases le_total (Real.sqrt x) (Real.sqrt z) with h | h
    · apply le_trans _ (neg_le_abs _)
      nlinarith only [sqx, sqz, h, Real.sqrt_nonneg x]
    · apply le_trans _ (le_abs_self _)
      nlinarith only [sqx, sqz, h, Real.sqrt_nonneg z]
  dominance only [this, diff]

local notation "fluxS" => (d.flux g0 (X.cons s₀ y))
local notation "fluxT" => (d.flux g0 (X.cons t₀ y))

lemma density_ratio : K.Bd (-0.997 * a) (fluxS / fluxT - 1/m.A.det) := by
  have s := h.src.seat hy
  have t := h.dst.seat hy
  have k := s.flux
  simp_rw [Mat.det_one] at k
  bdrew [k, t.flux] only [h.src.law.flux_mag s.here, h.dst.law.flux_mag t.here,
    h.dst.axes.det, h.dst.axes.bd]
  simp only [sub_self]; exact .zero

lemma gain : K.Bd tol ((wire).gain - (Real.sqrt m.A.det)⁻¹) := by
  have sp := h.src.law.flux_pos (h.src.seat hy).here
  have tp := h.dst.law.flux_pos (h.dst.seat hy).here
  have k := sqrt_change ((sp.and tp).mono fun e => div_pos e.1 e.2)
    (h.dst.pos.mono (div_pos one_pos)) (h.density_ratio hy)
  simp only [one_div, Real.sqrt_inv] at k
  let r : ℋ ℝ := s₀ - t₀ + (d.cyl (X.cons t₀ y) - d.cyl (X.cons s₀ y))
  have b : K.Bd (-0.997 * a) r := by unfold r; vdom [h.src.cyl hy, h.dst.cyl hy]
  have b' : Ev (|r| ≤ 1) := by dominance only [b]
  have w : K.Bd tol (Real.exp r - 1) := by
    dominance only [b, b'.mono Real.abs_exp_sub_one_le]
  have v : K.Bd 0 (Real.exp r) := by vdom [w]
  dsimp only [cable, normLine, line, relay, Duct.gain]
  simp only [← mul_assoc, ← Real.exp_add]
  change K.Bd tol (Real.exp r * Real.sqrt (fluxS / fluxT) - _)
  bdrew [k] only [v]
  bdrew [w] only [h.dst.axes.det, h.dst.pos]
  simp only [one_mul, sub_self]; exact .zero

omit [Ladder] in
lemma leg : Leg d s₀ t₀ y where
  start := (h.src.seat hy).here
  finish := (h.dst.seat hy).here
  law := h.src.law
  wide := h.wide
  gap := by dominance only [h.gap]

lemma arm : Arm wire (seatOmega d P y) (seatOmega d Q y) :=
  (h.leg hy).arm (h.src.seat hy).tip.toFramed (h.dst.seat hy).tip.toFramed (h.det hy)

lemma coeff (i : Hel) : K.Bd tol ((wire).weight i - m.coeff i) := by
  have e : Ev (m.coeff i = ((Real.sqrt m.A.det)⁻¹ : ℝ) * spin m.R i) :=
    .all (by intro; rw [Tx.coeff, spin, Complex.ofReal_inv, div_eq_mul_inv, mul_comm])
  have r := h.rotation hy
  have b : Ev (‖spin (wire).rotation i‖ = 1) :=
    (h.arm hy).ok.mono fun o => o.rotation.unit i
  have k : K.Bd tol (spin (wire).rotation i - spin m.R i) := by
    let w : Mat 2 → ℂ := fun R =>
      let z : ℂ := ⟨R 0 0, R 1 0⟩
      if i = .pos then z else star z
    have dw : K.Bd tol (w (wire).rotation - w m.R) := by
      cases i <;> simp only [w, Complex.mk_eq_add_mul_I, reduceCtorEq, ite_true, ite_false]
      all_goals
        bdrew [r] only
        simp only [sub_self]; exact .zero
    change Ev (‖w (wire).rotation ^ 2‖ = 1) at b
    change K.Bd tol (w (wire).rotation ^ 2 - w m.R ^ 2)
    simp only [sq_sub_sq]
    have a : K.Bd 0 (w (wire).rotation) := by dominance only [b]
    have a' : K.Bd 0 (w m.R) := by vdom [a, dw]
    exact (a.add a').mul dw |>.mono (by simp)
  evrw [e]
  unfold Relay.weight
  open scoped ActualSize in bdrew [h.gain hy] only [b]
  bdrew [k] only [h.dst.axes.det, h.dst.pos]
  simp only [sub_self]; exact .zero

local notation "cost" => (fun _ : Fin 3 => H.val ^ (0.995 : ℝ))

open scoped Matrix.Norms.Elementwise
open scoped SymbolEst.Linear in
lemma regular :
    Moving (cable d P Q) y cost ∧
      K.g.Sym ⊤ (fun z => (cable d P Q z).E) y cost (K.val ^ (0.000001 : ℝ)) := by
  have hp : K.g.Drift ⊤ (fun z => (s₀, t₀, z)) y cost rate⁻¹ := by unfold rate; est
  have hb : K.g.Dom (Real.exp (s₀-t₀) * Real.exp (t₀-s₀)) 1 := by
    simp_rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
    exact .refl
  have f := (h.src.seat hy).tip
  have g := (h.dst.seat hy).tip
  exact ⟨journey_moves hp h.src.law f g hb,
    Leg.sym (p := fun z => (s₀, t₀, z)) (h.leg hy) hp f g hb⟩

lemma germ : Ev (∀ᶠ z in 𝓝 y, (cable d P Q z).Splits (cable d P Q z).splitter) := by
  have m : Ev (∀ z, ‖z-y‖ < H.val ^ (-1 : ℝ) →
      (cable d P Q z).Splits (cable d P Q z).splitter) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    exact (h.arm (y := z) (by vdom [hy, hz])).ok.mono fun o => o.splits
  evt [m] with e
  filter_upwards [Metric.ball_mem_nhds y (Real.rpow_pos_of_pos H.pos (-1))] with z hz
  exact e z (by rwa [Metric.mem_ball, dist_eq_norm] at hz)

end Wired

theorem wired_cable {p : ℋ Port} {j : ℋ ℤ}
    (h : Wired (duct p j) (here p j) (there p j) (optic.tx p))
    (delay : Ev ((there p j).sill.time - (here p j).sill.time = mark (board.shift p)))
    (hy : H.Bd (-0.997) y) : Cable p j y := by
  have e : Ev (long p j = cable (duct p j) (here p j) (there p j)) := by
    evt [delay] with a
    funext z
    unfold long; dsimp only
    rw [← a, neg_sub]; rfl
  have arm := h.arm hy
  have reg := h.regular hy
  obtain ⟨v1, v2, v3⟩ := reg.1.split (h.germ hy) arm.weight reg.2
  constructor
  · obtain ⟨a, b⟩ := arm.passing
    constructor
    · evrw [e]; exact a
    · intro d v hv; evrw [e]; exact b hv
  · evrw [e]; exact reg.1.weight
  · evrw [e]
    have : K.Bd (-0.005*a) ((cable (duct p j) (here p j) (there p j) y).weight -
        (optic.tx p).coeff) := .pi fun i => h.coeff hy i
    dominance only [this]
  · evrw [e]; exact v1
  · evrw [e]; exact v2
  · evrw [e]; exact v3
  · evrw [e]; exact arm.ok.mono fun o => o.splits
  · evrw [e]; exact arm.ok.mono fun o => o.feeds
  · intro v hv; evrw [e]
    exact (h.leg hy).damps h.gap (h.src.seat hy).tip.toFramed
      (h.dst.seat hy).tip.toFramed (h.det hy) hv

end Rail
end

/-! ## Installation -/

section
namespace Rail
open Fifth ER
open scoped Accelerate

variable [Epoch] {p : ℋ Port} {j : ℋ ℤ}

lemma radius (h : DuctGood p j) : K.Lo (-0.99 * a) (duct p j).radius := by
  dominance only [h.radius_lo]

attribute [local instance] BeamOK.delivery
variable [Rigged]

lemma start (h : Ev (board.HasOut p)) :
    Terminal (here p j) (duct p j) (Mat.one 3) where
  setup := ⟨_, _, GatePatches.ready j (h.mono Or.inr), GateInterfaces.launch j h,
    .all (by intro; exact ⟨0, fun _ => by simp⟩)⟩
  patch := GatePatches.patch j (h.mono fun h => h.1)
  gated := (GoodDucts.good j h).at_birth
  law := GoodDelivery.good j h
  radius := radius (GoodDucts.good j h)
  axes := ⟨by dominance only, by simp only [Mat.det_one]; dominance only⟩
  pos := .all (by intro; rw [Mat.det_one]; exact zero_lt_one)

variable (h : Ev (board.IsWire p))
include h

lemma target : Ev (board.HasIn (board.dst p)) := by
  evt [board_wf, h] with w hw; exact w.target _ hw

lemma stop :
    Terminal (there p j) (duct p j) (optic.tx p).A := by
  have f := h.mono fun h => h.1
  have d := GoodDucts.good j f
  have t := wire_tx p h
  have pos := t.ok.mono fun e => e.2.1
  exact {
    setup := ⟨_, _, GatePatches.ready _ ((target h).mono Or.inl), GateInterfaces.receive j h,
      .all (by intro; exact ⟨_, fun _ => rfl⟩)⟩
    patch := GatePatches.patch _ ((target h).mono fun e => e.1)
    gated := d.at_dst h
    law := GoodDelivery.good j f
    radius := radius d
    axes := Conditioned.of_inv t.linear t.inverse (pos.mono fun e => e.ne')
    pos := pos
  }

lemma delay_eq :
    Ev ((there p j).sill.time - (here p j).sill.time = mark (board.shift p)) := by
  obtain ⟨T, e⟩ := Rigged.synced
  dsimp only [there, here, slot]
  evrw [e (j + board.shift p) ((target h).mono fun v => v.1), e j (h.mono fun v => v.1.1)]
  evt []
  rw [mark_add]; ring

lemma gap : K.Lo 0.5 (Real.exp ((there p j).sill.time - (here p j).sill.time)) := by
  evrw [delay_eq (j := j) h]
  intro r hr
  evt [wire_delay p h] with v
  have b := v.1
  rw [delay, le_div_iff₀ (Real.log_pos K.one_lt)] at b
  rw [Real.rpow_def_of_pos K.pos, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  nlinarith only [b, hr, Real.log_pos K.one_lt]

lemma rot : K.Bd 0 (optic.tx p).R := by
  have : Ev (‖(optic.tx p).R‖ ≤ 1) := (wire_tx p h).ok.mono fun w => w.2.2.norm_le
  dominance only [this]

lemma wired : Wired (duct p j) (here p j) (there p j) (optic.tx p) := by
  have f := h.mono fun h => h.1
  have g := GoodDucts.good j f
  have k : Ev (board.Regular p) := by
    evt [h] with h
    refine ⟨.inr h.1, ?_⟩
    rintro ⟨_, _, e⟩
    rw [h.2] at e
    contradiction
  refine ⟨start f, stop h, g.birth, gap h, ⟨g.regular k, ?_⟩, rot h,
    (wire_tx p h).ok.mono (fun v => v.2.2.2), ?_⟩
  · simpa only [neg_mul] using radius g
  intro y hy
  obtain ⟨b, wb, e⟩ := (TxAccurateAll.tx j h).rotation
  evrw [g.birth, g.launch]
  refine ⟨b, by dominance only [wb], ?_⟩
  change K.Bd _ ((Ray.transport _ _ (txTime p j) (txOutTime p j) (txPose p j y)).mm
    (txFrame p j) - txOutFrame p j b)
  dominance only [e (by norm_num) (by norm_num) hy]

end Rail
end

-- end internal

open Truss.Rail -- internal

/-- Polarization law for the rails in a rigged geometry. -/
public theorem Rigged.railLaw [Epoch] [Rigged] : RailLaw := /-impl-/ by
  have := BeamOK.delivery
  exact {
    here_pad _ o := (start o).endLaw
    there_pad _ h := (stop h).endLaw
    wire {_} _ h {_} hy := wired_cable (wired h) (delay_eq h) (hy.mono (by norm_num))
    print {_} _ ho {_} hx hy ht :=
      remoteLaw ⟨hx, GoodDelivery.good _ ho, ((start ho).seat (hy.mono (by norm_num))).tip⟩ ht }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss
