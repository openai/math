module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Site
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn

/-!
# Angle in the lifted frame

We compare coframes through the ribbon. The scaled u-row in the
incident frame points in the initial direction up to width-sized
errors, by radial Taylor. The u-row pulled through the straight chart
also has small angle there by the phase stripe. Thus the phase rows
of the two frames nearly align. By duality and the orthogonality of the
null generator this gives alignment of the generator columns too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate
open Opt.Frame (b)
open Ribbon Ledger
open Kit (Lens)
open ER

variable [Epoch]

/-! ## The tape coframe -/

section
variable [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4)

@[expose] public def coframe : Mat 4 :=
  ((R.tapes l).frm (read R p l x)).inv.mm (StableAttractors.jac R.master (p.host.y x))

def undo : Mat 4 :=
  (StableAttractors.jac R.master (p.host.y x)).inv.mm ((R.tapes l).frm (read R p l x))

def tap (R : Region) (l : Lens) (i : Fin 4) (y : X 4) :=
  (R.tapes l).djFrame (R.roster l).s y 0 i

end

variable {q : Bill} {R : Region} {p : ℋ Panel} {l : ℋ Lens} {x : ℋ (X 4)}

local notation "𝓈" => (Case.s (Region.roster R l))
local notation "ξ" => (read R p l)
local notation "A" => (coframe R p l)
local notation "w" => (tap R l)

namespace Aperture
variable (h : Aperture q R p l x)
include h

local notation "μ" => (fun j => (Span.par 𝓈 (ξ x) j)⁻¹)

lemma par_along {y : ℋ (X 4)} (hy : (tapeTest R l).In y) i :
    Ev (0 < (𝓈).par y i) ∧ K.g.Dom ((𝓈).par y i) 1 ∧
      K.g.Dom ((𝓈).d (y 3)) ((𝓈).par y i) :=
  h.test.par hy.time i

lemma par_peak i : K.g.Dom (μ i) (p.d x)⁻¹ := by
  dominance only [h.par_along h.test_in i, h.depths, h.dp]

lemma par_addr i : K.g.Dom (μ i) (addr R p l x i) := by
  cases i using tx_cases with
  | tx i =>
    simp only [addr_tx, Span.par, ixt_tx]
    dominance +defeq only [h.b_pos x, h.b_small x]
  | _ => change K.g.Dom ((1 : ℝ)⁻¹ : ℋ ℝ) 1; dominance only

lemma fine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {y : ℋ (X 4)} (hy : (tapeTest R l).In y)
    (g : (tapeTest R l).Fine R.reed.p (fun _ => f) (fun _ => 1)) :
    q.book.Ink 35 0 f y (fun i => ((𝓈).par y i)⁻¹) 1 := by
  have hh : K.g.Sym ⊤ f y ((𝓈).slow R.reed.R y) ((𝓈).R0 ^ (0.000001 : ℝ) * 1) :=
    (g _ hy [] (by decide)).curryRight (right_only _)
  refine feed hh ?_ (by dominance only [h.sep, h.tape])
  intro i
  have hg : K.g.Dom ((𝓈).slow R.reed.R y i * (𝓈).par y i) R.reed.R :=
    (h.test.caps hy.time i).2.2.2.2.2.1
  dominance only [h.par_along hy i, hg, h.tape]

lemma par_raw :
    q.book.Route 34 620 ξ x (fun _ => (p.d x)⁻¹) μ := by
  intro i
  refine ⟨p.d x, ?_, by dominance only [h.par_peak i]⟩
  have hz : q.book.Stroke 34 620 (fun z => ξ z i) x (fun _ => 1) 1 :=
    ((h.stripes.raw.apply i).tick (by decide)).stroke
  intro t
  exact (hz t).reprice
    (fun _ => by dominance only [h.dp]) (fun _ => by dominance only [h.dp])

lemma par_note :
    q.book.Route 34 620 ξ x (note p x) μ :=
  h.address.weaken le_rfl le_rfl (fun _ => .refl) h.par_addr

lemma path_route :
    q.book.Route 34 600 p.host.y x (fun _ => 1) (fun _ => 1) :=
  fun i => ⟨1, (h.path _ h.dom).clm (.proj i), by dominance only⟩

/-- Ink estimates on the coframe and its inverse, at any costs for which we
can pay the parabolic tape costs `μ`. Used with `note` and (for `Flex`)
with inverse depth. -/
lemma frame_pair {c : ℋ (X 4)}
    (hc : ∀ i, K.g.Dom (1 : ℋ ℝ) (c i))
    (rt : q.book.Route 34 620 ξ x c μ) :
    q.book.Ink 34 622 A x c 1 ∧ q.book.Ink 34 622 (undo R p l) x c 1 := by
  obtain ⟨m, n⟩ := h.master _ h.dom
  have fr := ((h.fine h.test_in h.geometry.frm).lower (by decide)).comp rt
  have fi := ((h.fine h.test_in h.geometry.frm_inv).lower (by decide)).comp rt
  have em := ((Ink.of_sym m (i := 0)).comp h.path_route).cost hc
  have ei := ((Ink.of_sym n (i := 0)).comp h.path_route).cost hc
  exact ⟨(fi.mm em).mono (by dominance only), (ei.mm fr).mono (by dominance only)⟩

public lemma coframe_note : q.book.Ink 34 622 A x (note p x) 1 :=
  (h.frame_pair (h.note_lo h.dom) h.par_note).1

lemma undo_note : q.book.Ink 34 622 (undo R p l) x (note p x) 1 :=
  (h.frame_pair (h.note_lo h.dom) h.par_note).2

public lemma flex_coframe {c : ℋ ℝ} (hc : K.g.Dom (1 : ℋ ℝ) c) :
    Flex p x c A (p.d x)⁻¹ := by
  refine flex_ink (h.frame_pair (fun _ => by dominance only [h.dp]) h.par_raw).1 ?_ ?_
  · refine .pi fun i => .pi fun j => ?_
    simp only [coframe, Mat.mm]
    refine .sum _ fun k _ => ?_
    exact (((h.frm_bound.2.clm (.proj i)).clm (.proj k)).mul_real
      (((h.master _ h.dom).1.val.clm (.proj k)).clm (.proj j))).trans (by dominance only [h.dp])
  · intro j
    dominance +defeq only [hc, h.ell, h.tick_cheap (622+1)]

/-! ## The small angle within the tape

We estimate the depth-scaled u-row `tap` in tape frame away from the
e-column; it vanishes on the axis, so we apply Taylor once (along
`spoke`). -/

lemma tap_inv :
    q.book.Ink 34 621 (fun z => (w 0 (ξ z))⁻¹) x (note p x) 1 :=
  ((h.fine h.test_in h.geometry.djFrame_inv).lower (by decide)).comp h.par_note

lemma tap_all {y : ℋ (X 4)} (hy : (tapeTest R l).In y) (i) :
    q.book.Ink 35 1 (w i) y (fun j => ((𝓈).par y j)⁻¹) 1 := by
  unfold tap Tube.djFrame Mat.mm
  refine .sum _ fun k _ => ?_
  exact (((h.fine hy (h.geometry.dj 0)).apply k).mul
    (((h.fine hy h.geometry.frm).apply k).apply i)).mono (by dominance only)

section
omit [Epoch]

def spoke (t : ℝ) (y : X 4) := ixt (y 0) (t • xx y) (y 3)

omit h in
lemma spoke_eq (y : X 4) (t : ℝ) :
    axisPt (axisKey y) + t • (y - axisPt (axisKey y)) = spoke t y := by
  funext i
  cases i using tx_cases <;> simp [axisPt, axisKey, spoke, ixt_tx, xx, ixt_zero, ixt_last]

end

lemma spoke_in (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) : (tapeTest R l).In (spoke t (ξ x)) := by
  refine inTube_ixt h.test_in.label ?_ h.test_in.time
  evt [ht, h.test_in.width] with ht hw
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw

lemma spoke_route (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
    q.book.Route 34 620 (fun z => spoke t (ξ z)) x (note p x) μ := by
  intro i
  cases i using tx_cases with
  | tx i =>
    obtain ⟨a, ha, hd⟩ := h.par_note (tx i)
    refine ⟨t*a, ?_, ?_⟩
    · change q.book.Stroke _ _ (fun z => spoke t (ξ z) (tx i)) _ _ _
      simp only [spoke, ixt_tx]
      exact stroke_scale ha t
    · change Ev (0 ≤ t ∧ t ≤ 1) at ht
      dominance only [hd, Ev.and_iff.mp ht]
  | _ => exact h.par_note _

lemma tap_start {i} (hi : i ≠ 0) :
    Ev (∀ᶠ z in 𝓝 x, w i (axisPt (axisKey (ξ z))) = 0) := by
  evt [h.geometry.center _ (h.test.axis_in h.test_in), h.stripes.raw.uc.continuous] with c g
  have ak : Continuous axisKey := by unfold axisKey; fun_prop
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (ak.continuousAt.comp g)).eventually c] with z hz
  cases i using tx_cases with
  | tx i => exact hz.screen i
  | _ => first | contradiction | exact hz.null

lemma tap_small {i} (hi : i ≠ 0) :
    q.book.Ink 34 622 (fun z => w i (ξ z)) x (note p x) (b p x * (p.d x)⁻¹) := by
  let o : ℋ (X 4 → X 4) := fun z => axisPt (axisKey (ξ z))
  let v : ℋ (X 4 → X 4) := fun z => ξ z - o z
  have hv : q.book.Ink 34 620 v x (note p x) (b p x) := by
    refine Ink.pi fun j => ?_
    cases j using tx_cases with
    | tx j =>
      simp only [v, o, Pi.sub_apply, axisPt, ixt_tx, Pi.zero_apply, sub_zero]
      exact h.stripes.transverse j
    | _ =>
      simp only [v, o, Pi.sub_apply, axisPt, axisKey, ixt_zero, ixt_last, sub_self]
      exact .const' .zero
  have ho : UCAt ⊤ o x := by
    simpa only [v, sub_sub_cancel] using (h.note_raw.sub hv).uc
  suffices hh : q.book.Ink 34 622 (fun z => w i (o z + v z))
      x (note p x) (b p x * (p.d x)⁻¹) by
    simpa only [v, add_sub_cancel] using hh
  refine ink_line ho hv.uc ?_ (vanishes (h.tap_start hi)) ?_
  · intro t ht
    simp only [v, o, spoke_eq]
    exact (h.tap_all (h.spoke_in t ht) i).uc
  · intro t ht j
    simp only [v, o, spoke_eq]
    refine (hv.apply j).mul (j := 621) ?_
    have hw : q.book.Ink 35 1 (w i) (spoke t (ξ x)) μ 1 :=
      h.tap_all (h.spoke_in t ht) i
    refine ((hw.pd j).comp (f := fun z => spoke t (ξ z)) (x := x) (h.spoke_route t ht)).mono ?_
    dominance only [h.par_peak j]

end Aperture

/-! ## Aligning frames via the phase

The straight panel has its own optical coordinate; its label
gradient and the tape label gradient agree, to small error on
the whole region of interest. We'll exploit this in `Square`.
Below `L` denotes the matrix expressing panel vectors in tape
frame, and `M` the inverse. -/

section
variable [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4)

def D := (R.roster l).s.d (read R p l x 3)

def rawJac := (coframe R p l x).mm (p.host.J x)

def backJac := (p.host.J x).inv.mm (undo R p l x)

end

local notation "δ" => (D R p l)
local notation "L" => (rawJac R p l)
local notation "M" => (backJac R p l)

lemma Wet.point (h : Wet q R p l x) :
    Ev (Tube.PointOK 𝓈 (R.tapes l) (ξ x)) :=
  (h.geometry.point _ h.test_in).mono (fun e => e.self_of_nhds)

lemma Wet.back (h : Wet q R p l x) :
    Ev (DifferentiableAt ℝ (R.tapes l).back ((R.tapes l).emb (ξ x))) := by
  evt [(h.geometry.back _ h.test_in).diff le_top] with hb
  exact hb.comp _ (differentiableAt_const R.reed.p |>.prodMk differentiableAt_id)

lemma Wet.tap_matrix (h : Wet q R p l x) :
    Ev (DifferentiableAt ℝ ξ x ∧
      ((R.tapes l).djFrame 𝓈 (ξ x)).mm (L x) = δ x • StableAttractors.jac ξ x) := by
  evt [h.valid, h.dom, h.spot, h.point, h.emb, h.back] with v hx sp pt e hb
  have gy := (v.host.smooth_y _ (v.same.1.symm ▸ hx)).diff le_top
  have gm := sp.smooth.diff le_top
  let g := R.master ∘ p.host.y
  let off := (R.roster l).offset
  have gg : DifferentiableAt ℝ (fun z => g z - off) x :=
    (gm.comp x gy).sub_const off
  change (R.tapes l).emb (ξ x) = g x - off at e
  rw [e] at hb
  refine ⟨hb.comp x gg, ?_⟩
  have shift : StableAttractors.jac (fun z => g z - off) x = StableAttractors.jac (R.master ∘ p.host.y) x := by
    unfold StableAttractors.jac
    rw [fderiv_sub_const]
  change _ = δ x • StableAttractors.jac ((R.tapes l).back ∘ (fun z => g z - off)) x
  rw [jac_comp (F := fun z => g z - off) hb gg, shift, jac_comp gm gy]
  unfold Tube.djFrame Tube.dj Tube.jacBack rawJac coframe
  rw [Mat.mm_assoc, Mat.mm_assoc ((R.tapes l).frm (ξ x)).inv,
    ← Mat.mm_assoc ((R.tapes l).frm (ξ x)),
    Mat.mm_inv pt.frame_det, Mat.one_mm, Mat.smul_mm, e]
  rfl

section
variable [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4)

def defect (i) := pd i (phase (ratio R p l) (read R p l)) x

def mismatch := G p x - Light.form.pull (coframe R p l x)

def gram (p : Panel) (x : X 4) := (G p x).pull (p.host.J x)

/-- The row `w L` is just `D` times a multiple of the panel label row,
up to `defect`. Rearrange this fact to align the e-row
of L (`skew`); and multiplying first by M, align the
label row of M (`dual`). This also aligns the generator
column of L via Gram (`tilt`). -/
structure Square : Prop where
  skew (i) : i ≠ 0 →
    rawJac R p l x 0 i = (tap R l 0 (read R p l x))⁻¹ *
      (D R p l x * defect R p l x i -
        ∑ j : Fin 3, tap R l j.succ (read R p l x) * rawJac R p l x j.succ i)
  dual (i) :
    ratio R p l * backJac R p l x 0 i =
      (D R p l x)⁻¹ * tap R l i (read R p l x) -
        ∑ j, defect R p l x j * backJac R p l x j i
  tilt (i) :
    (rawJac R p l x).tp.mm Light.form 1 i = gram p x 1 0 * backJac R p l x 0 i -
      (p.host.J x).tp.mm ((mismatch R p l x).mm (undo R p l x)) 1 i

end

omit [Epoch] in
lemma gram_flat {p : Panel} (v : Valid p) {x} (hx : x ∈ p.dom) (i : Fin 3) :
    gram p x 1 i.succ = 0 := by
  have hb := (v.flat x hx).2.1 i
  have pos : 0 < Frame.unit p i.succ x := by
    cases i using Fin.cases with
    | zero => exact zero_lt_one
    | succ j => simpa [Frame.unit, X.cons] using (v.scales x hx).2.1 j
  change (p.host.depth x)⁻¹ * gram p x 1 i.succ * 1 * _ = 0 at hb
  have dp := v.host.depth_pos _ (v.same.1.symm ▸ hx)
  simpa [pos.ne', dp.ne'] using hb

lemma Wet.square (h : Wet q R p l x) : Ev (Square R p l x) := by
  evt [h.tap_matrix, h.point, h.spot, h.valid, h.dom] with e pt sp v hx
  have inv : (A x).mm (undo R p l x) = Mat.one 4 := by
    unfold coframe undo
    rw [Mat.mm_assoc, ← Mat.mm_assoc (StableAttractors.jac R.master _), Mat.mm_inv sp.det,
      Mat.one_mm, Mat.inv_mm_self pt.frame_det]
  have mid : (p.host.J x).mm (M x) = undo R p l x := by
    unfold backJac
    rw [← Mat.mm_assoc, Mat.mm_inv (v.host.det_J _ (v.same.1.symm ▸ hx)), Mat.one_mm]
  have ph (i) : StableAttractors.jac ξ x 0 i = defect R p l x i + if i = 0 then ratio R p l else 0 := by
    rw [defect, pd_phase _ e.1, jac_apply]
    simp [eq_comm]
  constructor
  · intro i hi
    have h0 := congrFun (congrFun e.2 0) i
    rw [Mat.mm, Fin.sum_univ_succ] at h0
    simp only [Pi.smul_apply, smul_eq_mul, ph, ite_eq_right hi, add_zero] at h0
    exact (eq_inv_mul_iff_mul_eq₀ pt.e_transv).mpr (eq_sub_iff_add_eq.mpr h0)
  · intro i
    have h0 := congrArg (fun y => y.mm (M x)) e.2
    have pair : (L x).mm (M x) = Mat.one 4 := by
      unfold rawJac; rw [Mat.mm_assoc, mid, inv]
    simp only [Mat.mm_assoc, pair, Mat.mm_one, Mat.smul_mm] at h0
    unfold tap
    rw [h0]
    have hn : δ x ≠ 0 := Real.exp_ne_zero _
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hn, Mat.mm,
      ph, add_mul, Finset.sum_add_distrib]
    simp [ite_mul]
  · intro i
    have id : (L x).tp.mm Light.form = (gram p x).mm (M x) -
        (p.host.J x).tp.mm ((mismatch R p l x).mm (undo R p l x)) := by
      simp only [gram, mismatch, rawJac, Mat.pull, Mat.tp_mm, Mat.sub_mm, Mat.mm_sub,
        Mat.mm_assoc, inv, mid, Mat.mm_one, sub_sub_cancel]
    rw [id, Pi.sub_apply, Pi.sub_apply, Mat.mm, Fin.sum_univ_succ]
    simp [gram_flat v hx]

/-! ## Estimates

Now use these exact identities on germs (focus points). -/

public lemma Aperture.gains (h : Aperture q R p l x)
    {f : ℋ (X 4 → Prop)} (good : ∀ z : ℋ (X 4), Wet q R p l z → Ev (f z)) :
    Ev (∀ᶠ z in 𝓝 x, f z) := by
  have he : Ev (∀ z ∈ p.dom, hit R p z → f z) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz =>
      Ev.imp_iff.mpr fun ht => good z ⟨⟨h.toSite, hz⟩, ht⟩
  evt [he, h.germ, h.germ_hit] with e g i
  exact (g.and i).mono fun z hz => e z hz.1 hz.2

namespace Aperture
variable (h : Aperture q R p l x)
include h

lemma square : Ev (∀ᶠ z in 𝓝 x, Square R p l z) :=
  h.gains fun _ v => v.square

lemma D_note : q.book.Ink 34 622 δ x (note p x) (δ x) := by
  have hs : q.book.Stroke 34 621 (fun z => (𝓈).κ * ξ z 3) x (note p x) 1 := by
    apply Ink.stroke
    have hk : K.g.Dom (𝓈).κ 1 := h.test.good.κ_bound.of_ordinary
    stain [h.note_raw] using [hk]
  intro t
  refine Gauge.Drift.exp (hs.shrink t (by dominance only [q.book.paid t 621])) ?_
  change K.g.Dom (δ x) _
  dominance only [q.book.paid t 622]

lemma D_size :
    Ev (0 < δ x) ∧ K.g.Dom (δ x) (p.d x) ∧ K.g.Dom (p.d x) (δ x) :=

  ⟨.all (Real.exp_pos _), h.depths⟩

lemma J_note : q.book.Ink 34 890 p.host.J x (note p x) (p.d x)⁻¹ :=
  (h.jac_full h.dom).cost (h.note_lo h.dom)

lemma L_note : q.book.Ink 34 891 L x (note p x) (p.d x)⁻¹ :=
  (h.coframe_note.mm h.J_note).mono (by dominance only)

lemma M_note : q.book.Ink 34 623 M x (note p x) ((p.d x)⁻¹^4) :=
  (((h.base _ h.dom).jacInv.cost (h.note_lo h.dom)).mm h.undo_note).mono (by dominance only)

lemma gram_note : q.book.Ink 34 892 (gram p) x (note p x) ((p.d x)⁻¹^2) :=
  (((h.base _ h.dom).g.cost (h.note_lo h.dom)).pull h.J_note).mono (by dominance only)

lemma defect_note (i) :
    q.book.Ink 34 620 (fun z => defect R p l z i) x (note p x) (b p x) :=
  h.stripes.pd i

lemma L_small {i} (hi : i ≠ 0) :
    q.book.Ink 34 893 (fun z => L z 0 i) x (note p x) (b p x * (p.d x)⁻¹^2) := by
  refine Ink.congr (f := fun z => (w 0 (ξ z))⁻¹ * (δ z * defect R p l z i -
    ∑ j : Fin 3, w j.succ (ξ z) * L z j.succ i)) ?_
    (h.square.mono fun e => e.mono fun _ g => g.skew i hi)
  have hs (j : Fin 3) := h.tap_small (Fin.succ_ne_zero j)
  stain [h.tap_inv, h.D_note, h.defect_note i, h.L_note, hs] using [h.dp, h.D_size]

lemma M_small {i} (hi : i ≠ 0) :
    q.book.Ink 34 625 (fun z => M z 0 i) x (note p x) (b p x * (p.d x)⁻¹^4) := by
  refine Ink.congr (f := fun z => (ratio R p l)⁻¹ * ((δ z)⁻¹ * w i (ξ z) -
    ∑ j, defect R p l z j * M z j i)) ?_ ?_
  · stain [h.D_note, h.tap_small hi, h.defect_note, h.M_note]
      using [h.dp, h.D_size, h.stripes.ratio]
  · have hn : Ev (ratio R p l ≠ 0) := by dominance only [h.stripes.ratio]
    evt [hn, h.square] with hn g
    exact g.mono fun z hz => (eq_inv_mul_iff_mul_eq₀ hn).mpr (hz.dual i)

lemma tilted
    (err : q.book.Ink 34 622 (mismatch R p l) x (note p x) (b p x))
    {i} (hi : i ≠ 0) :
    q.book.Ink 34 893 (fun z => (L z).tp.mm Light.form 1 i)
      x (note p x) (b p x * (p.d x)⁻¹^6) := by
  refine Ink.congr (f := fun z => gram p z 1 0 * M z 0 i -
    (p.host.J z).tp.mm ((mismatch R p l z).mm (undo R p l z)) 1 i) ?_
    (h.square.mono fun g => g.mono fun _ e => e.tilt i)
  stain [h.gram_note, h.M_small hi, h.J_note, err, h.undo_note] using [h.dp]

lemma L_tilt
    (err : q.book.Ink 34 622 (mismatch R p l) x (note p x) (b p x))
    {i} (hi : i ≠ 3) :
    q.book.Ink 34 893 (fun z => L z i 1) x (note p x) (b p x * (p.d x)⁻¹^6) := by
  by_cases hi0 : i = 0
  · subst i
    exact (h.L_small (by decide)).mono (by dominance only [h.dp])
  refine (h.tilted err hi0).congr (.all (Eventually.of_forall fun z => ?_))
  fin_cases i
  · contradiction
  · simp [Mat.mm, Light.form, Fin.sum_univ_four, Mat.tp]
  · simp [Mat.mm, Light.form, Fin.sum_univ_four, Mat.tp]
  · contradiction

/-- Alignment even for the matrix scaled by panel units, as used in
`Sheaf`. For tone request only near the carrier core. Frame mismatch
with the host is permitted at size b; it will in fact be negligible. -/
public lemma angles
    (err : q.book.Ink 34 622 (fun z => G p z - Light.form.pull (A z)) x (note p x) (b p x))
    (m : Mode) (near : m = .tone → Ev (b p x ≤ 3 * reach q p))
    (i j) (off : i = 0 ∧ j ≠ 0 ∨ i ≠ 3 ∧ j = 1) :
    q.book.Ink 34 900 (fun z => (A z).mm (Sheaf.jac p z) i j) x (note p x) (Sheaf.ang p x m) := by
  by_cases ht : K.g.Dom (1 : ℋ ℝ) (Sheaf.ang p x m)
  · have jj := (h.base _ h.dom).jac.cost (h.note_lo h.dom)
    stain [h.coframe_note, jj] using [ht]
  have small : q.book.Ink 34 893 (fun z => L z i j) x (note p x) (b p x * (p.d x)⁻¹^6) := by
    rcases off with ⟨rfl, hj⟩|⟨hi, rfl⟩
    · exact (h.L_small hj).mono (by dominance only [h.dp])
    · exact h.L_tilt err hi
  have jj := small.mul (((h.base _ h.dom).unit j).cost (h.note_lo h.dom))
  refine ((jj.pay ?_).tick (by decide)).congr ?_
  · have hu := h.unit_ok h.dom j
    change K.g.Dom _ (q.book.loss .sharp 894 * Sheaf.ang p x m)
    cases m with
    | side =>
      simp only [Sheaf.ang, span] at ht ⊢
      dominance +defeq only [ht, h.dp, h.b_pos x, q.book.paid .sharp 894, hu]
    | tone =>
      have hz := near rfl
      unfold reach at hz
      simp only [Sheaf.ang, span] at ht ⊢
      dominance +defeq only [ht, h.dp, h.b_pos x, h.ell, hz,
        q.book.growth .sharp (show 500 ≤ 894 by decide), hu]
  · apply Ev.all; intro _
    refine Eventually.of_forall fun z => ?_
    simp [Mat.mm, Sheaf.jac, rawJac, Frame.J, Finset.sum_mul, mul_assoc]

end Aperture

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
