module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureEstimateForMarkedLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HorizontalLocalOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.CIWidth

/-! # Recording a desk response in pressure coordinates

Chart transport, regular extension to stage, and rewriting the root
error at the new coordinates. All derivatives are taken in regular
domain interiors — in particular before restricting to the closed
working timeframe.
Here we exploit a consistency: if a quantity on the stage agrees
with the pullback of the corresponding desk quantity through
working times, then the same is true of their physical spatial
derivatives. We don't need to set up matching time collars, or
require either quantity to agree with a modeled value there.

The core root-error calculation does not even require stationarity:
it gives the credit

`C = m − B y + drift(div S)`

where y is displacement and drift is the physical cotangent
Duhamel operator. Stationarity (Cauchy invariants) will turn
`B y` into `drift(B v)`.

Key lemmas: `OK.record`, `Booth.Records.tilt_eq`,
`.root_error`, `.price`.

Also `photo` (emission and projection) and the **Booth**:
an abstract candidate on stage, with the regularity and support
we need. This lets us subtract particular solutions later.
In particular its `credit` is defined regularly *past* the working
times, and is small *on* the working times if the root error is.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open Analysis.AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-! ## Cotangent drift, displacement and stationarity identities -/

open Matrix

abbrev VF := FieldOn AsymptoticVector3
abbrev Sq := FieldOn AsymptoticMatrix3

def shiftRaw (g : Vie) (a : 𝓡) (v : VF) :=
  integrate a (fun q => (g.F q)⁻¹ *ᵥ v q)

/-- Physical displacement from the velocity. -/
def offset (g : Vie) (a : 𝓡) (v : VF) : VF :=
  fun q => g.F q *ᵥ shiftRaw g a v q

def driftRaw (g : Vie) (a : 𝓡) (f : VF) :=
  integrate a (fun q => (g.F q)ᵀ *ᵥ f q)

/-- T (Duhamel for cotangent dynamics). -/
def drift (g : Vie) (a : 𝓡) (f : VF) : VF :=
  fun q => ((g.F q)⁻¹)ᵀ *ᵥ driftRaw g a f q

section General
variable {g : Vie} {B : Board} {f : VF} {a t : 𝓡} {x : AsymptoticVector3}

lemma mul_vec_integral (hb : B.OK) (hf : RegularOn f B.dom) (ha : a ∈ B.U)
    (ht : t ∈ B.U) (hx : x ∈ B.Ω)
    {e : 𝓡 → AsymptoticVector3} {R : AsymptoticMatrix3} (he : ∀ s ∈ [[a, t]], e s = R *ᵥ f (s, x)) :
    intervalIntegral a t e = R *ᵥ integrate a f (t, x) := by
  rw [intervalIntegral_congr (fun s hs => he s hs)]
  exact intervalIntegral_const_mulVec ((reg_column hf hx).ni.mono (hb.interval.uIcc_subset ha ht)) R

lemma natural_matrix (hb : B.OK) (ha : a ∈ B.U) {M : Sq} (hm : RegularOn M B.dom) :
    Natural B a (fun (f : VF) p => M p *ᵥ f p) :=
  .pointwise hb ha (fun _ => mulVec_add _) (fun _ => mulVec_smul _)
    ((hm.comp RegularOn.id.fst mapsTo_fst_prod).mulVec RegularOn.id.snd)

lemma natural_offset (hb : B.OK) (hg : g.OK B) (ha : a ∈ B.U) :
    Natural B a (offset g a) :=
  (natural_matrix hb ha hg.regF).comp ((natural_integrate hb ha).comp
    (natural_matrix hb ha hg.reg_inverse))

lemma natural_drift (hb : B.OK) (hg : g.OK B) (ha : a ∈ B.U) :
    Natural B a (drift g a) :=
  (natural_matrix hb ha hg.reg_inverse.transpose).comp ((natural_integrate hb ha).comp
    (natural_matrix hb ha hg.regF.transpose))

end General

/-- Momentum ignoring errors, as a function of velocity and stress. -/
def target (g : Vie) (a) (v) (S : Sq) :=
  drift g a (Vie.eddy g v - g.div S)

namespace Transport
variable {B : Board} {g : Vie} {a t : 𝓡} {v f : VF} {x : AsymptoticVector3}
variable (hb : B.OK) (hg : g.OK B)
include hb hg

variable {p : Event}

omit hb in
lemma unit (hp : p ∈ B.dom) : IsUnit (g.F p).det :=
  isUnit_iff_ne_zero.mpr (hg.spot _ hp).det.ne'

lemma frame (hp : p ∈ B.dom) : HasRegularDerivAlongAt p (1, 0) g.F (g.A p * g.F p) :=
  (hb.dot_at hg.regF hp).of_eq (hg.slope _ hp)

lemma frameInv (hp : p ∈ B.dom) :
    HasRegularDerivAlongAt p (1, 0) (fun p => (g.F p)⁻¹) (-((g.F p)⁻¹ * g.A p)) := by
  have h := (frame hb hg hp).matInv (unit hg hp).ne_zero
  rwa [mul_assoc, mul_assoc, mul_nonsing_inv _ (unit hg hp), mul_one] at h

lemma displacement (ha : a ∈ B.U) (hv : RegularOn v B.dom) (hp : p ∈ B.dom) :
    HasRegularDerivAlongAt p (1, 0) (offset g a v) (g.A p *ᵥ offset g a v p + v p) := by
  have hs : HasRegularDerivAlongAt p (1, 0) (shiftRaw g a v) ((g.F p)⁻¹ *ᵥ v p) :=
    D_integrate hb (hg.reg_inverse.mulVec hv) ha hp
  have h := (frame hb hg hp).mulVec hs
  rw [← mulVec_mulVec, mulVec_mulVec _ (g.F p) _, mul_nonsing_inv _ (unit hg hp), one_mulVec] at h
  exact h

lemma force (ha : a ∈ B.U) (hf : RegularOn f B.dom) (hp : p ∈ B.dom) :
    HasRegularDerivAlongAt p (1, 0) (drift g a f) (f p - (g.A p)ᵀ *ᵥ drift g a f p) := by
  have hs : HasRegularDerivAlongAt p (1, 0) (driftRaw g a f) ((g.F p)ᵀ *ᵥ f p) :=
    D_integrate hb (hg.regF.transpose.mulVec hf) ha hp
  have h := (frameInv hb hg hp).transpose.mulVec hs
  rw [transpose_neg, neg_mulVec, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ (unit hg hp),
    transpose_one, one_mulVec, transpose_mul, ← mulVec_mulVec, neg_add_eq_sub] at h
  exact h

omit hb hg in
lemma drift_start : drift g a f (a, x) = 0 := by
  simp [drift, driftRaw, integrate, interval]

omit hb hg in
lemma offset_start : offset g a v (a, x) = 0 := by
  simp [offset, shiftRaw, integrate, interval]

/-- Drift with nonzero starting value, valid at one label. -/
lemma cotangent (ha : a ∈ B.U) (ht : t ∈ B.U) (hx : x ∈ B.Ω)
    {z : VF} (hz : RegularOn z B.dom)
    (he : ∀ s ∈ [[a, t]], dot z (s, x) = f (s, x) - (g.A (s, x))ᵀ *ᵥ z (s, x)) :
    z (t, x) = drift g a f (t, x) +
      ((g.F (t, x))⁻¹)ᵀ *ᵥ ((g.F (a, x))ᵀ *ᵥ z (a, x)) := by
  have hc : driftRaw g a f (t, x) =
      (g.F (t, x))ᵀ *ᵥ z (t, x) - (g.F (a, x))ᵀ *ᵥ z (a, x) := by
    refine interval_eq_sub (f := fun p => (g.F p)ᵀ *ᵥ f p) hb
      (hg.regF.transpose.mulVec hz) ha ht hx (fun s hs => ?_)
    have hp : (s, x) ∈ B.dom := ⟨hb.interval.uIcc_subset ha ht hs, hx⟩
    rw [dot, ((frame hb hg hp).transpose.mulVec ((hb.dot_at hz hp).of_eq (he s hs))).eqn,
      transpose_mul, ← mulVec_mulVec, mulVec_sub, add_sub_cancel]
  rw [drift, hc, mulVec_sub, sub_add_cancel, mulVec_mulVec, ← transpose_mul,
    mul_nonsing_inv _ (unit hg ⟨ht, hx⟩), transpose_one, one_mulVec]

lemma zero_data (ha : a ∈ B.U) (ht : t ∈ B.U) (hx : x ∈ B.Ω)
    {z : VF} (hz : RegularOn z B.dom) (hzero : z (a, x) = 0)
    (he : ∀ s ∈ [[a, t]], dot z (s, x) = f (s, x) - (g.A (s, x))ᵀ *ᵥ z (s, x)) :
    z (t, x) = drift g a f (t, x) := by
  simpa [hzero] using cotangent hb hg ha ht hx hz he

/-- Cotangent drift of the velocity term is exactly B times
displacement, by Cauchy. -/
lemma spin (ha : a ∈ B.U) (hp : p ∈ B.dom) (hv : RegularOn v B.dom) :
    g.B p *ᵥ offset g a v p = drift g a (Vie.eddy g v) p := by
  obtain ⟨t, x⟩ := p
  refine zero_data hb hg ha hp.1 hp.2
    (hg.regB.mulVec ((natural_offset hb hg ha).reg hv)) ?_ (fun s hs => ?_)
  · rw [offset_start, mulVec_zero]
  have hq : (s, x) ∈ B.dom := ⟨hb.interval.uIcc_subset ha hp.1 hs, hp.2⟩
  rw [dot, (((hb.dot_at hg.regB hq).of_eq (hg.cauchy _ hq)).mulVec
    (displacement hb hg ha hv hq)).eqn, Vie.eddy, neg_mulVec, add_mulVec, mulVec_add]
  simp only [mulVec_mulVec]
  abel

end Transport

/-! ## Recording the response -/

namespace Collar
variable (r : Watch) {b : ℝ} {t : 𝓡}

lemma nhds (ht : t ∈ r.span) : r.sea b ∈ 𝓝 t :=
  (r.isOpen_sea b).mem_nhds (r.span_subset_sea b ht)

lemma clip (b) (hab : r.start ≤ r.stop) :
    ∃ f : 𝓡 → 𝓡, Regular f ∧ (∀ t, f t ∈ r.sea b) ∧ EqOn f id r.span := by
  obtain ⟨u, hu, h₁⟩ : (r.sea b ∩ Iio r.start).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (nhds r ⟨le_rfl, hab⟩)) self_mem_nhdsWithin)
  obtain ⟨v, hv, h₂⟩ : (r.sea b ∩ Ioi r.stop).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (nhds r ⟨hab, le_rfl⟩)) self_mem_nhdsWithin)
  rw [mem_Iio] at h₁
  rw [mem_Ioi] at h₂
  exact ⟨_, cclip.reg u r.start r.stop v, fun t =>
    (r.ordConnected_sea b).out hu hv (cclip.mem h₁ h₂ (h₁.le.trans (hab.trans h₂.le)) t),
    fun _ ht => cclip.fix h₁ h₂ ht⟩

end Collar

section
variable [Params]

namespace OK
variable {d : Stage} (l : OK d) {t : 𝓡}
include l

lemma forward : d.desk.start ≤ d.desk.stop :=
  l.launch.le.trans (d.low.order.trans l.curtain)

lemma enter : d.desk.start ∈ d.all := ⟨le_rfl, l.forward⟩

lemma useLow : d.low.span ⊆ d.early := Icc_subset_Icc_left l.launch.le
lemma useEarly : d.early ⊆ d.all := Icc_subset_Icc_right l.curtain
lemma useLate : d.late ⊆ d.all := Icc_subset_Icc_left l.launch.le

lemma regArea {b} (ht : t ∈ d.all) {x} (hx : x ∈ d.desk.W) :
    d.desk.area b ∈ 𝓝 (t, x) :=
  prod_mem_nhds (Collar.nhds _ ht) (l.chart.openW.mem_nhds hx)

lemma spatial {x} (hx : x ∈ d.Ω) (t b) :
    PositiveOrderJetBound Stage.mixed (fun y => (t, d.hat y)) x (dirs b vert) := by
  have h := l.chart.map.regAt (l.board.openΩ.isOpen.mem_nhds hx)
  refine ⟨(RegularAt.const t).prod h, fun vs hv hn => ?_⟩
  rw [(RegularAt.const t).cdr.cds_prod h.cdr, cds_const _ hn]
  exact ⟨by simpa using (Real.exp_pos (-b)).le, (l.chart.rate x hx vs hn hv).2⟩

end OK

/-! A recording, using regular extensions through the stage collar. -/

abbrev RateBox (d : Stage) := (Drum.space d.all Stage.mixed ∅ 0).box d.b

/-- A response candidate on stage coordinates. We will also
use it to describe particular solutions and differences. -/
structure Booth (d : Stage) where
  m : FieldOn AsymptoticVector3
  v : FieldOn AsymptoticVector3
  S : FieldOn AsymptoticMatrix3
  ms : ∃ M, Tab (RateBox d) m M
  vs : ∃ M, Tab (RateBox d) v M
  ss : ∃ M, Tab (RateBox d) S M
  holds : d.b.Holds d.v.W m

variable {d : Stage} {u : Root} {b : ℝ} {law : StressLaw} {p : Post}

structure Booth.Records (w : Booth d) (u : Root) : Prop where
  m : EqOn w.m (d.pull u.m) (d.b.slab d.all)
  v : EqOn w.v (d.pull u.v) (d.b.slab d.all)
  S : EqOn w.S (d.pull u.S) (d.b.slab d.all)

private lemma OK.rateOf {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    (l : OK d) {q : FieldOn E} (h : d.desk.Speed b q)
    {f : 𝓡 → 𝓡} (hf : Regular f) (hy : ∀ t, f t ∈ d.desk.sea b) :
    ∃ M, Tab (RateBox d) (fun x => q (f x.1, d.hat x.2)) M := by
  have hm t x hx : (f t, d.hat x) ∈ d.desk.area b := ⟨hy t, l.chart.hat.mapsTo hx⟩
  have hs : RegularOn (fun x : Event => q (f x.1, d.hat x.2)) d.b.dom := h.reg.comp
    ((hf.comp RegularOn.id.fst (mapsTo_univ ..)).prod
      (l.chart.map.comp RegularOn.id.snd (fun _ hx => hx.2))) (fun _ hx => hm _ _ hx.2)
  obtain ⟨M, hM⟩ := h.jet
  refine ⟨0 ⊔ M, Tab.of_slice l.board hs le_sup_left (fun _ _ => rfl) (fun t _ ht =>
    Tab.of_cjet rfl (reg_slice (b := d.b) hs ht) le_sup_left (fun x hx _ =>
      ((hM _ (hm t x hx)).comp (f := fun y => (f t, d.hat y))
        (x := x) (l.spatial hx _ b)).mono le_sup_right))⟩

lemma OK.record (l : OK d) (h : Response d.desk b d.Y law p u) :
    ∃ w : Booth d, w.Records u := by
  obtain ⟨f, hf, hy, he⟩ := Collar.clip _ b l.forward
  refine ⟨⟨_, _, _, l.rateOf h.m hf hy, l.rateOf h.v hf hy, l.rateOf h.S hf hy,
    fun t _ x hx hn => ?_⟩, ?_⟩
  · exact l.chart.preimage ⟨hx, by
      by_contra hg
      exact hn (h.m_core _ ⟨hy t, l.chart.hat.mapsTo hx⟩ hg)⟩
  · constructor <;> intro x hx <;> simp [Stage.pull, he hx.1]

/-! ### The two frames -/

attribute [scoped trop_rule] norm_mulVec_le Matrix.norm_transpose norm_matMul_le norm_adjugate_le

def hatGrad (d : Stage) := jacobianWithin univ d.hat

/-- Desk frame at the corresponding label. -/
def old (d : Stage) := d.pull (MovingDomain.frame d.Y)

namespace OK
variable (l : OK d) {x : AsymptoticVector3} {t : 𝓡}
include l

lemma regHat (hx : x ∈ d.Ω) : RegularAt d.hat x :=
  l.chart.map.regAt (l.board.openΩ.isOpen.mem_nhds hx)

lemma regY (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) : RegularAt d.Y (t, d.hat x) :=
  l.chart.reg.regAt ((l.board.openU.isOpen.prod l.chart.openW).mem_nhds
    ⟨ht, l.chart.hat.mapsTo hx⟩)

lemma scene (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    (d.g.shot t).Y =ᶠ[𝓝 x] slice d.Y t ∘ d.hat :=
  eventually_of_mem (l.board.openΩ.isOpen.mem_nhds hx)
    (fun y hy => l.chart.agree (show (t, y) ∈ d.b.dom from ⟨ht, hy⟩))

lemma old_det (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    (old d (t, x)).det = 1 := l.chart.unit _ ⟨ht, l.chart.hat.mapsTo hx⟩

lemma frames (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    d.g.F (t, x) = old d (t, x) * hatGrad d x := by
  rw [← l.vie.frameY ⟨ht, hx⟩]
  have he : d.g.Y =ᶠ[𝓝 (t, x)] d.pull d.Y :=
    l.chart.agree.eventuallyEq_of_mem (l.board.isOpen.mem_nhds ⟨ht, hx⟩)
  rw [MovingDomain.frame_congr he]
  exact MovingDomain.frame_comp (p := (t, x)) (Z := d.Y)
    (Y := fun y => d.hat y.2) (l.regY ht hx) ((l.regHat hx).comp RegularAt.id.snd)

lemma hat_plain (hx : x ∈ d.Ω) : (hatGrad d x).det ≠ 0 := by
  have ht := l.span l.enter
  have h : 0 < (d.g.F (_, x)).det := (l.vie.spot _ ⟨ht, hx⟩).det
  rw [l.frames ht hx, det_mul, l.old_det ht hx, one_mul] at h
  exact h.ne'

lemma old_eq (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    old d (t, x) = d.g.F (t, x) * (hatGrad d x)⁻¹ := by
  rw [l.frames ht hx, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (l.hat_plain hx)),
    mul_one]

lemma old_inv (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    (old d (t, x))⁻¹ = hatGrad d x * (d.g.F (t, x))⁻¹ := by
  rw [l.old_eq ht hx, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (l.hat_plain hx))]

lemma strain (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    dot (MovingDomain.frame d.Y) (t, d.hat x) = d.g.A (t, x) * old d (t, x) := by
  let C := (hatGrad d x)⁻¹
  have he : (fun s => MovingDomain.frame d.Y (s, d.hat x)) =ᶠ[𝓝 t] fun s => d.g.F (s, x) * C :=
    eventually_of_mem (l.board.openU.isOpen.mem_nhds ht) (fun _ hs => l.old_eq hs hx)
  have hf := l.vie.regF.regAt (l.board.isOpen.mem_nhds (show (t, x) ∈ _ from ⟨ht, hx⟩))
  rw [dot, ← (l.regY ht hx).frame.dirDerivWithin_left, MovingDomain.dirDerivWithin_congr he,
    (hf.comp (f := fun s => (s, x))
      (RegularAt.id.prod (RegularAt.const x))).cdr.dirDerivWithin_matMul (RegularAt.const C).cdr,
    hf.dirDerivWithin_left, ← dot, l.vie.slope _ ⟨ht, hx⟩,
      dirDerivWithin_const, mul_zero, add_zero, mul_assoc,
    l.old_eq ht hx]

lemma spin_eq (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    spin d.Y (t, d.hat x) =
      -((old d (t, x))ᵀ * d.g.B (t, x) * old d (t, x)) := by
  unfold spin
  rw [← dot, l.strain ht hx]
  change (old d (t, x))ᵀ * _ - _ * old d (t, x) = _
  rw [transpose_mul, ← mul_assoc, show d.g.B (t, x) = (d.g.A (t, x))ᵀ - d.g.A (t, x) from rfl,
    mul_sub, sub_mul, neg_sub]

end OK

omit [Params] in
lemma reg_of_pull {S : Set AsymptoticVector3}
    {χ : AsymptoticVector3 → AsymptoticVector3} (h : IsChange S χ)
    {f g : AsymptoticVector3 → AsymptoticVector3} (hf : RegularOn f S) (he : EqOn f (g ∘ χ) S)
    {x} (hx : x ∈ S) : RegularAt g (χ x) := by
  refine RegularOn.regAt ((hf.comp h.regularOn_invFunOn ?_).congr ?_)
    (h.opImage.isOpen.mem_nhds (mem_image_of_mem χ hx))
  · rintro _ ⟨y, hy, rfl⟩
    rwa [h.inj.leftInvOn_invFunOn hy]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [h.inj.leftInvOn_invFunOn hy, he hy]; rfl

/-! ### Transport of errors -/

lemma OK.natural_drift (l : OK d) :
    Natural d.b d.desk.start (drift d.g d.desk.start) :=
  Stage.natural_drift l.board l.vie (l.span l.enter)

lemma OK.natural_offset (l : OK d) :
    Natural d.b d.desk.start (offset d.g d.desk.start) :=
  Stage.natural_offset l.board l.vie (l.span l.enter)

namespace Booth
variable (w : Booth d)

lemma mr : RegularOn w.m d.b.dom := w.ms.choose_spec.reg
lemma vr : RegularOn w.v d.b.dom := w.vs.choose_spec.reg
lemma sr : RegularOn w.S d.b.dom := w.ss.choose_spec.reg

/-- Physical displacement. -/
def y := offset d.g d.desk.start w.v

/-- Its physical Jacobian. -/
def M := d.g.jac w.y

/-- Physical momentum minus its target, see `credit_eq`. -/
def credit (p : Event) :=
  w.m p - (d.g.B p *ᵥ w.y p - drift d.g d.desk.start (d.g.div w.S) p)

variable (l : OK d) {t : 𝓡} {x : AsymptoticVector3}
include l

lemma yr : RegularOn w.y d.b.dom := l.natural_offset.reg w.vr

lemma srDiv : RegularOn (d.g.div w.S) d.b.dom :=
  (l.vie.div l.board).reg w.sr

lemma credit_eq {p} (hp : p ∈ d.b.dom) :
    w.credit p = w.m p - target d.g d.desk.start w.v w.S p := by
  rw [Booth.credit, Booth.y, target, l.natural_drift.sub (l.vie.reg_eddy w.vr) (w.srDiv l) hp,
    Pi.sub_apply, Transport.spin l.board l.vie (l.span l.enter) hp w.vr]

namespace Records
variable {w} (h : w.Records u)
include h

lemma shift_eq (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    shift d.desk d.Y u.v (t, d.hat x) =
      hatGrad d x *ᵥ shiftRaw d.g d.desk.start w.v (t, x) :=
  mul_vec_integral l.board (l.vie.reg_inverse.mulVec w.vr)
    (l.span l.enter) (l.span ht) hx (fun s hs => by
      have hs' : s ∈ d.all := ordConnected_Icc.uIcc_subset l.enter ht hs
      change (old d (s, x))⁻¹ *ᵥ _ = _ *ᵥ (_ *ᵥ w.v (s, x))
      rw [l.old_inv (l.span hs') hx,
        mulVec_mulVec, h.v ⟨hs', hx⟩]; rfl)

lemma run (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    old d (t, x) *ᵥ shift d.desk d.Y u.v (t, d.hat x) = w.y (t, x) := by
  rw [h.shift_eq l ht hx, mulVec_mulVec, ← l.frames (l.span ht) hx]; rfl

lemma tilt_eq : EqOn w.M (d.pull (tilt d.desk d.Y u.v)) (d.b.slab d.all) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let v (p : Event) := MovingDomain.frame d.Y p *ᵥ shift d.desk d.Y u.v p
  have he : EqOn (slice w.y t) (slice v t ∘ d.hat) d.Ω := fun _ hx => (h.run l ht hx).symm
  have ht' := l.span ht
  have hc : IsChange d.Ω d.hat :=
    ⟨l.board.openΩ, l.chart.map, l.chart.hat.injOn, fun _ hx => l.hat_plain hx⟩
  change (d.g.shot t).jac (slice w.y t) x =
    MovingDomain.jacAt (slice d.Y t) (slice v t) (d.hat x)
  rw [← (l.vie.shot ht').jacAt hx, MovingDomain.jacAt_congr (l.scene ht' hx)
    (he.eventuallyEq_of_mem (l.board.openΩ.isOpen.mem_nhds hx))]
  exact MovingDomain.jacAt_comp (l.regHat hx) (l.hat_plain hx)
    (l.regY ht' hx).freeze (reg_of_pull hc (reg_slice (b := d.b) (w.yr l) ht') he hx)

lemma force_eq (hr : RegularOn u.S (d.desk.area b))
    (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    force d.Y u.S (t, d.hat x) = (old d (t, x))ᵀ *ᵥ d.g.div w.S (t, x) := by
  have hs := hr.regAt (l.regArea ht (l.chart.hat.mapsTo hx))
  have ht' := l.span ht
  rw [force,
    ← l.vie.sdivY l.board ⟨ht', hx⟩ (w.sr.regAt (l.board.isOpen.mem_nhds ⟨ht', hx⟩))]
  apply congrArg
  have he : EqOn (slice w.S t) (slice u.S t ∘ d.hat) d.Ω := fun _ hx => h.S ⟨ht, hx⟩
  exact ((MovingDomain.sdivAt_congr (l.scene ht' hx)
    (he.eventuallyEq_of_mem (l.board.openΩ.isOpen.mem_nhds hx))).trans
      (MovingDomain.sdivAt_comp (l.regHat hx) (l.hat_plain hx) (l.regY ht' hx).freeze hs.freeze)).symm

lemma int_force (hr : RegularOn u.S (d.desk.area b))
    (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    intervalIntegral d.desk.start t (fun s => force d.Y u.S (s, d.hat x)) =
      (old d (t, x))ᵀ *ᵥ drift d.g d.desk.start (d.g.div w.S) (t, x) := by
  rw [drift, mulVec_mulVec, ← transpose_mul, l.old_eq (l.span ht) hx, ← mul_assoc,
    nonsing_inv_mul (d.g.F (t, x))
      (isUnit_iff_ne_zero.mpr (l.vie.spot (t, x) ⟨l.span ht, hx⟩).det.ne'), one_mul]
  refine mul_vec_integral l.board (l.vie.regF.transpose.mulVec (w.srDiv l))
    (l.span l.enter) (l.span ht) hx (fun s hs => ?_)
  have hs' : s ∈ d.all := ordConnected_Icc.uIcc_subset l.enter ht hs
  rw [h.force_eq l hr hs' hx, l.old_eq (l.span hs') hx, transpose_mul, mulVec_mulVec]

lemma root_error (hr : Response d.desk b d.Y law p u)
    (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    u.error d.desk d.Y (t, d.hat x) = (old d (t, x))ᵀ *ᵥ w.credit (t, x) := by
  rw [Root.error, l.spin_eq (l.span ht) hx, neg_mulVec, ← mulVec_mulVec, h.run l ht hx,
    ← mulVec_mulVec, h.int_force l hr.S.reg ht hx, credit, h.m ⟨ht, hx⟩, sub_sub_eq_add_sub,
    mulVec_sub, mulVec_add, ← sub_eq_add_neg, sub_add_eq_add_sub]
  rfl

lemma price [HarmonicTransfer.FarApart] (hr : Response d.desk b d.Y law p u) {e}
    (he : d.Pays u e) (ht : t ∈ d.all) (hx : x ∈ d.Ω) :
    ‖w.credit (t, x)‖ ≤ cost 812.45 * e := by
  have hm : (t, d.hat x) ∈ d.desk.zone := ⟨ht, l.chart.hat.mapsTo hx⟩
  have hf : ‖old d (t, x)‖ ≤ _ := l.chart.small _ hm
  have hq : w.credit (t, x) =
      (old d (t, x)).adjugateᵀ *ᵥ u.error d.desk d.Y (t, d.hat x) := by
    rw [h.root_error l hr ht hx, mulVec_mulVec, ← transpose_mul, mul_adjugate,
      l.old_det (l.span ht) hx, one_smul, transpose_one, one_mulVec]
  rw [hq]
  trop [hf, he.2 _ hm]

end Records
end Booth
end

/-! ## Reading and subtracting candidates

* `photo`: chart emission and projection information for
  an arbitrary response.
* The **input** v − Leray(m) of a candidate. This is defined regularly
  on the whole board (not just working times). We call a candidate
  flat if the input is slice-wise harmonic on working times.
* Subtraction in this category.
-/

section

/-! Some spatial derivative helpers. -/

lemma jac_germ {g : Vie} {p} {f k : VF}
    (he : slice f p.1 =ᶠ[𝓝 p.2] slice k p.1) :
    g.jac f p = g.jac k p :=
  congrArg (· * _) (jacobianWithin_congr he)

lemma jac_sub {g : Vie} {p} {f k : VF}
    (hf : RegularAt f p) (hk : RegularAt k p) :
    g.jac (f - k) p = g.jac f p - g.jac k p :=
  (congrArg (· * _) (jacobianWithin_sub hf.freeze.diff hk.freeze.diff)).trans (sub_mul ..)

lemma skew_sub (A B : AsymptoticMatrix3) :
    skew (A - B) = skew A - skew B := by
  unfold skew
  rw [transpose_sub, sub_sub_sub_comm, smul_sub]

lemma div_zero {b : Board} {g : Vie} {p} {S : Sq}
    (hb : b.OK) (hg : g.OK b) (hp : p ∈ b.dom)
    (hz : slice S p.1 =ᶠ[𝓝 p.2] fun _ => 0) :
    g.div S p = 0 :=
  (Shot.div_congr _ hz).trans ((hg.shot hp.1).div_const hb.openΩ hp.2 0)

variable [Params] {d : Stage}

namespace Booth
variable (w z : Booth d)

def leray : VF := d.g.leray d.Ω w.m

/-- The input: velocity not due to our projected momentum (`incident`). -/
def input := w.v - w.leray

lemma velocity : w.v = w.input + w.leray := (sub_add_cancel _ _).symm

def Flat : Prop :=
  ∀ p ∈ d.b.slab d.all, STF (d.g.jac w.input p)

instance : Sub (Booth d) where
  sub w z :=
    ⟨w.m - z.m, w.v - z.v, w.S - z.S,
     ⟨_, w.ms.choose_spec.sub z.ms.choose_spec⟩,
     ⟨_, w.vs.choose_spec.sub z.vs.choose_spec⟩,
     ⟨_, w.ss.choose_spec.sub z.ss.choose_spec⟩,
     w.holds.sub z.holds⟩

lemma m_sub : (w - z).m = w.m - z.m := rfl
lemma v_sub : (w - z).v = w.v - z.v := rfl
lemma S_sub : (w - z).S = w.S - z.S := rfl

variable (l : OK d) {t : 𝓡} {p : Event}
include l

lemma payload : d.b.Payload w.m :=
  ⟨w.mr, _, l.venue.outer, l.venue.workspace, w.holds⟩

lemma source (ht : t ∈ d.b.U) : Source d.Ω (slice w.m t) :=
  (w.payload l).source ht

lemma y_sub (hp : p ∈ d.b.dom) : (w - z).y p = w.y p - z.y p :=
  l.natural_offset.sub w.vr z.vr hp

lemma M_sub (hp : p ∈ d.b.dom) : (w - z).M p = w.M p - z.M p := by
  have n := l.board.isOpen.mem_nhds hp
  refine Eq.trans (jac_germ ?_) (jac_sub ((w.yr l).regAt n) ((z.yr l).regAt n))
  exact eventually_of_mem (l.board.openΩ.isOpen.mem_nhds hp.2)
    (fun x hx => w.y_sub z l ⟨hp.1, hx⟩)

lemma credit_sub (hp : p ∈ d.b.dom) :
    (w - z).credit p = w.credit p - z.credit p := by
  unfold credit
  have e :
      drift d.g d.desk.start (d.g.div (w - z).S) p =
      drift d.g d.desk.start (d.g.div w.S) p - drift d.g d.desk.start (d.g.div z.S) p := by
    refine Eq.trans (l.natural_drift.congr ?_ hp)
      (l.natural_drift.sub (w.srDiv l) (z.srDiv l) hp)
    exact (l.vie.div l.board).sub w.sr z.sr
  rw [m_sub, Pi.sub_apply, w.y_sub z l hp, mulVec_sub, e]
  abel

variable [Projection]

lemma leray_reg : RegularOn w.leray d.b.dom :=
  (l.vie.leray_vie l.board).reg (w.payload l)

lemma input_reg : RegularOn w.input d.b.dom := w.vr.sub (w.leray_reg l)

lemma input_sub (hp : p ∈ d.b.dom) :
    (w - z).input p = w.input p - z.input p := by
  simp only [input, leray, v_sub, m_sub, Pi.sub_apply,
    (l.vie.leray_vie l.board).sub (w.payload l) (z.payload l) hp]
  abel

variable {w z}

lemma Flat.sub (h : w.Flat) (k : z.Flat) : (w - z).Flat := by
  intro p hp
  have ht := l.span hp.1
  have n := l.board.isOpen.mem_nhds (show p ∈ _ from ⟨ht, hp.2⟩)
  have e : slice (w - z).input p.1 =ᶠ[𝓝 p.2] slice (w.input - z.input) p.1 :=
    eventually_of_mem (l.board.openΩ.isOpen.mem_nhds hp.2)
      (fun _ hx => w.input_sub z l ⟨ht, hx⟩)
  rw [jac_germ e, jac_sub ((w.input_reg l).regAt n) ((z.input_reg l).regAt n)]
  exact ⟨by rw [transpose_sub, (h _ hp).1, (k _ hp).1],
    by rw [trace_sub, (h _ hp).2, (k _ hp).2, sub_self]⟩

lemma Flat.jac [NearlyInternal.ColKernelTheory] (h : w.Flat) (hp : p ∈ d.b.slab d.all) :
    (d.g.jac w.v p).trace = 0 ∧ skew (d.g.jac w.v p) = skew (d.g.jac w.m p) := by
  have ht := l.span hp.1
  have a : (d.g.jac w.leray p).trace = 0 ∧
      skew (d.g.jac w.leray p) = skew (d.g.jac w.m p) := by
    have e : slice w.leray p.1 = (d.g.shot p.1).leray d.b.Ω (slice w.m p.1) := rfl
    unfold Vie.jac
    rw [e]
    exact (l.vie.shot ht).leray_jac l.board.openΩ (w.source l ht) hp.2
  have b : (d.g.jac (w.v - w.leray) p).trace = 0 ∧
      skew (d.g.jac (w.v - w.leray) p) = 0 :=
    ⟨(h _ hp).2, by change skew (d.g.jac w.input p) = _; simp [skew, (h _ hp).1]⟩
  have n := l.board.isOpen.mem_nhds (show p ∈ _ from ⟨ht, hp.2⟩)
  rw [jac_sub (w.vr.regAt n) ((w.leray_reg l).regAt n), trace_sub, skew_sub,
    a.1, a.2, sub_zero, sub_eq_zero] at b
  exact b

end Booth

/-! ## Photographs: projection identification -/

variable {t : 𝓡} {p : Event} {u : Root} {b : ℝ} {law : StressLaw} {Q : Post}

namespace OK
variable (l : OK d)
include l

lemma image (ht : t ∈ d.b.U) :
    slice d.Y t '' d.desk.W = (d.g.shot t).Y '' d.Ω := by
  rw [← l.chart.hat.image_eq, ← image_comp]
  exact EqOn.image_eq (fun _ hx => (l.scene ht hx).eq_of_nhds.symm)

lemma desk_inj (ht : t ∈ d.b.U) : InjOn (slice d.Y t) d.desk.W := by
  intro x hx y hy h
  obtain ⟨a, ha, rfl⟩ := l.chart.hat.surjOn hx
  obtain ⟨b, hb, rfl⟩ := l.chart.hat.surjOn hy
  exact congrArg _ (l.vie.inj _ ht ha hb
    ((l.scene ht ha).eq_of_nhds.trans (h.trans (l.scene ht hb).eq_of_nhds.symm)))

lemma send_eq (u : Root) (ht : t ∈ d.b.U) :
    send d.desk.W (slice d.Y t) (slice u.m t) =
      (d.g.shot t).output d.Ω (slice (d.pull u.m) t) := by
  refine congrArg NearlyInternal.cLeray ?_
  refine (((l.vie.shot ht).toIsChange l.board.openΩ).put_unique ?_ ?_).symm
  · intro x hx
    have hx' := l.chart.hat.mapsTo hx
    rw [show (d.g.shot t).Y x = slice d.Y t (d.hat x) from l.chart.agree ⟨ht, hx⟩,
      MovingDomain.put, chartPush, indicator_of_mem (mem_image_of_mem (slice d.Y t) hx'),
      Function.comp_apply, (l.desk_inj ht).leftInvOn_invFunOn hx']
    rfl
  · rw [← l.image ht]
    exact fun _ => MovingDomain.put_off

end OK

namespace Booth.Records
variable (l : OK d) {w : Booth d} (h : w.Records u)

include h

lemma taken (ht : t ∈ d.all) :
    EqOn (slice w.m t) (slice (d.pull u.m) t) d.Ω :=
  fun _ hx => h.m ⟨ht, hx⟩

include l

lemma photo [NearlyInternal.ColKernelTheory] (ht : t ∈ d.all) : d.Photo u t := by
  have ht' := l.span ht
  have hs := (w.source l ht').congr (h.taken ht).symm
  refine ⟨hs.reg, (w.holds _ ht').congr (h.taken ht).symm, l.image ht',
    l.send_eq u ht', fun M hm he => ?_⟩
  rw [l.send_eq u ht']
  exact (l.vie.shot ht').out_norm l.board.openΩ hs (fun _ hx => he _ (l.chart.hat.mapsTo hx)) hm

lemma input (hr : Response d.desk b d.Y law Q u) :
    EqOn w.input (d.incident Q) (d.b.slab d.all) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht' := l.span ht
  have e := hr.note.velocity t ht _ (l.chart.hat.mapsTo hx)
  rw [show d.Y (t, d.hat x) = d.g.Y (t, x) from (l.chart.agree ⟨ht', hx⟩).symm] at e
  change _ = _ + send _ (slice d.Y t) (slice u.m t) _ at e
  rw [l.send_eq u ht', Shot.output,
    (l.vie.shot ht').push_congr l.board.openΩ (h.taken ht).symm] at e
  rw [Booth.input, Pi.sub_apply, h.v ⟨ht, hx⟩, sub_eq_iff_eq_add]
  exact e

lemma flat [Projection] (hr : Response d.desk b d.Y law Q u) (hq : d.Compatible Q) :
    w.Flat := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht' := l.span ht
  have hc := (l.vie.shot ht').toIsChange l.board.openΩ
  have e : EqOn (slice w.input t) (slice Q.inc t ∘ (d.g.shot t).Y) d.Ω :=
    fun _ hy => h.input l hr ⟨ht, hy⟩
  rw [Vie.jac, ← (l.vie.shot ht').jacAt hx, MovingDomain.jacAt_congr EventuallyEq.rfl
    (e.eventuallyEq_of_mem (hc.isOpen.mem_nhds hx)),
    hc.jacAt_comp hx (reg_of_pull hc (reg_slice (w.input_reg l) ht') e hx)]
  obtain ⟨hd, hk⟩ := hq (t, x) ⟨ht, hx⟩
  change STF (jacobianWithin univ (slice Q.inc t) (d.g.Y (t, x)))
  exact ⟨(axial_eq_zero _).mp (by rw [← ccurl_eq_axial, hk]), (trace_jacobianWithin ..).trans hd⟩

end Booth.Records

lemma photo [NearlyInternal.ColKernelTheory]
    (l : d.OK) (hr : Response d.desk b d.Y law Q u)
    (ht : t ∈ d.all) : d.Photo u t :=
  (l.record hr).choose_spec.photo l ht

end

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
