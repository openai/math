module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Statement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Pivot
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Divergence
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Probe
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Expansion
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.AngularAndRadialCalculus
import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastNormed Fast FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

local instance : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete

attribute [local irreducible] K₀ dK₀ Motion.K Motion.dK Motion.B Motion.dB

variable {A : Aperture} {m : Motion} {w : Window A}

/-! ## Experiment and invariant -/

/-- A pass with its analytic smoothing; ε is the fit accuracy for this pass. -/
structure Experiment (D : Scene A m) (w : Window A) (ε : ℝ) where
  P : Pass D w ε
  B : AsymptoticVector3 → Ops
  smoothing : P.Smoothing B

/-- Receivers for reading conormal coefficients. -/
def Scene.tests (D : Scene A m) (w : Window A) : Set AsymptoticVector3 := w.test ∩ D.R.sites

variable {D : Scene A m} {ε : ℝ}
variable {x y X : AsymptoticVector3}

namespace Experiment
variable (e : Experiment D w ε)

/-- Source field with sign absorbed. -/
def b (i : Fin 4) (y : AsymptoticVector3) : COp i.val := sign i.val • e.B y i

lemma recover_b (i : Fin 4) (y : AsymptoticVector3) : sign i.val • e.b i y = e.B y i := by
  rw [b, smul_smul, sign_sq, one_smul]

/-- Candidate scalar operator at the receiver. Continue by zero
so as to handle k=4 uniformly. -/
def p (k : ℕ) : AsymptoticVector3 → CScalar k :=
  if h : k < 4 then fun y => -(e.b ⟨k, h⟩ y).first else 0

lemma p_val (i : Fin 4) (y) : e.p i.val y = -(e.b i y).first := by rw [p, dite_eq_left i.isLt]

lemma canon (i : Fin 4) (y) : (e.b i y).Canon := (e.smoothing.canon y i).smul _

lemma disc_b (i : Fin 4) : w.Local (e.b i) (exp (3 * A.p)) := fun _ hx _ hv => by
  simpa only [norm_sign, one_mul] using!
    ((e.smoothing.disc hx hv).apply i).const_smul (sign i.val)

lemma disc_p (k : ℕ) : w.Local (e.p k) (exp (3 * A.p)) := by
  rw [p]; split
  · rename_i h
    let L : COp k →ₗ[𝓡] CScalar k := ⟨⟨Op.first, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact fun _ hx _ hv => ((e.disc_b ⟨k, h⟩ hx hv).contract L Op.norm_first_le).neg
  · exact fun _ _ _ _ => (BDisc.const _).weaken (by simp [Real.exp_nonneg])

/-- What we get from a successful order-i reading: recovery up to
an opposite scalar pair, and killing the ambiguity one order up. -/
structure Done (i : Fin 4) (δ : ℝ) : Prop where
  heat : ∀ x ∈ D.tests w, ‖e.P.T x i‖ ≤ δ
  receiver : ∀ x ∈ D.tests w, ‖D.a x i - (e.p i.val x).proj‖ ≤ δ
  source : ∀ y ∈ w.test, ‖e.b i y + (e.p i.val y).proj‖ ≤ δ
  higher : ∀ y ∈ w.test, ‖e.p (i.val + 1) y‖ ≤ δ

variable {e} in
lemma Done.weaken {i} {δ δ' : ℝ} (h : e.Done i δ) (hd : δ ≤ δ') : e.Done i δ' :=
  ⟨fun x hx => (h.heat x hx).trans hd, fun x hx => (h.receiver x hx).trans hd,
    fun y hy => (h.source y hy).trans hd, fun y hy => (h.higher y hy).trans hd⟩

/-- Our invariant; here δ denotes the current error budget. -/
structure Stage (k : ℕ) (δ : ℝ) : Prop where
  le : exp (100 * A.q) * ε ≤ δ
  done : ∀ i : Fin 4, k ≤ i.val → e.Done i δ

/-! ## Pulses of contributions at separate orders -/

/-- Reading terms where the endpoints have order i. See `total`. -/
def entry (x y : AsymptoticVector3) (i : Fin 4) : AsymptoticMatrix3 :=
  m.front x y (fun t => e.P.q x t i) + m.rear x y (e.b i y)

lemma total (x y : AsymptoticVector3) : m.total x y (e.P.q x) (e.B y) =
    m.changeK x y + ∑ i, e.entry x y i := by
  simp only [Motion.total, entry, Motion.rear_apply, ← map_smul, e.recover_b]

/-- With heat response replaced by its top approximation. -/
def top (x : AsymptoticVector3) (i : Fin 4) :=
  m.topOp x (D.a x i) (e.P.T x i)

/-- Leading conormal contribution, using the top approximation. -/
def head (x X : AsymptoticVector3) (i : Fin 4) : AsymptoticMatrix3 :=
  m.glyph x X (e.top x i) + ((e.b i x).actMat (m.principal x) X)ᵀ

lemma heat (hx : x ∈ D.tests w) :
    HeatResponse A m x (e.P.r x) (e.P.T x) :=
  (e.P.valid (e.P.need hx.2 hx.1)).heat

lemma timed (hx : x ∈ D.tests w) (i : Fin 4) :
    Timed m (fun t => e.P.q x t i) (exp (2 * A.p)) :=
  (e.P.timed (e.P.need hx.2 hx.1)).order i

end Experiment

namespace Controls
variable (H : Controls A m) {j : ℕ}
include H

lemma heat_bound {t} (ht : t ∈ m.I) (hx : x ∈ A.domain) (T : Heat j) :
    ‖T.top (m.cum t x)‖ ≤ exp (3 * A.q) * ‖T‖ :=
  (T.top_le _).trans (mul_le_mul_of_nonneg_right (H.jet_cum ht hx).norm (norm_nonneg _))

lemma timed_top (hx : x ∈ A.domain) (a : COp j) (T : Heat j) :
    Timed m (m.topOp x a T) (max ‖a‖ (exp (3 * A.q) * ‖T‖)) :=
  ⟨H.top_reg hx _ _, fun _ ht => by unfold Motion.topOp; trop [H.heat_bound ht hx T]⟩

end Controls

namespace Experiment.Stage

variable {e : Experiment D w ε} {k : ℕ} {δ : ℝ} {i : Fin 4}
variable (s : e.Stage k δ)
include s

lemma nonneg : 0 ≤ δ := (mul_nonneg (Real.exp_nonneg _) e.P.nonneg).trans s.le
lemma pulse_budget : 0 ≤ exp (120 * A.q) * δ := mul_nonneg (Real.exp_nonneg _) s.nonneg

/-- Top heat approximation at the next order (or higher). -/
lemma q_top (hi : k ≤ i.val + 1) (hx : x ∈ D.tests w) {t} (ht : t ∈ m.I) :
    ‖e.P.q x t i - e.top x i t‖ ≤ exp (100 * A.q) * δ := by
  rw [Pass.q, Pi.add_apply, Experiment.top, Motion.topOp, add_sub_add_left_eq_sub]
  exact (e.heat hx).top t ht i δ s.nonneg (fun j hj => (s.done j (by omega)).heat x hx)

lemma above (i : Fin 4) (hi : k < i.val) : ∀ y ∈ w.test, ‖e.p i.val y‖ ≤ δ := by
  rcases i with ⟨_ | i, _⟩
  · exact False.elim (Nat.not_lt_zero _ hi)
  · exact (s.done ⟨i, by omega⟩ (Nat.le_of_lt_succ hi)).higher

/-- Receiver operator (including heat) at or above the current order:
recovered up to scalar. -/
lemma q_scalar (hi : k ≤ i.val) (hx : x ∈ D.tests w) {t} (ht : t ∈ m.I) :
    ‖e.P.q x t i - (e.p i.val x).proj‖ ≤ exp (100 * A.q) * δ := by
  rw [← sub_add_sub_cancel _ (e.top x i t)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (s.q_top (by omega) hx ht) ?_)
  rw [Experiment.top, Motion.topOp, add_sub_right_comm]
  trop [(s.done i hi).receiver x hx, (s.done i hi).heat x hx,
    D.controls.heat_bound ht (D.receiver.subset hx.2) (e.P.T x i), A.budget]

/-! ### Read-off rules

For an order-(k−1) pulse:
* contributions from i > k are negligible by the invariant;
* at i = k only an opposite scalar pair matters;
* at i = k−1 include both ends, but take just the top heat;
* lower orders do not contribute (less singular).
-/

lemma front (hx : x ∈ D.tests w) (hy : y ∈ w.band (-1))
    {q : 𝓡 → COp i.val} (hr : RegularOn q m.I) (hb : ∀ t ∈ m.I, ‖q t‖ ≤ exp (100 * A.q) * δ) :
    ‖m.front x y q‖ ≤ exp (120 * A.q) * δ := by
  have hg := D.band_gap hx.2 hy
  exact (D.controls.jet_front ⟨hr, hb⟩ hg).norm.trans
    (by trop [s.nonneg, cost_nonneg, cost_le hg (show i.val ≤ 3 by omega)])

lemma front_diff (hx : x ∈ D.tests w) (hy : y ∈ w.band (-1))
    {q : 𝓡 → COp i.val} (hr : RegularOn q m.I)
    (hb : ∀ t ∈ m.I, ‖e.P.q x t i - q t‖ ≤ exp (100 * A.q) * δ) :
    ‖m.front x y (fun t => e.P.q x t i) - m.front x y q‖ ≤ exp (120 * A.q) * δ := by
  rw [D.controls.front_sub (D.band_gap hx.2 hy).pairs (e.timed hx i).reg hr]
  exact s.front hx hy ((e.timed hx i).reg.sub hr) hb

lemma rear (hx : x ∈ D.tests w) (hy : y ∈ w.band (-1)) {b : COp i.val} (hb : ‖b‖ ≤ δ) :
    ‖m.rear x y b‖ ≤ exp (120 * A.q) * δ := by
  rw [Motion.rear_apply, norm_smul, norm_sign, one_mul]
  exact (D.controls.back_norm (D.band_gap hx.2 hy) (by omega) b).trans
    (by trop [hb, s.nonneg, A.budget])

lemma entry_small (hi : k < i.val) (hx : x ∈ D.tests w) (hy : y ∈ w.band (-1)) :
    ‖e.entry x y i‖ ≤ exp (120 * A.q) * δ := by
  rw [entry]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · refine s.front hx hy (e.timed hx i).reg fun t ht => ?_
    trop [s.q_scalar hi.le hx ht, Scalar.norm_proj (e.p i.val x), s.above i hi x hx.1, A.budget]
  · apply s.rear hx hy
    rw [← add_sub_cancel_right (e.b i y) (e.p i.val y).proj]
    trop [(s.done i hi.le).source y hy.1, Scalar.norm_proj (e.p i.val y), s.above i hi y hy.1]

omit s

lemma current_pulse (st : e.Stage i.val δ) (hx : x ∈ D.tests w) (h : Beam w x X) :
    w.Pulse x i.val (exp (120 * A.q) * δ)
      (fun r => e.entry x (x - r • X) i)
      (m.correction x (e.p i.val) X) := by
  refine (h.scalar_pulse D.controls (e.disc_p _) st.pulse_budget).of_close (fun r hr => ?_)
  have hy := hr.band X h.angle
  rw [entry, sub_sub_eq_add_sub, add_assoc, ← map_add, add_sub_right_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (st.front_diff hx hy (RegularOn.const _) (fun _ => st.q_scalar le_rfl hx))
    (st.rear hx hy ((st.done i le_rfl).source _ hy.1)))

lemma next_pulse (st : e.Stage (i.val + 1) δ) (hx : x ∈ D.tests w) (h : Beam w x X) :
    w.Pulse x (i.val + 1) (exp (120 * A.q) * δ)
      (fun r => e.entry x (x - r • X) i) (e.head x X i) := by
  have ht := D.controls.timed_top h.here (D.a x i) (e.P.T x i)
  refine Window.Pulse.add ?_
    ((h.lead_rear D.controls (by omega) (e.disc_b i)).pulse st.pulse_budget)
  refine ((h.lead_front D.controls ht).pulse st.pulse_budget).of_close (fun r hr => ?_)
  exact st.front_diff hx (hr.band X h.angle) ht.reg (fun _ => st.q_top le_rfl hx)

include s

/-- Contribution of a single order. -/
lemma pulse (hx : x ∈ D.tests w) (h : Beam w x X) (i : Fin 4) :
    w.Pulse x k (exp (120 * A.q) * δ) (fun r => e.entry x (x - r • X) i)
      ((if k = i.val then m.correction x (e.p k) X else 0) +
        if k = i.val + 1 then e.head x X i else 0) := by
  split
  · subst k
    rw [ite_eq_right (by omega), add_zero]
    exact s.current_pulse hx h
  rw [zero_add]
  split
  · subst k
    exact s.next_pulse hx h
  by_cases hi : k < i.val
  · exact .of_small (fun _ hr => s.entry_small hi hx (hr.band X h.angle))
  cases k with
  | zero => omega
  | succ j =>
    have hj : i.val < j := by omega
    rw [← add_zero (0 : AsymptoticMatrix3)]
    exact (((h.lead_front D.controls (e.timed hx i)).raise hj).pulse s.pulse_budget).add
      (((h.lead_rear D.controls (by omega) (e.disc_b i)).raise hj).pulse s.pulse_budget)

/-- Contribution of the variation. At order −1 we just discard it,
as we need that order only for coarse tolerance. -/
lemma pulse_change (hc : k = 0 → 1 ≤ ε) (hx : x ∈ D.tests w) (h : Beam w x X) :
    w.Pulse x k (exp (120 * A.q) * δ) (fun r => m.changeK x (x - r • X))
      (if k = 1 then m.echo x X else 0) := by
  split
  · subst k
    exact (h.lead_change D.controls).pulse s.pulse_budget
  cases k with
  | succ j => exact ((h.lead_change D.controls).raise (by omega)).pulse s.pulse_budget
  | zero =>
    exact .of_small (fun _ hr =>
      (D.controls.jet_changeK (D.band_gap hx.2 (hr.band X h.angle))).norm.trans
        (by trop [hc rfl, s.le, A.budget]))

/-! ## The extraction -/

omit s in
lemma sum_correction :
    ∑ i : Fin 4, (if k = i.val then m.correction x (e.p k) X else 0) =
      m.correction x (e.p k) X := by
  by_cases h : k < 4
  · lift k to Fin 4 using h
    simp [← Fin.ext_iff]
  · simp [p, h, Motion.correction, dirDerivWithin_univ, Scalar.zero_act]

/-- Extraction of the order-(k−1) relation. The smoothing's angular estimate
at radial samples descends to pulse estimates. -/
lemma blur (hc : k = 0 → 1 ≤ ε) (hx : x ∈ D.tests w) :
    Blur A A.degree
      (fun X => (if k = 1 then m.echo x X else 0) +
        (m.correction x (e.p k) X + ∑ i : Fin 4, if k = i.val + 1 then e.head x X i else 0))
      (exp (130 * A.q) * δ) := by
  refine (Window.blur_pulse (k := k) hx.1 (D.pos hx.2) s.pulse_budget ?_
    (fun _ hr => (e.smoothing.blur hx.2 hx.1 hr).mono
      (s.le.trans (by trop [s.nonneg, A.budget])))).mono
        (by trop [A.budget, w.scale, s.nonneg])
  intro X hX
  simp only [e.total]
  have h : Beam w x X := ⟨hx.1, hX⟩
  rw [← sum_correction, ← Finset.sum_add_distrib]
  exact (s.pulse_change hc hx h).add (.sum s.pulse_budget (fun i _ => s.pulse hx h i))

end Experiment.Stage

/-! ## Separation and descent -/

namespace Experiment
variable {δ : ℝ}
variable (e : Experiment D w ε)

/-- Recovered conormal expression at order j. -/
def report (j : Fin 4) (x : AsymptoticVector3) : AsymptoticVector3 → AsymptoticMatrix3 :=
  m.conormal x (D.a x j) (e.b j x) (e.P.T x j)
    (e.p (j.val + 1) x) (grad (e.p (j.val + 1)) x)

namespace Stage
variable {e} {j : Fin 4}
variable (s : e.Stage (j.val + 1) δ)
include s

/-- The order-j reading from pulse extraction. -/
lemma reading (hx : x ∈ D.tests w) :
    Blur A A.degree (fun X => (if j.val = 0 then m.echo x X else 0) + e.report j x X)
      (exp (130 * A.q) * δ) := by
  refine (s.blur (by simp) hx).congr (fun X hX => ?_)
  have hd := D.receiver.subset hx.2
  have ha := A.cone_angles hX
  simp only [Nat.add_right_cancel_iff, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [D.controls.correction_succ hd ha, head, top, D.controls.glyph_top hd ha,
    report, Motion.conormal]
  unfold grad
  simp only [Nat.add_eq_right]
  abel

/-- We can discard even the variation if we ask only for coarse recovery. -/
lemma homogeneous (hc : j.val = 0 → 1 ≤ ε) (hx : x ∈ D.tests w) :
    Blur A A.degree (e.report j x) (exp (130 * A.q) * δ) := by
  refine (s.reading hx).of_close (fun X hX => ?_)
  rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub, norm_neg]
  split
  · rename_i h
    exact (D.controls.jet_echo (D.receiver.subset hx.2) (A.cone_angles hX)).norm.trans
      (by trop [hc h, s.le, A.budget])
  · trop [s.nonneg]

/-- The descent step by dwell separation applied to this reading. At order zero,
we only take the step if doing coarse recovery (else we use the final reading
itself for decoding). -/
lemma step (hc : j.val = 0 → 1 ≤ ε) {δ' : ℝ} (hd : exp (200 * A.q) * δ ≤ δ') :
    e.Stage j.val δ' := by
  have h (x : AsymptoticVector3) (hx : x ∈ D.tests w) :=
    D.separates.bounds D.controls (show j.val ≤ 3 by omega) (D.receiver.subset hx.2)
      ((D.fit.receiver x hx.2).1 j) (e.canon j x) ((e.heat hx).canon j)
      (e.p_val j x) (s.homogeneous hc hx)
  have hδ : δ ≤ δ' := by trop [s.nonneg, hd, A.budget]
  have hδ' : exp (130 * A.q) * δ ≤ δ' := by trop [s.nonneg, hd, A.budget]

  -- First extend the new smallness bound on the scalar at order j+1.
  have hp (x) (hx : x ∈ w.test) : ‖e.p (j.val + 1) x‖ ≤ exp (130 * A.q) * δ :=
    w.test_bound D.receiver (e.disc_p _) (fun y hy hy' => (h y ⟨hy, hy'⟩).1) hx

  suffices this : e.Done j δ' by
    refine ⟨s.le.trans hδ, fun i hi => ?_⟩
    rcases eq_or_ne i j with rfl | hne
    · exact this
    · exact (s.done i (by omega)).weaken hδ

  refine ⟨fun x hx => (h x hx).2.1.trans hδ', ?_, ?_, fun y hy => (hp y hy).trans hδ'⟩
  · intro x hx
    -- Receiver recovery now uses control of the scalar gradient.
    refine (h x hx).2.2.2.trans (max_le hδ' ?_)
    refine (pi_norm_le_iff_of_nonneg (s.nonneg.trans hδ)).mpr fun k =>
      (w.test_fd (e.disc_p _) hp hx.1 (norm_asymptoticUnitVec k).le).trans ?_
    trop [s.nonneg, hd, A.budget, w.scale]
  · intro y hy
    have hloc : w.Local (fun z => e.b j z + (e.p j.val z).proj) (exp (3 * A.p)) :=
      fun _ hx _ hv => (e.disc_b j hx hv).add_same
        ((e.disc_p j.val hx hv).contract Scalar.projLinear (fun z => z.norm_proj.le))
    exact (w.test_bound D.receiver hloc (fun x hx hx' => (h x ⟨hx, hx'⟩).2.2.1) hy).trans hδ'

end Stage

/-- Descent, orders 3 down to 1. -/
theorem descent : e.Stage 1 (exp (700 * A.q) * ε) := by
  have s4 : e.Stage 4 (exp (100 * A.q) * ε) := ⟨le_rfl, by omega⟩
  have he := e.P.nonneg
  have s3 : e.Stage 3 (exp (300 * A.q) * ε) := s4.step (j := 3) (by simp) (by trop [he])
  have s2 : e.Stage 2 (exp (500 * A.q) * ε) := s3.step (j := 2) (by simp) (by trop [he])
  exact s2.step (j := 1) (by simp) (by trop [he])

/-- The input for decoding at fine tolerance. -/
theorem finish (e : Experiment D w (exp (-1.24 * A.p))) :
    Finish m D.R A.degree w := by
  refine ⟨e.p 1, ⟨_, e.disc_p 1⟩, ?_⟩
  intro x hx hx'
  refine ⟨D.a x 0, e.b 0 x, ?_⟩
  have h := e.descent.reading (j := 0) ⟨hx, hx'⟩
  have hz := (e.heat ⟨hx, hx'⟩).support 0 (by decide) (by decide)
  simp only [Fin.val_zero, ite_true, report, hz] at h
  exact h.mono (by trop [A.budget])

end Experiment

/-! ## Reading one more order at coarse tolerance -/

namespace Experiment
variable (e : Experiment D w 1)

lemma coarse : e.Stage 0 (exp (900 * A.q)) :=
  e.descent.step (j := 0) (fun _ => le_rfl) (by trop)

/-- The extra reading at order −1 only has a gradient ambiguity.
By scalar separation and interpolation, that gradient is bounded on the box. -/
lemma coarse_gradient (hx : x ∈ w.test) (i : Fin 3) :
    ‖fderiv 𝓡 (e.p 0) x (asymptoticUnitVec i)‖ ≤ exp (1030 * A.q) := by
  refine w.test_bound D.receiver (f := fun z => fderiv 𝓡 (e.p 0) z (asymptoticUnitVec i))
    (w.local_fd (e.disc_p _) (norm_asymptoticUnitVec i).le) ?_ hx
  intro y hy hy'
  have h := e.coarse.blur (fun _ => le_rfl) ⟨hy, hy'⟩
  simp [Motion.correction_zero] at h
  obtain ⟨τ, hτ⟩ := D.separates.scalar A.degree y (D.receiver.subset hy')
    (fun j => fderiv 𝓡 (e.p 0) y (asymptoticUnitVec j) Sym.nil)
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr (fun s => ?_)
  rw [s.eq_nil_of_card_zero]
  exact (norm_le_pi_norm _ i).trans (hτ.trans ((h.test τ).trans (by trop)))

/-- Hence the scalar's variation is controlled. -/
lemma oscillation (hx : x ∈ w.test) :
    ‖e.p 0 x - e.p 0 w.z‖ ≤ exp (1030 * A.q) := by
  let v := x - w.z
  have ht := w.line_test (e.disc_p 0) w.z_test (v := v) hx.1
  have sub : uIcc (0 : 𝓡) 1 ⊆ {t | ‖t‖ ≤ 1} :=
    fun _ h => (dc_norm_step h).trans norm_one.le
  have hloc {t} (ht' : t ∈ uIcc (0 : 𝓡) 1) :=
    w.test_add w.z_test (smul_mem_box (u := v) hx (sub ht'))
  have hd t (ht' : t ∈ uIcc (0 : 𝓡) 1) :
      HasDerivAt (fun t => e.p 0 (w.z + t • v)) (dirDerivWithin univ v (e.p 0) (w.z + t • v)) t :=
    hasDerivAt_dirDerivWithin_comp ((e.disc_p 0).differentiableAt w.region (w.test_patch (hloc ht')))
      (dc_affine w.z v t)
  have hb t (ht' : t ∈ uIcc (0 : 𝓡) 1) :
      ‖dirDerivWithin univ v (e.p 0) (w.z + t • v)‖ ≤ exp (1030 * A.q) := by
    rw [dirDerivWithin_eq_sum_asymptoticUnitVec]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) (fun i _ => ?_)
    rw [dirDerivWithin_univ]
    trop [e.coarse_gradient (hloc ht') i, (norm_le_pi_norm v i).trans hx.1, A.budget, w.scale]
  simpa [v] using (ht.niOn_unit.mono sub).norm_sub_le'
    (fun t ht' => (hd t ht').hasDerivWithinAt) hb

-- To have value definitionally zero even at low transparency.
abbrev bottom : Fin 4 := ⟨0, by decide⟩

lemma mult_higher {c : 𝓡} {i : Fin 4} (hi : i ≠ 0) : Ops.mult c i = 0 :=
  funext fun _ => ite_eq_right hi

lemma mult_sign (c : 𝓡) (i : Fin 4) : sign i.val • Ops.mult c i = Ops.mult c i := by
  rcases eq_or_ne i bottom with rfl | hi
  · simp [sign]
  · rw [mult_higher hi, smul_zero]

/-- The residual scalar shift on our window. -/
def shift : 𝓡 := e.p 0 w.z Sym.nil

lemma shift_mult : Ops.mult e.shift bottom = (e.p 0 w.z).proj := by
  funext s
  rw [s.eq_nil_of_card_zero, Ops.mult, ite_eq_left (show bottom = 0 by decide), shift, Scalar.proj,
    Op.proj_zero_order, Scalar.toOp]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Shift is affordable, by comparison with order-zero receiver on the grid
(rather than direct norm estimates for the analytic operators). -/
lemma shift_bound : ‖e.shift‖ ≤ exp (1.05 * A.p) := by
  unfold shift
  refine (norm_le_pi_norm _ _).trans (w.test_bound D.receiver (e.disc_p 0) ?_ w.z_test)
  intro y hy hy'
  have h := (e.coarse.done bottom le_rfl).receiver y ⟨hy, hy'⟩
  trop [h, Scalar.norm_proj (e.p 0 y), norm_le_pi_norm (D.a y) bottom, (D.fit.receiver y hy').2,
    A.budget]

/-- Shift removes the entire scalar obstruction, within coarse tolerance. -/
lemma shift_close (hx : x ∈ w.test) (i : Fin 4) :
    ‖(e.p i.val x).proj - Ops.mult e.shift i‖ ≤ exp (1030 * A.q) := by
  rcases i with ⟨_ | i, hi⟩
  · rw [shift_mult, ← Scalar.proj_sub, Scalar.norm_proj]
    exact e.oscillation hx
  · rw [mult_higher (by simp), sub_zero, Scalar.norm_proj]
    exact (e.coarse.above _ (Nat.zero_lt_succ i) x hx).trans (by trop [A.budget])

lemma shift_receiver (hx : x ∈ D.tests w) :
    ‖D.a x - Ops.mult e.shift‖ ≤ exp (1030 * A.q) := by
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, ← sub_add_sub_cancel _ (e.p i.val x).proj]
  trop [(e.coarse.done i (Nat.zero_le _)).receiver x hx, e.shift_close hx.1 i, A.budget]

lemma shift_source (hx : x ∈ w.test) (hx' : x ∈ D.S.sites) :
    ‖D.b x + Ops.mult e.shift‖ ≤ exp (1030 * A.q) := by
  rw [← sub_add_cancel (D.b x) (e.B x), add_assoc]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_sub_rev]
    exact (e.smoothing.close x hx hx').trans (by trop [A.budget])
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => ?_
  rw [Pi.add_apply, ← recover_b, ← mult_sign _ i, ← smul_add, norm_smul, norm_sign, one_mul,
    ← add_sub_sub_cancel (e.p i.val x).proj, add_comm _ (e.b i x)]
  trop [(e.coarse.done i (Nat.zero_le _)).source x hx, e.shift_close hx i, A.budget]

end Experiment

/-! ## Combining the passes -/

namespace Scene
variable (D)

lemma pairs (hx : x ∈ D.R.sites) (hy : y ∈ D.S.sites) : (x, y) ∈ A.pairs := by
  have : y 1 < 0 := by simpa using D.source.sign_pos y hy
  exact ⟨D.receiver.subset hx, D.source.subset hy, (this.trans (D.pos hx)).ne'⟩

/-- Run a pass with given shifts controlling ordinary operators
by L on the needed sites. Only for receiver sites near our window
must the two shifts coincide. -/
lemma run {allowed} (hw : w.Good D.R D.S D.M allowed)
    (he : exp (-1.24 * A.p) ≤ ε)
    (L) (hL : exp (-1.25 * A.p) * (max 1 L) ≤ ε)
    (d : 𝓡) (hd : ‖d‖ ≤ exp (1.05 * A.p))
    (hb : ∀ y ∈ w.test, y ∈ D.S.sites → ‖D.b y + Ops.mult d‖ ≤ L)
    (ha : ∀ x ∈ rows D w allowed, ∃ c : 𝓡,
      ‖c‖ ≤ exp (1.05 * A.p) ∧ ‖D.a x - Ops.mult c‖ ≤ L ∧ (x ∈ w.near → c = d)) :
    Nonempty (Experiment D w ε) := by
  have h (x) (hx : x ∈ rows D w allowed) :
      ∃ r T E, RowFit D w ε x r T E := by
    obtain ⟨c, hc, hax, hcd⟩ := ha x hx
    obtain ⟨r, T, E, hr, hs, hz, hfit⟩ := D.fit.fit x hx.1 c d hc hd
    refine ⟨r, T, E, hr, hs, fun h => hz (hcd h), ?_⟩
    intro y hy hy'
    rw [norm_sub_rev, ← D.controls.reading_eq (D.pairs hx.1 hy') _ _ hr.reg, ← sub_sub]
    exact (hfit y hy').trans ((mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (max_le hax (hb y hy hy'))) (Real.exp_nonneg _)).trans hL)
  choose! r T E hr using h
  let P : Pass D w ε := ⟨allowed, hw, he, r, T, E, fun h => hr _ h⟩
  obtain ⟨B, hB⟩ := P.smoothing
  exact ⟨P, B, hB⟩

open Window

/-- Coarse pass with zero shifts. -/
lemma coarse_run {z : A.plane} (hz : Coarse D.R D.S D.M z) :
    Nonempty (Experiment D (coarse z) 1) := by
  have h : Ops.mult 0 = 0 := by funext i s; simp [Ops.mult]
  refine D.run hz (by trop [A.budget]) (exp (1.04 * A.p)) (by trop [A.budget]) 0 (by trop) ?_ ?_
  · intro y _ hy
    simpa [h] using (D.fit.source y hy).2
  · intro x hx
    exact ⟨0, by trop, by simpa [h] using (D.fit.receiver x hx.1).2, fun _ => rfl⟩

/-- Fine pass with shifts from coarse recovery. The near patch lies within
a coarse testing box; for any other required receiver use the shift
from its own coarse box. -/
lemma fine_run {z : A.plane} (hz : Fine D.R D.S D.M z) :
    Nonempty (Experiment D (fine z) (exp (-1.24 * A.p))) := by
  obtain ⟨e⟩ := D.coarse_run hz.1
  refine D.run hz.2 le_rfl (exp (1030 * A.q)) (by trop [A.budget]) e.shift e.shift_bound ?_ ?_
  · intro y hy
    exact e.shift_source (finer z ((fine z).test_near hy))
  · intro x hx
    by_cases h : x ∈ (fine z).near
    · exact ⟨e.shift, e.shift_bound, e.shift_receiver ⟨finer z h, hx.1⟩, fun _ => rfl⟩
    · obtain ⟨_, hw, hx'⟩ := hx.2.resolve_left h
      obtain ⟨e'⟩ := D.coarse_run hw
      exact ⟨e'.shift, e'.shift_bound, e'.shift_receiver ⟨hx', hx.1⟩, fun hn => (h hn).elim⟩

end Scene

/-- The aperture recovery theorem. -/
public theorem recover {R S : Grid} {M a b}
    (H : Controls A m) (hs : Separates A m)
    (hr : R.Valid A 1) (hg : S.Valid A (-1))
    (hM : LowRank A R S M) (hf : Fit A m R S M a b) :
    ∃ v h, NullSignal A m v h := by
  let D : Scene A m := ⟨R, S, M, a, b, H, hs, hr, hg, hf⟩
  refine decode (n := A.degree) H hs hr ?_
  intro z hz
  obtain ⟨y, hy, h⟩ := exists_fine hM z hz
  obtain ⟨e⟩ := D.fine_run hy
  exact ⟨Window.fine y, e.finish, h⟩

end

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
