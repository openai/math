module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Domain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Cylindrical coordinates and wing domains

This file collects the coordinate and domain facts also useful outside continuation.
On cylinder sets unique differentiability transfers to AP images.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Inverse of `Pt.ap`, used with AP v strictly positive. -/
def fromAP (p : AP.Pt) : Pt :=
  ((Real.log p.v, p.v * p.w), p.u)

@[simp] lemma fromAP_ap (p : Pt) : fromAP p.ap = p := by
  have : Real.exp p.t * (p.x * Real.exp (-p.t)) = p.x := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact Prod.ext (Prod.ext (Real.log_exp p.t) this) rfl

lemma ap_fromAP {p : AP.Pt} (h : 0 < p.v) : (fromAP p).ap = p := by
  have : (p.v * p.w) * Real.exp (-Real.log p.v) = p.w := by
    rw [Real.exp_neg, Real.exp_log h, mul_comm p.v, mul_assoc, mul_inv_cancel₀ h.ne', mul_one]
  exact Prod.ext (Prod.ext (Real.exp_log h) this) rfl

lemma Pt.ap_v_pos (p : Pt) : 0 < p.ap.v := Real.exp_pos _

lemma ap_injective : Function.Injective Pt.ap :=
  Function.LeftInverse.injective fromAP_ap

variable {k : ℕ∞ω}

lemma contDiff_ap : ContDiff ℝ k Pt.ap := by
  unfold Pt.ap Pt.t Pt.x Pt.q
  fun_prop

lemma continuous_ap : Continuous Pt.ap := (contDiff_ap (k := 1)).continuous

@[fun_prop] lemma contDiffAt_ap (p : Pt) : ContDiffAt ℝ k Pt.ap p :=
  contDiff_ap.contDiffAt

lemma contDiffAt_fromAP {p : AP.Pt} (h : 0 < p.v) : ContDiffAt ℝ k fromAP p := by
  unfold fromAP
  have hv : p.1.1 ≠ 0 := h.ne'
  unfold AP.Pt.v AP.Pt.w AP.Pt.u
  fun_prop (disch := assumption)

lemma continuousAt_fromAP {p : AP.Pt} (h : 0 < p.v) : ContinuousAt fromAP p :=
  (contDiffAt_fromAP (k := 1) h).continuousAt

lemma mem_ap {p : AP.Pt} {D : Set Pt} :
    p ∈ Pt.ap '' D ↔ 0 < p.v ∧ fromAP p ∈ D := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.ap_v_pos, by rwa [fromAP_ap]⟩
  · rintro ⟨h, hm⟩
    exact ⟨_, hm, ap_fromAP h⟩

lemma eventually_ap {p : Pt} {C D : Set Pt}
    (h : ∀ᶠ q in 𝓝 p, q ∈ C → q ∈ D) :
    ∀ᶠ r in 𝓝 p.ap, r ∈ Pt.ap '' C → r ∈ Pt.ap '' D := by
  rw [← fromAP_ap p] at h
  filter_upwards [(continuousAt_fromAP p.ap_v_pos).eventually h] with r hr
  rw [mem_ap, mem_ap]
  exact fun h => ⟨h.1, hr h.2⟩

/-- Unique differentiability transfers through a smooth coordinate
map with differentiable left inverse. -/
lemma unique_image
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (h : UniqueDiffOn ℝ D)
    {f g : E → E} (eq : Function.LeftInverse g f)
    (df : Differentiable ℝ f) (dg : ∀ p, DifferentiableAt ℝ g (f p)) :
    UniqueDiffOn ℝ (f '' D) := by
  refine h.image (fun p _ => (df p).hasFDerivAt.hasFDerivWithinAt) ?_
  intro p _
  have c := (dg p).hasFDerivAt.comp p (df p).hasFDerivAt
  rw [eq.id] at c
  have left : Function.LeftInverse (fderiv ℝ g (f p)) (fderiv ℝ f p) :=
    fun x => DFunLike.congr_fun (c.unique (hasFDerivAt_id ..)) x
  have surj : Function.Surjective (fderiv ℝ f p) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) left.injective
  exact surj.denseRange

lemma uniqueDiffOn_ap {D : Set Pt} (h : UniqueDiffOn ℝ D) :
    UniqueDiffOn ℝ (Pt.ap '' D) :=
  unique_image h fromAP_ap
    ((contDiff_ap (k := 1)).differentiable one_ne_zero)
    (fun p => ((contDiffAt_fromAP (k := 1) p.ap_v_pos).differentiableAt one_ne_zero))

namespace Wing

variable {A : ℝ} {w : Wing}

lemma start_pos (ha : 0 < A) (w : Wing) : 0 < w.start A := by
  cases w <;> unfold start <;> positivity

lemma domain_iff (ha : 0 < A) {p : Pt} :
    w.domain A p ↔ Real.log (w.start A) ≤ p.t ∧ p.x ∈ w.range ∧ p.q ≠ 0 := by
  unfold domain
  rw [Real.log_le_iff_le_exp (w.start_pos ha)]

lemma past_band_iff (ha : 0 < A) {p : Pt} :
    past.band A p ↔ p.t ∈ Icc (Real.log A) (Real.log (2*A)) ∧
      p.x ∈ Icc (0 : ℝ) (7/5) ∧ p.q ≠ 0 := by
  change (past.domain A p ∧ Real.exp p.t ≤ 2*A) ↔ _
  rw [domain_iff ha, mem_Icc, Real.le_log_iff_exp_le (by positivity)]
  exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)

lemma future_band_iff (ha : 0 < A) {p : Pt} :
    future.band A p ↔ Real.log (3*A) ≤ p.t ∧ p.x ∈ Icc (0.95 : ℝ) 1 ∧ p.q ≠ 0 := by
  change (future.domain A p ∧ 0.95 ≤ p.x) ↔ _
  rw [domain_iff ha]
  constructor
  · rintro ⟨⟨ht, hx, hq⟩, hl⟩
    exact ⟨ht, ⟨hl, hx.2⟩, hq⟩
  · rintro ⟨ht, ⟨hl, hr⟩, hq⟩
    exact ⟨⟨ht, ⟨lt_of_lt_of_le (by norm_num) hl, hr⟩, hq⟩, hl⟩

private lemma rect {D : Set Pt} {T X : Set ℝ} (ht : UniqueDiffOn ℝ T)
    (hx : UniqueDiffOn ℝ X) (h : ∀ p : Pt, p ∈ D ↔ p.t ∈ T ∧ p.x ∈ X ∧ p.q ≠ 0) :
    UniqueDiffOn ℝ D := by
  have : D = (T ×ˢ X) ×ˢ {0}ᶜ := Set.ext fun p => (h p).trans and_assoc.symm
  rw [this]
  exact (ht.prod hx).prod isClosed_singleton.isOpen_compl.uniqueDiffOn

lemma uniqueDiff (ha : 0 < A) (w : Wing) : UniqueDiffOn ℝ {p | w.domain A p} := by
  refine rect (uniqueDiffOn_Ici _) ?_ (fun _ => domain_iff ha)
  cases w
  · exact uniqueDiffOn_Icc (by norm_num)
  · exact uniqueDiffOn_Ioc _ _

lemma band_uniqueDiff (ha : 0 < A) (w : Wing) : UniqueDiffOn ℝ {p | w.band A p} := by
  cases w
  · refine rect (uniqueDiffOn_Icc ?_) (uniqueDiffOn_Icc ?_) (fun _ => past_band_iff ha)
    · exact Real.log_lt_log ha (by linarith)
    · norm_num
  · refine rect (uniqueDiffOn_Ici _) (uniqueDiffOn_Icc ?_) (fun _ => future_band_iff ha)
    norm_num

end Wing

lemma Box.Within.domain {b : Box} {w : Wing} {p : Pt} {A : ℝ}
    (h : b.Within w p) (ok : b.Ok w) (ha : 0 < A)
    (lo : b.lo = Real.log (w.start A)) : w.domain A p := by
  refine (Wing.domain_iff ha).mpr ⟨lo ▸ h.2.1.1, ?_, h.2.2⟩
  have hx := h.1
  cases w
  · rw [uIcc_of_le (show Wing.past.base ≤ _ from ok.1.le)] at hx
    exact ⟨hx.1, hx.2.trans (ok.2.1 rfl)⟩
  · rw [uIcc_of_ge (show _ ≤ Wing.future.base from (ok.2.2.1 rfl).le)] at hx
    exact ⟨ok.1.trans_le hx.1, hx.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
