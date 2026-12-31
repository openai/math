module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEinstein
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import Mathlib.Tactic.ScopedNS

/-!
# Proof of the Cauchy API

Twice we use the symbol identity for symmetric gradient:
contracting the trace-reversed symbol against the time conormal
gives a nonzero scalar times the identity in sliced gauge. First,
this solves for the velocity covector correction in completion.
Then combined with Gauss-Codazzi it proves gauge velocity vanishes
on constrained slices.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

section
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise

namespace Completion
open SmoothBranching.Extensions

section Jet
/-! ### The pointwise inverse on first jets -/

variable {g : Mat 4 4}

theorem assemble_zero (r) (h) : assemble r h 0 = r := rfl

theorem assemble_apply_zero (r) (h) (i) : assemble r h i 0 = r i := by
  cases i using Fin.cases <;> simp [assemble]

theorem sliceMetric_assemble (r) (h) : sliceMetric (assemble r h) = h := by
  ext i j
  simp [sliceMetric, assemble]

theorem isSymm_assemble (r) {h : Mat 3 3} (hh : h.IsSymm) : (assemble r h).IsSymm := by
  ext i j
  change assemble r h j i = _
  cases i using Fin.cases
  · rw [assemble_zero, assemble_apply_zero]
  cases j using Fin.cases
  · rw [assemble_zero, assemble_apply_zero]
  simpa [assemble] using hh.apply _ _

theorem assemble_sliceMetric (hg : g.IsSymm) : assemble (g 0) (sliceMetric g) = g := by
  ext i j
  cases i using Fin.cases
  · rw [assemble_zero]
  cases j using Fin.cases
  · rw [assemble_apply_zero]
    exact hg.apply ..
  simp [assemble, sliceMetric]

theorem isSymm_kBase (g ps) : (kBase g ps).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, kBase, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_comm, sub_right_comm]

theorem isSymm_normalCorr (w) : (normalCorr w).IsSymm := by
  ext i j
  simp [normalCorr, add_comm]

theorem isSymm_kJet (g ps) {v : Mat 4 4} (hv : v.IsSymm) : (kJet g ps v).IsSymm :=
  (isSymm_kBase g ps).add ((hv.submatrix Fin.succ).smul _)

theorem isSymm_velocityJet (s g ps) {k : Mat 3 3} (hk : k.IsSymm) (c) :
    (velocityJet s g ps k c).IsSymm :=
  (isSymm_assemble _ ((hk.sub (isSymm_kBase ..)).smul _)).add (isSymm_normalCorr _)

theorem sliceNormal_ne (hg : Sliced g) : sliceNormal g 0 ≠ 0 := by
  rw [hg.sliceNormal_zero]
  exact inv_ne_zero hg.lapse_pos.ne'

/-- Normal symbol of the gauge operator (also normal contraction of trace-reversal). -/
def symbol (g H : Mat 4 4) (i : Fin 4) : ℝ :=
  (∑ b, g⁻¹ 0 b * H b i) - if i = 0 then (∑ a, ∑ b, g⁻¹ a b * H a b) / 2 else 0

theorem symbol_normalCorr (hg : g.IsSymm) (w) :
    symbol g (normalCorr w) = (g⁻¹ 0 0) • w := by
  funext i
  change _ = g⁻¹ 0 0 * w i
  unfold symbol
  simp [normalCorr, mul_add, mul_ite, Finset.sum_add_distrib]
  have h : (∑ x, g⁻¹ x 0 * w x) = ∑ x, g⁻¹ 0 x * w x :=
    Finset.sum_congr rfl fun x _ => by rw [hg.inv.apply]
  rw [h, add_self_div_two, add_sub_cancel_right]

theorem gauge_add (s g v H ps) :
    gauge s g (Fin.cons (v + H) ps) =
      gauge s g (Fin.cons v ps) + symbol g H := by
  let d : Fin 4 → Mat 4 4 := fun a => Matrix.of fun b i => if a = 0 then H b i else 0
  have h : Fin.cons (v + H) ps = Fin.cons v ps + d := by
    funext a
    ext b i
    cases a using Fin.cases <;> simp [d]
  have e : gaugePrincipal g d = symbol g H := by
    funext i
    simp [gaugePrincipal, d, symbol, mul_sub, Finset.sum_sub_distrib, ite_div, mul_ite,
      ← mul_div_assoc, ← Finset.sum_div]
  rw [h, gauge, gauge, (gaugePrincipal_linear g).map_add, e, add_right_comm]

theorem dataC_velocityJet (s) (hg : Sliced g) (ps k c) :
    gauge s g (Fin.cons (velocityJet s g ps k c) ps) = c := by
  unfold velocityJet
  dsimp only
  rw [gauge_add, symbol_normalCorr hg.isSymm,
    smul_inv_smul₀ hg.inv_neg.ne, add_sub_cancel]

theorem sliceMetric_normalCorr (w) : sliceMetric (normalCorr w) = 0 := by
  ext
  simp [sliceMetric, normalCorr]

theorem dataK_velocityJet (s) (hg : Sliced g) (ps k c) :
    kJet g ps (velocityJet s g ps k c) = k := by
  have h (v w : Mat 4 4) : sliceMetric (v + w) = sliceMetric v + sliceMetric w := rfl
  simp only [velocityJet, kJet, h, sliceMetric_normalCorr, add_zero, sliceMetric_assemble]
  rw [smul_smul, div_mul_div_cancel₀ two_ne_zero,
    div_self (sliceNormal_ne hg), one_smul, add_sub_cancel]

/-- Spatial block and pure normal part of the velocity. -/
theorem split_velocity {v : Mat 4 4} (hv : v.IsSymm) :
    ∃ w : V 4, v = assemble 0 (sliceMetric v) + normalCorr w := by
  refine ⟨fun i => if i = 0 then v 0 0 / 2 else v 0 i, ?_⟩
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [assemble, sliceMetric, normalCorr]
  exact hv.apply ..

theorem velocityJet_data (s) (hg : Sliced g) (ps) {v : Mat 4 4} (hv : v.IsSymm) :
    velocityJet s g ps (kJet g ps v) (gauge s g (Fin.cons v ps)) = v := by
  obtain ⟨w, h⟩ := split_velocity hv
  simp only [velocityJet, kJet]
  rw [add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ (sliceNormal_ne hg),
    div_self two_ne_zero, one_smul]
  have hw : gauge s g (Fin.cons v ps) = _ :=
    (congrArg (fun v => gauge s g (Fin.cons v ps)) h).trans (gauge_add ..)
  rw [hw, add_sub_cancel_left, symbol_normalCorr hg.isSymm, inv_smul_smul₀ hg.inv_neg.ne]
  exact h.symm

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem smooth_cons {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → F} {p : E → Fin 3 → F} (ha : ContDiffAt ℝ ∞ a x) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y => (Fin.cons (a y) (p y) : Fin 4 → F)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.cases
  · exact ha
  · rename_i i
    simpa using contDiffAt_pi.mp hp i

theorem smooth_assemble {r : E → V 4} {h : E → Mat 3 3}
    (hr : ContDiffAt ℝ ∞ r x) (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => assemble (r y) (h y)) x :=
  smooth_cons hr (contDiffAt_pi.mpr fun i =>
    smooth_cons (contDiffAt_pi.mp hr i.succ) (contDiffAt_pi.mp hh i))

theorem smooth_normalCorr {w : E → V 4} (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => normalCorr (w y)) x := by
  have h (i j : Fin 4) : ContDiffAt ℝ ∞ (fun y => if i = 0 then w y j else 0) x := by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using contDiffAt_pi.mp hw j
    · simp only [ite_eq_right hi]
      exact contDiffAt_const
  exact contDiffAt_matrix.mpr fun i j => (h i j).add (h j i)

variable {G : E → Mat 4 4} {ps : E → Fin 3 → Mat 4 4}

theorem smooth_kBase
    (hn : ContDiffAt ℝ ∞ (fun y => sliceNormal (G y)) x) (hp : ContDiffAt ℝ ∞ ps x) :
    ContDiffAt ℝ ∞ (fun y => kBase (G y) (ps y)) x := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [kBase, Matrix.of_apply]
  refine ContDiffAt.sum fun a _ => (contDiffAt_pi.mp hn a).mul ?_
  have ha := contDiffAt_pi.mp (smooth_cons (contDiffAt_const (c := 0)) hp) a
  refine ContDiffAt.div_const (ContDiffAt.sub (ContDiffAt.sub ?_ ?_) ?_) 2
  · exact ((ha.matrix_elem _ _).add (ha.matrix_elem _ _)).div_const 2
  · exact (contDiffAt_pi.mp hp i).matrix_elem _ _
  · exact (contDiffAt_pi.mp hp j).matrix_elem _ _

theorem smooth_kJet {v : E → Mat 4 4} (h : Sliced (G x))
    (hG : ContDiffAt ℝ ∞ G x) (hp : ContDiffAt ℝ ∞ ps x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => kJet (G y) (ps y) (v y)) x := by
  have hn := hG.sliceNormal h
  have hv' : ContDiffAt ℝ ∞ (fun y => sliceMetric (v y)) x :=
    contDiffAt_matrix.mpr fun i j => hv.matrix_elem _ _
  exact (smooth_kBase hn hp).add (((contDiffAt_pi.mp hn 0).div_const 2).smul hv')

theorem smooth_velocityJet {s : E → Settings} {k : E → Mat 3 3} {c : E → V 4}
    (h : Sliced (G x)) (hs : ContDiffAt ℝ ∞ s x)
    (hG : ContDiffAt ℝ ∞ G x) (hp : ContDiffAt ℝ ∞ ps x)
    (hk : ContDiffAt ℝ ∞ k x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => velocityJet (s y) (G y) (ps y) (k y) (c y)) x := by
  have hn := hG.sliceNormal h
  have hd : ContDiffAt ℝ ∞ (fun y => 2 / sliceNormal (G y) 0) x :=
    (contDiffAt_const (c := (2 : ℝ))).div (contDiffAt_pi.mp hn 0) (sliceNormal_ne h)
  let v y := assemble 0 ((2 / sliceNormal (G y) 0) • (k y - kBase (G y) (ps y)))
  have hv : ContDiffAt ℝ ∞ v x :=
    smooth_assemble contDiffAt_const (hd.smul (hk.sub (smooth_kBase hn hp)))
  have hf := gauge_cd hs hG (smooth_cons hv hp) h.toLorentz.det_ne
  have hi := ((hG.matrix_inv h.toLorentz.det_ne).matrix_elem 0 0).inv h.inv_neg.ne
  exact hv.add (smooth_normalCorr (hi.smul (hc.sub hf)))

end Smooth

/-- Gauss-Codazzi sees the normal symbol. -/
theorem traceReverse_normal (hg : Sliced g) (hd : IsUnit g.det)
    {H : Mat 4 4} (hH : H.IsSymm) :
    (H - (2⁻¹ * ∑ a, ∑ b, g⁻¹ a b * H a b) • g) *ᵥ sliceNormal g = 0 ↔
      symbol g H = 0 := by
  have hscale : -(Real.sqrt (-g⁻¹ 0 0))⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (neg_pos.mpr hg.inv_neg)).ne')
  rw [sliceNormal, Matrix.mulVec_smul, smul_eq_zero_iff_right hscale,
    Matrix.sub_mulVec, Matrix.smul_mulVec,
    show g *ᵥ g⁻¹.col 0 = (g * g⁻¹).col 0 from rfl, Matrix.mul_nonsing_inv _ hd]
  apply iff_of_eq
  apply congrArg (· = (0 : V 4))
  funext i
  simp only [Pi.sub_apply, symbol]
  congr 1
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.col_apply, hg.isSymm.inv.apply, hH.apply, mul_comm]
  · simp [Matrix.one_apply, div_eq_inv_mul]

theorem symbol_eq_zero_iff (hg : Sliced g) {H : Mat 4 4} {d : Fin 4 → V 4}
    (h : ∀ i j, H i j = (d i j + d j i) / 2) (hd : ∀ i : Fin 3, d i.succ = 0) :
    symbol g H = 0 ↔ d = 0 := by
  have hh : H = normalCorr ((2⁻¹ : ℝ) • d 0) := by
    ext i j
    rw [h, add_div, normalCorr, Matrix.of_apply]
    have h0 (i j : Fin 4) : d i j / 2 = (if i = 0 then ((2⁻¹ : ℝ) • d 0) j else 0) := by
      cases i using Fin.cases <;> simp [div_eq_inv_mul, hd]
    rw [h0, h0]
  rw [hh, symbol_normalCorr hg.isSymm,
    smul_eq_zero_iff_right hg.inv_neg.ne, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero)]
  constructor
  · intro h0
    funext i
    cases i using Fin.cases
    · exact h0
    · exact hd _
  · rintro rfl
    rfl

end Jet

/-! ### Germs near horizontal slices -/

theorem dataK_congr {G G' H H' : V 3 → Mat 4 4} {x}
    (hG : G =ᶠ[𝓝 x] G') (hH : H x = H' x) :
    dataK G H x = dataK G' H' x := by
  rw [dataK, dataK, hG.self_of_nhds, grad_congr hG, hH]

theorem dataC_congr {S S' : V 3 → Settings} {G G' H H' : V 3 → Mat 4 4} {x}
    (hS : S x = S' x) (hG : G =ᶠ[𝓝 x] G') (hH : H x = H' x) :
    dataC S G H x = dataC S' G' H' x := by
  rw [dataC, dataC, hS, hG.self_of_nhds, grad_congr hG, hH]

theorem velocity_congr {S S' : V 3 → Settings} {G G' : V 3 → Mat 4 4}
    {k k' : V 3 → Mat 3 3} {c c' : V 3 → V 4} {x}
    (hS : S x = S' x) (hG : G =ᶠ[𝓝 x] G') (hk : k x = k' x) (hc : c x = c' x) :
    velocity S G k c x = velocity S' G' k' c' x := by
  rw [velocity, velocity, hS, hG.self_of_nhds, grad_congr hG, hk, hc]

theorem constrainedAtΛ_congr [SecondAPI] {Λ} {S S' : V 3 → Settings} {G G' H H' : V 3 → Mat 4 4} {x}
    (hS : S x = S' x) (hG : G =ᶠ[𝓝 x] G') (hH : H =ᶠ[𝓝 x] H') :
    ConstrainedAtΛ Λ S G H x ↔ ConstrainedAtΛ Λ S' G' H' x := by
  have hh : dataH G =ᶠ[𝓝 x] dataH G' := hG.mono fun _ => congrArg sliceMetric
  have hk : dataK G H =ᶠ[𝓝 x] dataK G' H' :=
    (hG.eventuallyEq_nhds.and hH).mono fun _ h => dataK_congr h.1 h.2
  rw [ConstrainedAtΛ, ConstrainedAtΛ, dataC_congr hS hG hH.self_of_nhds,
    Coord.ham_congr hh hk, Coord.mom_congr hh hk]

theorem dataC_slice (S) {g : V 4 → Mat 4 4} {t x} (hg : DifferentiableAt ℝ g (tx t x)) :
    dataC (slice S t) (slice g t) (slice (pd 0 g) t) x = C S g (tx t x) := by
  apply congrArg (gauge (S (tx t x)) (g (tx t x)))
  funext i
  cases i using Fin.cases
  · exact rfl
  · rw [Fin.cons_succ]
    exact pd_tx_right hg _

theorem kJet_apply (g : Mat 4 4) {d : Fin 4 → Mat 4 4} (hd : ∀ a, (d a).IsSymm) (i j) :
    kJet g (fun a => d a.succ) (d 0) i j =
      ∑ a, sliceNormal g a *
        ((d a i.succ j.succ - (d i.succ a j.succ + d j.succ a i.succ)) / 2) := by
  simp only [kJet, kBase, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, sliceMetric, Matrix.submatrix_apply]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ, add_right_comm]
  apply congrArg₂ (· + ·)
  · simp only [Fin.cons_zero, Matrix.zero_apply, add_zero, zero_div, sub_sub]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_add, ← add_div, sub_add_eq_add_sub, zero_add]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.cons_succ, (hd a.succ).apply i.succ j.succ, add_self_div_two, sub_sub]

variable [CurvatureAPI] [SecondAPI]
  {g : V 4 → Mat 4 4} {t : ℝ} {x : V 3}

/-- The second form in terms of the metric jet. -/
theorem dataK_slice (hg : Coord.IsMetricAt 1 g (tx t x)) :
    dataK (slice g t) (slice (pd 0 g) t) x =
      Coord.second g (tx t) x (sliceNormal (g (tx t x))) := by
  have hs : grad (slice g t) x = fun a => pd a.succ g (tx t x) :=
    funext fun a => pd_tx_right (hg.contDiffAt.differentiableAt one_ne_zero) a
  rw [dataK, hs]
  ext i j
  refine (kJet_apply (d := grad g (tx t x)) (g _) (pd_symm hg.eventually_isSymm) i j).trans ?_
  rw [Coord.second, Matrix.of_apply, bil, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_neg]
  apply congrArg (_ * ·)
  have he : Coord.acc g (tx t) x i j =
      Coord.christApply g (tx t x) (Pi.single i.succ 1) (Pi.single j.succ 1) := by
    rw [Coord.acc_tx]
    funext k
    exact (Coord.christApply_single ..).symm
  rw [he, ← bil_single_left, hg.bil_christApply, bil_single, bil_single, bil_single,
    ← mul_neg, neg_sub, div_eq_inv_mul]
  rfl

omit [CurvatureAPI] [SecondAPI] in
theorem metric_slice (hg : Coord.IsMetricAt 2 g (tx t x)) :
    ∀ᶠ y in 𝓝 x, Coord.IsMetricAt 1 g (tx t y) := by
  have h : ContinuousAt (tx t) x := continuousAt_const.tx continuousAt_id
  exact h.eventually ((hg.of_le (by simp)).eventually (by simp))

theorem dataK_slice_eventually (hg : Coord.IsMetricAt 2 g (tx t x)) :
    ∀ᶠ y in 𝓝 x, dataK (slice g t) (slice (pd 0 g) t) y =
      Coord.second g (tx t) y (sliceNormal (g (tx t y))) :=
  (metric_slice hg).mono fun _ => dataK_slice

variable [Reduction] {Λ : ℝ} {S : V 4 → Settings}
  (hg : Coord.IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
  (hS : ContDiffAt ℝ 1 S (tx t x)) (hF : FΛ Λ S g (tx t x) = 0)

include hg hs hS hF

/-- When the reduction holds and C and its spatial derivatives vanish,
the remaining constraint condition exactly detects gauge velocity. -/
theorem constrainedAtΛ_iff (hC : C S g (tx t x) = 0)
    (hd : ∀ i : Fin 3, grad (C S g) (tx t x) i.succ = 0) :
    ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) x ↔
      grad (C S g) (tx t x) = 0 := by
  rw [ConstrainedAtΛ, dataC_slice S (hg.contDiffAt.differentiableAt (by simp)), and_iff_right hC,
    Coord.slice_vac_iffΛ Λ (h := dataH (slice g t)) hg hs
      (.of_forall fun _ => rfl) (dataK_slice_eventually hg),
    hg.einstein_add_smul]
  have hsymm := hg.isSymm_ricci.sub (hg.isSymm.smul Λ)
  refine (traceReverse_normal hs hg.isUnit_det hsymm).trans (symbol_eq_zero_iff hs ?_ hd)
  rw [ricci_sub_eq Λ hS hg, ricExpr, hF, hC, (feed_linear _ _).map_zero]
  intro i j
  simp [symGrad_apply]

theorem vanish_of_constrainedAtΛ
    (hc : ∀ᶠ y in 𝓝 x, ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) y) :
    C S g (tx t x) = 0 ∧ grad (C S g) (tx t x) = 0 := by
  have hC : (fun y => C S g (tx t y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hc, metric_slice hg] with y hy hm
    exact (dataC_slice S (hm.contDiffAt.differentiableAt one_ne_zero)).symm.trans hy.1
  refine ⟨hC.self_of_nhds, (constrainedAtΛ_iff hg hs hS hF hC.self_of_nhds ?_).mp hc.self_of_nhds⟩
  have h : DifferentiableAt ℝ (C S g) (tx t x) :=
    (C_regular hS hg.contDiffAt hg.det_ne).differentiableAt one_ne_zero
  intro i
  rw [grad, ← pd_tx_right h, hC.pd_eq, pd_const]

theorem constrainedAtΛ_of_vanish (hC : C S g (tx t x) = 0)
    (hd : grad (C S g) (tx t x) = 0) :
    ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) x :=
  (constrainedAtΛ_iff hg hs hS hF hC (fun _ => by rw [hd]; rfl)).mpr hd

end Completion

open Completion in
public theorem makeCauchyAPI [Reduction] [CurvatureAPI] [SecondAPI] : CauchyAPI where
  assemble_zero := assemble_zero
  assemble_apply_zero := assemble_apply_zero
  sliceMetric_assemble := sliceMetric_assemble
  isSymm_assemble := isSymm_assemble
  assemble_sliceMetric := assemble_sliceMetric
  isSymm_dataK _ _ _ h := isSymm_kJet _ _ h
  isSymm_velocity _ _ _ _ _ h := isSymm_velocityJet _ _ _ h _
  dataK_velocity _ _ _ _ _ h := dataK_velocityJet _ h _ _ _
  dataC_velocity _ _ _ _ _ h := dataC_velocityJet _ h _ _ _
  velocity_data _ _ _ _ h hv := velocityJet_data _ h _ hv
  contDiff_assemble :=
    contDiff_iff_contDiffAt.mpr fun _ => smooth_assemble contDiffAt_fst contDiffAt_snd
  contDiffAt_kJet hg :=
    smooth_kJet hg contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
  contDiffAt_velocityJet hg :=
    smooth_velocityJet hg contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
      contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd
  dataK_congr := dataK_congr
  dataC_congr := dataC_congr
  velocity_congr := velocity_congr
  constrainedAtΛ_congr := constrainedAtΛ_congr
  dataC_slice := dataC_slice
  dataK_slice := dataK_slice
  gcΛ Λ _ _ _ hg hs :=
    Coord.slice_gcΛ Λ hg hs (.of_forall fun _ => rfl) (dataK_slice_eventually hg)
  vanish_of_constrainedAtΛ := vanish_of_constrainedAtΛ
  constrainedAtΛ_of_vanish := constrainedAtΛ_of_vanish

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Ein.makeCauchyAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
