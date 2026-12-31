module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Outflow on the incoming cut

On either slab the face label pinned by the AP chart is optical,
with the sign making the face an outflow face. Also, the crossing
sign of the CH along the AP rays gives (by symmetry) the crossing
sign of the incoming face along CH generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
variable {p : V 4} {k : ℕ∞ω}

lemma fderiv_inv {χ : V 4 → V 4} (h : (jacmat χ p).det ≠ 0) :
    (fderiv ℝ χ p).IsInvertible := by
  have h' : (fderiv ℝ χ p).det ≠ 0 := by
    have h1 : ((matCL 4 4).symm (fderiv ℝ χ p)).det ≠ 0 := by
      rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
      exact h
    exact fun e => h1 ((LinearMap.det_toMatrix' (fderiv ℝ χ p).toLinearMap).trans e)
  exact ⟨(fderiv ℝ χ p).toContinuousLinearEquivOfDetNeZero h', rfl⟩

lemma map_of_inv {χ : V 4 → V 4} (hc : ContDiffAt ℝ 1 χ p)
    (h : (fderiv ℝ χ p).IsInvertible) :
    map χ (𝓝 p) = 𝓝 (χ p) := by
  obtain ⟨A, hA⟩ := h
  have hd := hc.hasStrictFDerivAt one_ne_zero
  rw [← hA] at hd
  exact hd.map_nhds_eq_of_equiv

lemma d_dot (f : V 4 → ℝ) (p u : V 4) :
    fderiv ℝ f p u = grad f p ⬝ᵥ u := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

private lemma optical_of_chart
    {χ : V 4 → V 4} {f : V 4 → ℝ} {v : ℝ} {G : V 4 → Mat 4 4}
    (hc : ContDiffAt ℝ 1 χ p)
    (hinv : (fderiv ℝ χ p).IsInvertible)
    (hf : DifferentiableAt ℝ f (χ p))
    (he : ∀ᶠ q in 𝓝 p, f (χ q) = q 0 - v)
    (hg : Sliced (G (χ p)))
    {c : ℝ} (hp : 0 < c)
    (hw : ∀ X, bil (c • Coord.pullback χ G p) (inward p) X = -X 0)
    (ht : 0 < fderiv ℝ χ p (inward p) 0) :
    Bichar.Optical G f (χ p) ∧
      (G (χ p))⁻¹ *ᵥ grad f (χ p) = (-c) • fderiv ℝ χ p (inward p) := by
  have eval (X) : fderiv ℝ f (χ p) (fderiv ℝ χ p X) = X 0 := by
    have ee : f ∘ χ =ᶠ[𝓝 p] fun q => q 0 - v := he
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp p hf (hc.differentiableAt one_ne_zero), ee.fderiv_eq, fderiv_sub_const]
    change (fderiv ℝ (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ) p) X = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have eq : (G (χ p))⁻¹ *ᵥ grad f (χ p) =
      (-c) • fderiv ℝ χ p (inward p) := by
    refine ext_bil_left hg.det_ne (fun Y => ?_)
    obtain ⟨X, rfl⟩ := hinv.surjective Y
    have e := hw X
    rw [smul_bil, Coord.bil_pullback, jacmat_mulVec, jacmat_mulVec] at e
    rw [bil_raise_left hg.isSymm hg.det_ne, ← d_dot, eval, bil_smul_left, neg_mul, e, neg_neg]
  refine ⟨⟨?_, ?_⟩, eq⟩
  · rw [bil, ← d_dot, eq, map_smul, eval, inward, tx_zero, smul_zero]
  · rw [eq]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) ht

private lemma prep
    {b : Part} {s : Set (V 4)} {v : ℝ}
    (hb : Part.Ok k b v s) (hk : 1 ≤ k) (hp : p ∈ s)
    (hl : W p < 2)
    (ht : 0 < fderiv ℝ b.χ p (inward p) 0) :
    map b.χ (𝓝 p) = 𝓝 (b.χ p) ∧
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 b.χ q ∧ (fderiv ℝ b.χ q).IsInvertible ∧
      DifferentiableAt ℝ b.f (b.χ q) ∧ 0 < fderiv ℝ b.χ q (inward q) 0 := by
  have hc := (hb.chart hp).1.of_le hk
  have hi := fderiv_inv (hb.chart hp).2
  have hd := hc.continuousAt_fderiv one_ne_zero
  obtain ⟨hk', he⟩ := hb.cut.mapsTo hp
  refine ⟨map_of_inv hc hi, ?_⟩
  have hor := (continuous_apply (0 : Fin 4)).continuousAt.comp
    (hd.clm_apply ((cd_inward (k := 0) hl).continuousAt))
  filter_upwards [hc.eventually (by decide), hd.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi),
    hc.continuousAt.eventually ((((hb.label hk').2.2 he).of_le hk).eventually (by decide)),
    hor.eventually (lt_mem_nhds ht)] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3.differentiableAt one_ne_zero, h4⟩

namespace Match

variable {ε : ℝ} {b : Slab} {r : NP.Rig} {sec : V 3 → ℝ} {g : Fields}

variable (h : Match k ε b g) (hs : b.Shape k r sec) (hk : 1 ≤ k) (he : 0 < ε)
include h hs hk he

lemma past_optical (hpK : p ∈ b.past.K) (hz : b.past.f p = 0)
    (hg : ∀ᶠ q in 𝓝 p, Sliced (g.g q)) :
    ∀ᶠ q in 𝓝 p, q ∈ NP.cone → Bichar.Optical g.g b.past.f q := by
  obtain ⟨p, hp, rfl⟩ := hs.past.cut.surjOn (show p ∈ _ from ⟨hpK, hz⟩)
  obtain ⟨e, ev⟩ := prep hs.past.toOk hk hp hp.1.2.1 (h.early_time hp)
  rw [← e, eventually_map] at hg ⊢
  filter_upwards [ev, (hs.past.calibration hp).eventually_nhds, hs.past.scri_cut hp,
    h.early hp, h.null hp.1, hg] with q hq ec sc m n g' cq
  have pos := sc.1.mp cq
  exact (optical_of_chart hq.1 hq.2.1 hq.2.2.1 ec g' (pow_pos (mul_pos he m.2.1) 2)
    (by rw [← (m.2.2 pos).2]; exact n pos) hq.2.2.2).1

private lemma late_chart (hp : p ∈ b.hi) :
    ∀ᶠ q in 𝓝 p, Bichar.Optical g.G b.late.f (b.late.χ q) ∧
      (g.G (b.late.χ q))⁻¹ *ᵥ grad b.late.f (b.late.χ q) =
        (-((ε * W q)^2)) • fderiv ℝ b.late.χ q (inward q) := by
  have pos := (hs.cut.bounds (rad_N hp.1.2.1)).1.trans_le hp.2
  obtain ⟨e, ev⟩ := prep hs.late.toOk hk hp hp.1.2.1 (h.later_time hp)
  have hg := h.future.vacuum (hs.late.cut.mapsTo hp).1
  rw [← e, eventually_map] at hg
  filter_upwards [ev, (hs.late.calibration hp).eventually_nhds,
    h.later hp, h.null hp.1, hg, continuous_W.continuousAt.eventually (lt_mem_nhds pos)]
    with q hq ec m n g' wp
  exact optical_of_chart hq.1 hq.2.1 hq.2.2.1 ec g'.2.1 (pow_pos (mul_pos he wp) 2)
    (by rw [← m]; exact n (le_of_lt wp)) hq.2.2.2

lemma late_optical (hpK : p ∈ b.late.K) (hz : b.late.f p = 0) :
    ∀ᶠ q in 𝓝 p, Bichar.Optical g.G b.late.f q := by
  obtain ⟨q, hp, rfl⟩ := hs.late.cut.surjOn (show p ∈ _ from ⟨hpK, hz⟩)
  rw [← (prep hs.late.toOk hk hp hp.1.2.1 (h.later_time hp)).1, eventually_map]
  exact (h.late_chart hs hk he hp).mono fun _ h => h.1

lemma late_transverse (hpK : p ∈ b.late.K) (hz : b.late.f p = 0) (hh : b.h p = 0) :
    0 < fderiv ℝ b.late.f p (Eikonal.direction g.G b.h p) := by
  have tneg := (h.future.optical hpK hh).self_of_nhds.2
  have gsym := (h.future.vacuum hpK).self_of_nhds.2.1.isSymm.inv
  dsimp only [Eikonal.direction]
  rw [map_smul, smul_eq_mul]
  refine mul_pos_of_neg_of_neg (inv_neg''.mpr tneg) ?_
  rw [d_dot, ← bil, bil_comm gsym, bil, ← d_dot]
  obtain ⟨q, hp, rfl⟩ := hs.late.cut.surjOn (show p ∈ _ from ⟨hpK, hz⟩)
  have pos := (hs.cut.bounds (rad_N hp.1.2.1)).1.trans_le hp.2
  have hd := (((hs.late.label_h hpK).2.2 hh).of_le hk).differentiableAt one_ne_zero
  rw [(h.late_chart hs hk he hp).self_of_nhds.2, map_smul, smul_eq_mul,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp q hd
      (((hs.late.chart hp).1.of_le hk).differentiableAt one_ne_zero)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (mul_pos he pos) 2)) (hs.late.inc_edge hp hh)

end Match

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
