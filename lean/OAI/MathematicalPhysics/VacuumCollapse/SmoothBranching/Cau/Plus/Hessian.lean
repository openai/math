module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarTrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Hessian and trace at Scri

## Vanishing Hessian in the stronger regularity

Conformal Ricci equation: if the Hessian didn't vanish at Scri,
Ω times some Ricci component of the unphysical metric would have
nonzero limit. But by a box integral (divergence theorem), this is
impossible when the connection coefficients have limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section Box
variable {T : Type} {L : Filter T} [L.IsCountablyGenerated] {n : ℕ}

lemma integral_limit {K : Set (V n)} (hk : IsCompact K) {f : T → V n → ℝ} {c : ℝ}
    (hf : ∀ᶠ t in L, ContinuousOn (f t) K)
    (hl : Tendsto (fun p : T × V n => f p.1 p.2) (L ×ˢ 𝓟 K) (𝓝 c)) :
    Tendsto (fun t => ∫ z in K, f t z) L (𝓝 (volume.real K * c)) := by
  have hs := ae_restrict_mem (μ := volume) hk.measurableSet
  rw [← smul_eq_mul, ← setIntegral_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖c‖ + 1)
    (hf.mono fun t ht => (ht.integrableOn_compact hk).aestronglyMeasurable) ?_
    (continuousOn_const.integrableOn_compact hk) ?_
  · obtain ⟨_, hU, _, hV, h⟩ := mem_prod_iff.mp (hl.norm (ge_mem_nhds (lt_add_one ‖c‖)))
    filter_upwards [hU] with t ht
    exact hs.mono fun z hz => h (a := (t, z)) ⟨ht, hV hz⟩
  · exact hs.mono fun z hz =>
      hl.comp (tendsto_id.prodMk (tendsto_principal.mpr (.of_forall fun _ => hz)))

/-- Fields tend uniformly to zero on a box; divergences tend uniformly to a
constant. Then that constant vanishes, by flux. -/
lemma flux [L.NeBot] {f : T → Fin (n + 1) → V (n + 1) → ℝ} {c : ℝ}
    (hd : ∀ᶠ t in L, ∀ i, ∀ z ∈ Icc (0 : V (n + 1)) 1, ContDiffAt ℝ 1 (f t i) z)
    (hf : ∀ i, Tendsto (fun p => f p.1 i p.2) (L ×ˢ 𝓟 (Icc 0 1)) (𝓝 0))
    (hc : Tendsto (fun p => ∑ i, pd i (f p.1 i) p.2) (L ×ˢ 𝓟 (Icc 0 1)) (𝓝 c)) :
    c = 0 := by
  have hface (i : Fin (n + 1)) (y : ℝ) (hy : y ∈ Icc 0 1) :
      Tendsto (fun t => ∫ z in Icc (0 : V n) 1, f t i (i.insertNth y z)) L (𝓝 0) := by
    have hm : MapsTo (fun z => i.insertNth y z) (Icc (0 : V n) 1) (Icc (0 : V (n + 1)) 1) :=
      fun _ hz => Fin.insertNth_mem_Icc.mpr ⟨hy, hz⟩
    rw [← mul_zero (volume.real (Icc (0 : V n) 1))]
    refine integral_limit isCompact_Icc (hd.mono fun t ht z hz => ?_) ?_
    · exact ((ht i _ (hm hz)).continuousAt.comp (by fun_prop)).continuousWithinAt
    · exact (hf i).comp (tendsto_fst.prodMk ((tendsto_principal_principal.mpr hm).comp tendsto_snd))
  let d (t : T) z := ∑ i, pd i (f t i) z
  have hi : ∀ᶠ t in L, ContinuousOn (d t) (Icc 0 1) := by
    filter_upwards [hd] with t ht z hz
    refine ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun i _ => ?_)
    exact ((ht i z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have lhs := integral_limit isCompact_Icc hi hc
  rw [Measure.real, Real.volume_Icc_pi] at lhs
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one,
    ENNReal.toReal_one, one_mul] at lhs
  have rhs := tendsto_finsetSum Finset.univ fun i _ =>
    (hface i 1 (right_mem_Icc.mpr zero_le_one)).sub (hface i 0 (left_mem_Icc.mpr zero_le_one))
  rw [sub_self, Finset.sum_const_zero] at rhs
  refine tendsto_nhds_unique (lhs.congr' ?_) rhs
  filter_upwards [hd, hi] with t ht hi
  refine integral_divergence_of_hasFDerivAt_off_countable' 0 1 zero_le_one (f t)
    (fun i => fderiv ℝ (f t i)) ∅ countable_empty
    (fun i z hz => (ht i z hz).continuousAt.continuousWithinAt) ?_
    (hi.integrableOn_compact isCompact_Icc)
  exact fun z hz i => ((ht i z
    ⟨fun j => (hz.1 j trivial).1.le, fun j => (hz.1 j trivial).2.le⟩).differentiableAt
      one_ne_zero).hasFDerivAt

end Box

/-- Open side {y>0}. Suppose a vector field W is o(y), with divergence
tending to a limit. That limit must vanish. Use boxes of size ε y. -/
lemma little_flux {x : V 4} {y : V 4 → ℝ} {W : Fin 4 → V 4 → ℝ} {c : ℝ}
    (hy : ContDiffAt ℝ 1 y x) (h0 : y x = 0)
    (ne : (𝓝[{z | 0 < y z}] x).NeBot)
    (hd : ∀ᶠ z in 𝓝[{z | 0 < y z}] x, ∀ i, ContDiffAt ℝ 1 (W i) z)
    (hw : ∀ i, Tendsto (fun z => W i z / y z) (𝓝[{z | 0 < y z}] x) (𝓝 0))
    (hc : Tendsto (fun z => ∑ i, pd i (W i) z) (𝓝[{z | 0 < y z}] x) (𝓝 c)) :
    c = 0 := by
  let L := 𝓝[{z | 0 < y z}] x
  let K := Icc (0 : V 4) 1
  let B := L ×ˢ 𝓟 K
  have hpos : ∀ᶠ p in B, 0 < y p.1 := tendsto_fst self_mem_nhdsWithin
  have hfst : Tendsto Prod.fst B (𝓝 x) := tendsto_fst.mono_right nhdsWithin_le_nhds
  obtain ⟨A, S, hS, lip⟩ := hy.exists_lipschitzOnWith
  let r t := y t / ((A : ℝ) + 1)
  have hr : ∀ᶠ p in B, 0 < r p.1 := hpos.mono fun _ h => div_pos h (by positivity)
  have hr' (t) : ((A : ℝ) + 1) * r t = y t :=
    mul_div_cancel₀ _ (by positivity)
  let f t (z : V 4) := t + r t • z
  let F (p : V 4 × V 4) := f p.1 p.2
  have hf : ∀ᶠ p in B, dist (F p) p.1 ≤ r p.1 := by
    have hk : ∀ᶠ p in B, p.2 ∈ K := tendsto_snd (mem_principal_self K)
    filter_upwards [hr, hk] with p hp hk
    rw [dist_eq_norm, show F p - p.1 = r p.1 • p.2 from add_sub_cancel_left ..,
      norm_smul, Real.norm_of_nonneg hp.le]
    refine mul_le_of_le_one_right hp.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    rw [Real.norm_of_nonneg (hk.1 i)]
    exact hk.2 i
  have hf' : Tendsto F B (𝓝 x) := by
    refine hfst.congr_dist ?_
    simp_rw [dist_comm _ (F _)]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) hf ?_
    simpa [h0] using (hy.continuousAt.tendsto.comp hfst).div_const ((A : ℝ) + 1)
  have fy : ∀ᶠ p in B, 0 < y (F p) ∧ y (F p) ≤ (2 * A + 1 : ℝ) * r p.1 := by
    filter_upwards [hf' hS, hfst hS, hr, hf] with p h h' hp hfp
    have hn := (lip.dist_le_mul _ h _ h').trans (mul_le_mul_of_nonneg_left hfp A.prop)
    rw [Real.dist_eq, abs_le] at hn
    constructor <;> linarith [hr' p.1]
  have hF : Tendsto F B L := tendsto_nhdsWithin_iff.mpr ⟨hf', fy.mono fun _ h => h.1⟩
  refine flux (n := 3) (L := L) (f := fun t i z => W i (f t z) / r t) ?_ ?_ ?_
  · obtain ⟨_, hU, _, hV, h⟩ := mem_prod_iff.mp (hF.eventually hd)
    filter_upwards [hU] with t ht i z hz
    exact ((h (a := (t, z)) ⟨ht, hV hz⟩ i).comp z (by unfold f; fun_prop)).div_const _
  · intro i
    have hb := ((hw i).comp hF).norm.mul_const (2 * A + 1 : ℝ)
    rw [norm_zero, zero_mul] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hr, fy] with p hp hy
    change ‖W i (F p) / _‖ ≤ ‖W i (F p) / y (F p)‖ * _
    rw [norm_div, Real.norm_of_nonneg hp.le, norm_div, Real.norm_of_nonneg hy.1.le,
      div_le_iff₀ hp, mul_assoc]
    exact (div_mul_cancel₀ _ hy.1.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hy.2 (div_nonneg (norm_nonneg _) hy.1.le))
  · refine (hc.comp hF).congr' ?_
    filter_upwards [hr, hF.eventually hd] with p hp hd
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ((hd i).differentiableAt one_ne_zero).hasFDerivAt
    have hi : HasFDerivAt (f p.1) (r p.1 • ContinuousLinearMap.id ℝ _) p.2 :=
      ((hasFDerivAt_id p.2).const_smul (r p.1)).const_add p.1
    have hi' := ((show HasFDerivAt (W i) _ (f p.1 p.2) from h).comp p.2 hi).mul_const (r p.1)⁻¹
    simp only [div_eq_mul_inv]
    simp only [Function.comp_apply] at hi'
    rw [pd, pd, hi'.fderiv]
    simp [hp.ne']

section
variable {x : V 4} {y : V 4 → ℝ}

local notation "L" => 𝓝[y ⁻¹' Ioi 0] x

/-- The field has a continuous limit, its divergence times y also has
a limit. Then the latter limit vanishes. -/
lemma weighted_flux {X : Fin 4 → V 4 → ℝ} {v : V 4} {c : ℝ}
    (hy : ContDiffAt ℝ 1 y x) (h0 : y x = 0)
    (ne : (L).NeBot)
    (hd : ∀ᶠ z in L, ∀ i, ContDiffAt ℝ 1 (X i) z)
    (hx : ∀ i, Tendsto (X i) L (𝓝 (v i)))
    (hc : Tendsto (fun z => y z * ∑ i, pd i (X i) z) L (𝓝 c)) :
    c = 0 := by
  have he : ∀ᶠ z in L, ContDiffAt ℝ 1 y z :=
    (hy.eventually (by simp)).filter_mono nhdsWithin_le_nhds
  have ht (i) : Tendsto (fun z => X i z - v i) L (𝓝 0) := by simpa using (hx i).sub_const (v i)
  refine little_flux (W := fun i z => y z * (X i z - v i)) hy h0 ne ?_ ?_ ?_
  · filter_upwards [he, hd] with z e d i
    exact e.mul ((d i).sub contDiffAt_const)
  · refine fun i => (ht i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < y z)
    exact (mul_div_cancel_left₀ _ hz.ne').symm
  · have hp (i) : Tendsto (pd i y) L (𝓝 (pd i y x)) :=
      ((hy.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
    have h := hc.add (tendsto_finsetSum Finset.univ fun i _ => (ht i).mul (hp i))
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [he, hd] with z e d
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd, pd, pd,
      (((e.differentiableAt one_ne_zero).hasFDerivAt).fun_mul
        (((d i).differentiableAt one_ne_zero).hasFDerivAt.sub_const _)).fderiv]
    rfl

open Coord

/-- Ricci component = divergence plus terms with continuous limits. -/
lemma ric_limit {g : V 4 → Mat 4 4} {Γ : T3 4} {c : ℝ} (j l : Fin 4)
    (hy : ContDiffAt ℝ 1 y x) (h0 : y x = 0)
    (ne : (L).NeBot)
    (hd : ∀ᶠ z in L, IsMetricAt 2 g z)
    (ht : Tendsto (christ g) L (𝓝 Γ))
    (hc : Tendsto (fun z => y z * ricci g z j l) L (𝓝 c)) :
    c = 0 := by
  let P₀ (i : Fin 4) (G : T3 4) := G i l j - if i = l then ∑ k, G k k j else 0
  let P (i) : T3 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := P₀ i
    map_add' a b := by
      unfold P₀
      split <;> simp only [Pi.add_apply, Finset.sum_add_distrib] <;> abel
    map_smul' a b := by
      unfold P₀
      split <;> simp [← Finset.mul_sum, mul_sub]
  }
  have hg : ∀ᶠ z in L, ContDiffAt ℝ 1 (christ g) z :=
    hd.mono fun _ h => h.christ_contDiffAt le_rfl
  refine weighted_flux (X := fun i => P i ∘ christ g) (v := fun i => P i Γ) hy h0 ne
    (hg.mono fun z h i => (P i).contDiff.comp_contDiffAt z h)
    (fun i => ((P i).continuous.tendsto Γ).comp ht) ?_
  let R (G : T3 4) := ∑ i, ∑ a, (G i i a * G a l j - G i l a * G a i j)
  have hR : Continuous R := by unfold R; fun_prop
  have hy0 : Tendsto y L (𝓝 (y x)) := hy.continuousAt.continuousWithinAt
  have he := hc.sub (hy0.mul ((hR.tendsto Γ).comp ht))
  rw [h0, zero_mul, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hg] with z hz
  have hpd (i : Fin 4) : pd i (P i ∘ christ g) z = P₀ i (pd i (christ g) z) := by
    rw [pd, ((P i).hasFDerivAt.comp z (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  rw [← mul_sub]
  congr 1
  simp only [ricci, Matrix.of_apply, riemannUp, Finset.sum_add_distrib, Function.comp_apply,
    R, add_sub_cancel_right, hpd, P₀, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' _ l, ite_eq_left (Finset.mem_univ _)]

lemma sch_ric {g : V 4 → Mat 4 4} {z} (h : IsMetricAt 2 g z) (a : ℝ) :
    (2 : ℝ) • (a • schouten g z) + ((a • schouten g z) * (g z)⁻¹).trace • g z =
      a • ricci g z := by
  have htr : (ricci g z * (g z)⁻¹).trace = scalar g z := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.isSymm.inv.apply i j, mul_comm]
  rw [schouten, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ h.isUnit_det, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  module

lemma kernel {g S : Mat 4 4} (hd : g.det ≠ 0)
    (e : (2 : ℝ) • S + (S * g⁻¹).trace • g = 0) : S = 0 := by
  have ht := congrArg (fun a => (a * g⁻¹).trace) e
  rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, smul_eq_mul] at ht
  rw [show (S * g⁻¹).trace = 0 by linarith, zero_smul, add_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

lemma inv_cont {a : Mat 4 4} (h : a.det ≠ 0) : ContinuousAt Inv.inv a := by
  apply continuousAt_matrix_inv
  rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h

public lemma sch_limit {g : V 4 → Mat 4 4} {Γ : T3 4} {S : Mat 4 4}
    (hy : ContDiffAt ℝ 1 y x) (h0 : y x = 0) (ne : (L).NeBot)
    (hd : ∀ᶠ z in L, IsMetricAt 2 g z)
    (ht : Tendsto (christ g) L (𝓝 Γ))
    (hg : Tendsto g L (𝓝 (g x))) (hu : (g x).det ≠ 0)
    (hc : Tendsto (fun z => y z • schouten g z) L (𝓝 S)) :
    S = 0 := by
  have htr : Continuous (Matrix.trace : Mat 4 4 → ℝ) := by fun_prop
  have hr : Tendsto (fun z => y z • ricci g z) L
      (𝓝 ((2 : ℝ) • S + (S * (g x)⁻¹).trace • g x)) :=
    ((hc.const_smul (2 : ℝ)).add (((htr.tendsto _).comp (hc.mul
      ((inv_cont hu).tendsto.comp hg))).smul hg)).congr' (hd.mono fun z hz => sch_ric hz _)
  apply kernel hu
  ext j l
  have he : Continuous (fun a : Mat 4 4 => a j l) := by fun_prop
  exact ric_limit j l hy h0 ne hd ht ((he.tendsto _).comp hr)

lemma conformal [ConformalAPI] {g h : V 4 → Mat 4 4} {z}
    (hg : IsMetricAt 2 g z) (hh : IsMetricAt 2 h z)
    (hy : ContDiffAt ℝ 2 y z) (hne : y z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, g w = y w ^ 2 • h w)
    (hn : ∑ i, pd i y z * gradUp g y z i = 0)
    (hr : ricci h z = 0) :
    -hessian g y z = y z • schouten g z := by
  have hs : schouten h z = 0 := by simp [schouten, scalar, hr]
  have eq := hg.conformal_schouten hh hy hne he
  rw [hn, zero_smul, sub_zero, hs, zero_sub, smul_neg, pow_two, ← mul_assoc, mul_smul] at eq
  apply smul_right_injective _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne)
  dsimp only
  rw [smul_neg, ← eq, neg_neg]

/-- First derivatives of g have limits, defining function y is C².
Therefore Christoffels and Hessian have limits, and (assuming the
conformal identity) the Hessian limit vanishes. -/
lemma coord_zero {g : V 4 → Mat 4 4} {A : V 4 →L[ℝ] Mat 4 4}
    (hy : ContDiffAt ℝ 2 y x) (h0 : y x = 0) (ne : (L).NeBot)
    (hd : ∀ᶠ z in L, IsMetricAt 2 g z)
    (hA : Tendsto (fderiv ℝ g) L (𝓝 A))
    (hg : Tendsto g L (𝓝 (g x))) (hu : (g x).det ≠ 0)
    (he : ∀ᶠ z in L, -hessian g y z = y z • schouten g z) :
    Tendsto (hessian g y) L (𝓝 0) := by
  let α (i : Fin 4) := A (Pi.single i 1)
  let Γ (i j k : Fin 4) :=
    2⁻¹ * ∑ l, (g x)⁻¹ i l * (α j k l + α k j l - α l j k)
  let H : Mat 4 4 := Matrix.of fun i j =>
    pd i (pd j y) x - ∑ a, Γ a i j * pd a y x
  have hΓ (i j k : Fin 4) : Tendsto (fun z => christ g z i j k) L (𝓝 (Γ i j k)) := by
    have el (p q : Fin 4) : Continuous (fun a : Mat 4 4 => a p q) := by fun_prop
    have ht (p q r : Fin 4) : Tendsto (fun z => pd p g z q r) L (𝓝 (α p q r)) := by
      have ap : Continuous (fun a : V 4 →L[ℝ] Mat 4 4 => a (Pi.single p 1)) := by fun_prop
      exact (((el q r).comp ap).tendsto A).comp hA
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ =>
      Tendsto.mul ?_ (((ht j k l).add (ht k j l)).sub (ht l j k)))
    exact ((el i l).tendsto _).comp ((inv_cont hu).tendsto.comp hg)
  have hΓ' : Tendsto (christ g) L (𝓝 Γ) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (hΓ i j)
  have hp (j : Fin 4) : ContDiffAt ℝ 1 (pd j y) x :=
    (hy.fderiv_right le_rfl).clm_apply contDiffAt_const
  have hH : Tendsto (hessian g y) L (𝓝 H) := by
    suffices Tendsto (fun z i j => hessian g y z i j) L (𝓝 (fun i j => H i j)) from this
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Tendsto.sub ?_ ?_
    · exact (((hp j).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    · exact tendsto_finsetSum _ fun a _ => (hΓ a i j).mul
        (hp a).continuousAt.continuousWithinAt
  have hz := sch_limit (hy.of_le (by decide)) h0 ne hd hΓ' hg hu (hH.neg.congr' he)
  rwa [neg_eq_zero.mp hz] at hH

end

open Lor Coord
variable {N : Mfd 4} {F : Sky N} {g h : Lor N} {P D : Set N}

lemma pd_sky {e : OpenPartialHomeomorph N (V 4)} (he : IsChart N 1 e)
    {z} (hz : z ∈ e.target) (hd : CdAt N line 1 F.Ω (e.symm z)) :
    (fun i => pd i (F.Ω ∘ e.symm) z) =
      (jac (flat 4) N e.symm z)ᵀ *ᵥ F.dΩ (e.symm z) := by
  ext i
  rw [pd, ← mderiv_flat, ← jac_mulVec_line _ 0,
    jac_comp z hd (he.symm_cdAt hz), Matrix.mulVec_single_one]
  rw [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma hess_face [CurvatureAPI] [ConformalAPI]
    (f : F.Frame g h P D) (hp : h.Regular 2 P) (hv : g.RicciFlat 2 P)
    (hs : Sky.Strong h P D) :
    HessZero h P D F.Ω := by
  intro x hx
  obtain ⟨e, he, hx', A, hA, C, hC⟩ := hs x hx
  refine ⟨e, he, hx', ?_⟩
  have he1 : IsChart N 1 e := he.of_le (by decide)
  let y := F.Ω ∘ e.symm
  let L := 𝓝[y ⁻¹' Ioi 0] (e x)
  let U := e.target ∩ e.symm ⁻¹' P
  have t : Tendsto e (𝓝[P] x) L := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt hx').continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx')] with z hz hz'
    change 0 < F.Ω (e.symm (e z))
    rw [e.left_inv hz']
    exact f.Ω_pos hz
  have : (𝓝[P] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (f.dense hx.1)
  have t' : Tendsto e.symm L (𝓝 x) := by
    simpa only [e.left_inv hx'] using
      (e.continuousAt_symm (e.map_source hx')).tendsto.mono_left
        (show L ≤ 𝓝 _ from nhdsWithin_le_nhds)
  have u : ∀ᶠ z in L, z ∈ U := by
    filter_upwards [t' (f.local_mem x hx.1), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (e.open_target.mem_nhds (e.map_source hx'))] with z h hz hz'
    exact ⟨hz', h.2.mpr hz⟩
  have reg := hp.inChartOn he
  let H := (h.inChart e).mat
  have hy : ContDiffAt ℝ 2 y (e x) := (cdAt_iff_contDiffAt (flat 4) line).mp <|
    (f.cd_Ω _ (by rw [e.left_inv hx']; exact hx.1)).comp _ <|
      (he.symm_cdAt (e.map_source hx')).of_le (by decide)
  let S := {z | z ∈ e.target ∧ e.symm z ∈ D}
  have su : U ⊆ S := fun _ hz => ⟨hz.1, f.sub hz.2⟩
  have sx : e x ∈ S := ⟨e.map_source hx', by rw [e.left_inv hx']; exact hx.1⟩
  refine Tendsto.comp (g := hessian H y)
    (coord_zero (A := A (e x)) hy ?_ t.neBot ?_ ?_ ?_ ?_ ?_) t
  · rw [show y = F.Ω ∘ e.symm from rfl, Function.comp_apply, e.left_inv hx']
    exact f.Ω_eq_zero hx
  · exact u.mono fun _ hz => reg.isMetricAt_flat hz
  · have b : Tendsto (fun z => C * √‖z - e x‖) L (𝓝 0) := by
      have tz : Tendsto (fun z => z) L (𝓝 (e x)) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((tz.sub_const (e x)).norm.sqrt.const_mul C)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ =>
      norm_nonneg _) (u.mono fun z hz => ?_) b)
    rw [show fderiv ℝ H z = A z from ((hA z (su hz)).hasFDerivAt
      (mem_of_superset (reg.isOpen.mem_nhds hz) su)).fderiv]
    exact hC z (su hz) _ sx
  · exact ((hA _ sx).continuousWithinAt).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset u su)))
  · exact (inChart_good he1 hx' (f.good.good x hx.1)).det_ne
  · have ts : Tendsto e.symm L (𝓝[D] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨t', u.mono fun _ hz => f.sub hz.2⟩
    filter_upwards [u, ts (f.optical x hx),
      (hy.eventually (by decide)).filter_mono nhdsWithin_le_nhds] with z hz hopt hz'
    have vac := hv.inChartOn le_rfl he
    refine conformal (reg.isMetricAt_flat hz) (vac.isMetricAt_flat hz)
      hz' (f.Ω_pos hz.2).ne' ?_ ?_ ((ricciFlat_flat.mp vac).2 z hz)
    · filter_upwards [reg.isOpen.mem_nhds hz] with w hw
      change pull (h.mat (e.symm w)) _ = _
      rw [f.conformal _ hw.2, smul_pull]
      rfl
    · change bil (pull (h.mat (e.symm z)) _)⁻¹ (fun i => pd i (F.Ω ∘ e.symm) z)
        (fun i => pd i (F.Ω ∘ e.symm) z) = 0
      rw [pd_sky he1 hz.1 ((f.cd_Ω _ (f.sub hz.2)).of_le (by decide)),
        bil_inv_pull _ (he1.det_jac_symm_ne hz.1)]
      exact hopt

public theorem makeHessAPI [CurvatureAPI] [ConformalAPI] : HessAPI where
  zero f collar := hess_face f collar.regular_h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Plus.makeHessAPI

/-! ## The wave operator

Under just the Wide tangential bounds we still have vanishing of
the *trace* (normalized divergence). This is the trace of the
Hessian on the screen. The latter reads off the Lie derivative
of the angular metric; it has zero limit by the Sky estimates.
-/

namespace Screen

local notation "axis" i:max => (Pi.single i 1 : V 4)

public structure Potential (g : V 4 → Mat 4 4) (y : V 4 → ℝ) (X : V 4 → V 4) (z : V 4) : Prop where
  hg : IsMetricAt 1 g z
  hy : ContDiffAt ℝ 2 y z
  hd : DifferentiableAt ℝ X z
  gradient : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ y w v = bil (g w) (X w) v

structure Opt (g : V 4 → Mat 4 4) (y : V 4 → ℝ) (X : V 4 → V 4) (z : V 4) : Prop
    extends Potential g y X z where
  null : ∀ᶠ w in 𝓝 z, bil (g w) (X w) (X w) = 0

section
variable [CurvatureAPI]
variable {g : V 4 → Mat 4 4} {y : V 4 → ℝ} {X : V 4 → V 4} {z : V 4}

lemma Potential.hess (h : Potential g y X z) (i j : Fin 4) :
    hessian g y z i j =
      bil (g z) (christApply g z (axis i) (X z) + pd i X z) (axis j) := by
  have e : pd j y =ᶠ[𝓝 z] fun w => bil (g w) (X w) (axis j) :=
    h.gradient.mono fun _ t => t _
  have r := h.gradient.self_of_nhds (christApply g z (axis i) (axis j))
  simp only [fderiv_apply_eq_sum_pd, christApply_single, smul_eq_mul] at r
  rw [hessian, Matrix.of_apply, r, e.pd_eq,
    pd_bil (h.hg.contDiffAt.differentiableAt one_ne_zero) h.hd (differentiableAt_const _),
    pd_const, bil_zero_right, add_zero]
  rw [show pd i g z = fderiv ℝ g z (axis i) from rfl, h.hg.bil_fderiv, bil_add_left]
  abel

lemma Opt.zero (h : Opt g y X z) (i : Fin 4) :
    ∑ j, X z j * hessian g y z i j = 0 := by
  simp only [h.hess]
  simp_rw [bil_comm h.hg.isSymm _ (axis _), bil_single_left]
  change bil (g z) (X z) _ = 0
  have e := (show (fun w => bil (g w) (X w) (X w)) =ᶠ[𝓝 z] fun _ => 0 from h.null).pd_eq (i := i)
  rw [pd_const, pd_bil (h.hg.contDiffAt.differentiableAt one_ne_zero) h.hd h.hd,
    show pd i g z = fderiv ℝ g z (axis i) from rfl, h.hg.bil_fderiv,
    bil_comm h.hg.isSymm _ (X z), bil_comm h.hg.isSymm (pd i X z)] at e
  rw [bil_add_right]
  linarith

lemma Potential.symm (h : Potential g y X z) (i j : Fin 4) :
    hessian g y z i j = hessian g y z j i := by
  simp only [hessian, Matrix.of_apply]
  rw [pd_comm h.hy i j]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [h.hg.christ_symm a i j]

public lemma Potential.lie (h : Potential g y X z) (i j : Fin 4) :
    2 * hessian g y z i j = fderiv ℝ g z (X z) i j +
      bil (g z) (pd i X z) (axis j) + bil (g z) (pd j X z) (axis i) := by
  rw [two_mul]
  nth_rw 2 [h.symm i j]
  rw [h.hess i j, h.hess j i, ← bil_single (fderiv ℝ g z (X z)), h.hg.bil_fderiv,
    h.hg.christApply_symm (axis i) (X z), h.hg.christApply_symm (axis j) (X z),
    bil_add_left, bil_add_left,
    bil_comm h.hg.isSymm (christApply g z (X z) (axis j)) (axis i)]
  abel

/-- If inverse metric has the form a (e₀⊗X + X⊗e₀) + R with R restricted
to angular indices (2, 3), only the angular block of H contributes to
the trace: the contraction with X vanishes. -/
lemma Opt.trace (h : Opt g y X z) (a : ℝ)
    (t : ∀ i, ∀ j : Fin 4, j = 0 ∨ j = 1 →
      (g z)⁻¹ i j = (axis 0) i * a * X z j + (axis 0) j * a * X z i) :
    ((g z)⁻¹ * hessian g y z).trace =
      ∑ i : Fin 2, ∑ j : Fin 2, (g z)⁻¹ i.succ.succ j.succ.succ *
        hessian g y z i.succ.succ j.succ.succ := by
  let H := hessian g y z
  let A (i j : Fin 4) := (axis 0) i * a * X z j
  let R i j := (g z)⁻¹ i j - A i j - A j i
  have l : ∑ i, ∑ j, A i j * H i j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [A, mul_assoc, ← Finset.mul_sum, H, h.zero, mul_zero]
  have r : ∑ i, ∑ j, A j i * H i j = 0 := by
    rw [Finset.sum_comm, ← l]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (h.symm j i)
  have eq : ((g z)⁻¹ * H).trace = ∑ i, ∑ j, R i j * H i j := by
    simp only [R, sub_mul, Finset.sum_sub_distrib, l, r, sub_zero, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (h.symm j i)
  have c (i j : Fin 4) (hj : j = 0 ∨ j = 1) : R i j = 0 := by
    unfold R A; rw [t i j hj]; abel
  have c' (i j : Fin 4) (hj : j = 0 ∨ j = 1) : R j i = 0 := by
    rw [← c i j hj]
    unfold R; rw [h.hg.isSymm.inv.apply i j]; abel
  have sum (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + ∑ i : Fin 2, f i.succ.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rfl
  rw [eq, sum]
  simp only [c' _ _ (.inl rfl), c' _ _ (.inr rfl), zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum, c _ _ (.inl rfl), c _ _ (.inr rfl), zero_mul, zero_mul, zero_add, zero_add]
  simp [R, A, H]

end
open Far

/-! Specialize to the stereo chart, using the shape of the metric.
`base` is the normalized null generator and `normal` the actual gradient. -/

def weight (c : ℝ) (z : V 4) := Real.exp (z 1) / c
def alpha (g : V 4 → Mat 4 4) (c : ℝ) (z : V 4) := weight c z / f (g z)
def base (g : V 4 → Mat 4 4) (z : V 4) := tx (-z 0) (tx 1 (bsh (g z)))
def normal (g : V 4 → Mat 4 4) (c : ℝ) (z : V 4) := alpha g c z • base g z

structure Stereo (g : V 4 → Mat 4 4) (y : V 4 → ℝ) (c : ℝ) (z : V 4) : Prop where
  hg : IsMetricAt 1 g z
  hc : 0 < c
  shape : ∀ᶠ w in 𝓝 z, Shape (g w) (w 0)
  eq : y =ᶠ[𝓝 z] fun w => weight c w * w 0
  shift : DifferentiableAt ℝ (bsh ∘ g) z

variable {g : V 4 → Mat 4 4} {y : V 4 → ℝ} {z : V 4} {c : ℝ}

lemma base_pair (h : Shape (g z) (z 0)) (v : V 4) :
    bil (g z) (base g z) v = f (g z) * (v 0 + z 0 * v 1) := by
  rw [h.bil_eq, base, form, sp_tx, sp_tx]
  change _ * (1 * _ + (-z 0 + z 0 * 1) * v 1) + bil _ (_ - (1 : ℝ) • _) _ = _
  rw [one_mul, mul_one, neg_add_cancel, zero_mul, add_zero, one_smul, sub_self,
    bil_zero_left, add_zero]

lemma pairing (h : Shape (g z) (z 0)) (c : ℝ) (v : V 4) :
    bil (g z) (normal g c z) v = weight c z * (v 0 + z 0 * v 1) := by
  rw [normal, bil_smul_left, base_pair h, alpha, ← mul_assoc, div_mul_cancel₀ _ h.f_pos.ne']

lemma Stereo.scale (s : Stereo g y c z) : DifferentiableAt ℝ (alpha g c) z := by
  have h1 : DifferentiableAt ℝ (weight c) z := by unfold weight; fun_prop
  have h2 : DifferentiableAt ℝ (fun w => f (g w)) z :=
    (s.hg.contDiffAt.differentiableAt one_ne_zero).matrix_elem 0 1
  unfold alpha
  simp only [div_eq_mul_inv]
  refine h1.mul (h2.inv ?_)
  exact s.shape.self_of_nhds.f_pos.ne'

lemma Stereo.vector (s : Stereo g y c z) : DifferentiableAt ℝ (base g) z :=
  ((differentiableAt_apply 0 z).neg).tx ((differentiableAt_const _).tx s.shift)

lemma Stereo.opt (s : Stereo g y c z) : Opt g y (normal g c) z := by
  refine ⟨⟨s.hg, ?_, s.scale.smul s.vector, ?_⟩, ?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ s.eq
    unfold weight; fun_prop
  · filter_upwards [s.eq.eventuallyEq_nhds, s.shape] with w hw h v
    rw [hw.fderiv_eq, pairing h]
    unfold weight
    simp only [div_eq_mul_inv]
    rw [(((((hasFDerivAt_apply (𝕜 := ℝ) 1 w).exp).mul_const c⁻¹).fun_mul
      (hasFDerivAt_apply 0 w))).fderiv]
    simp
    ring
  · filter_upwards [s.shape] with w h
    rw [pairing h]
    change weight c w * (alpha g c w * (-w 0) + w 0 * (alpha g c w * 1)) = 0
    ring

lemma zero_pair (h : Shape (g z) (z 0)) (v : V 4) :
    bil (g z) (axis 0) v = f (g z) * v 1 := by
  simp [h.bil_eq, form, sp_single_zero, bil_zero_left]

lemma Stereo.column (s : Stereo g y c z) (i j : Fin 4) (hj : j = 0 ∨ j = 1) :
    (g z)⁻¹ i j =
      (axis 0) i * (weight c z)⁻¹ * normal g c z j +
      (axis 0) j * (weight c z)⁻¹ * normal g c z i := by
  let v := (g z)⁻¹ *ᵥ (axis i)
  have eq (w) : bil (g z) w v = w i := by
    rw [bil, show g z *ᵥ v = axis i by
      unfold v; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ s.hg.isUnit_det,
        Matrix.one_mulVec]]
    simp
  have h := s.shape.self_of_nhds
  rw [show (g z)⁻¹ i j = v j by
        unfold v; rw [Matrix.mulVec_single_one]; exact s.hg.isSymm.inv.apply j i,
    ← eq (axis 0), ← eq (normal g c z), pairing h, zero_pair h, normal, Pi.smul_apply,
    smul_eq_mul, alpha]
  have hw : weight c z ≠ 0 := (div_pos (Real.exp_pos _) s.hc).ne'
  rcases hj with rfl|rfl
  · rw [show base g z 0 = -z 0 from rfl, Pi.single_eq_same]
    field_simp [hw, h.f_pos.ne']
    ring
  · rw [show base g z 1 = 1 from rfl, Pi.single_eq_of_ne (by decide), zero_mul,
      zero_mul, add_zero]
    field_simp [hw, h.f_pos.ne']

lemma ang0 (i : Fin 2) : (axis i.succ.succ) 0 = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm _

lemma ang1 (i : Fin 2) : (axis i.succ.succ) 1 = 0 :=
  Pi.single_eq_of_ne (by fin_cases i <;> decide) _

lemma ang_vec (i : Fin 2) : tx 0 (tx 0 (Pi.single i 1)) = axis i.succ.succ := by
  have h := tx_sp (axis i.succ.succ)
  rw [ang0, sp_single_succ] at h
  have k := tx_sp (Pi.single i.succ 1)
  rw [Pi.single_eq_of_ne (show 0 ≠ i.succ by exact (Fin.succ_ne_zero _).symm), sp_single_succ] at k
  rw [k, h]

def shiftPd (g : V 4 → Mat 4 4) (z) (i : Fin 2) := pd i.succ.succ (bsh ∘ g) z

lemma Stereo.angular (s : Stereo g y c z) (i j : Fin 2) :
    bil (g z) (pd i.succ.succ (normal g c) z) (axis j.succ.succ) =
      alpha g c z * bil (σ (g z)) (shiftPd g z i) (Pi.single j 1) := by
  have h := s.shape.self_of_nhds
  have e : pd i.succ.succ (base g) z = tx 0 (tx 0 (shiftPd g z i)) := by
    change pd _ (fun z => tx ((-(fun u : V 4 => u 0)) z) (tx 1 ((bsh ∘ g) z))) _ = _
    rw [pd_tx ((differentiableAt_apply 0 z).neg) ((differentiableAt_const _).tx s.shift),
      pd_tx (differentiableAt_const _) s.shift, pd_const, pd_neg, pd_proj,
      ite_eq_right (by exact (Fin.succ_ne_zero _).symm), neg_zero]
    rfl
  rw [show normal g c = alpha g c • base g from rfl, pd_smul s.scale s.vector, bil_add_left,
    bil_smul_left, base_pair h, bil_smul_left, e, h.bil_eq, form, sp_tx, sp_tx, ang0, ang1,
    sp_single_succ, sp_single_succ]
  change _ + _ * (_ * ((0 : ℝ) * _ + _ * 0) + bil _ (_ - (0 : ℝ) • _) _) = _
  simp

def sigmaMap : Mat 4 4 →L[ℝ] Mat 2 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := σ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma Stereo.shape_base (s : Stereo g y c z) (i j : Fin 2) :
    fderiv ℝ g z (base g z) i.succ.succ j.succ.succ =
      bil (fderiv ℝ (σ ∘ g) z (tx 0 (tx 1 (bsh (g z))))) (Pi.single i 1) (Pi.single j 1) -
        z 0 * pd 0 g z i.succ.succ j.succ.succ := by
  have h : base g z = tx 0 (tx 1 (bsh (g z))) - z 0 • axis 0 := by
    ext k
    cases k using Fin.cases <;> simp [base]
  rw [bil_single, show σ ∘ g = sigmaMap ∘ g from rfl,
    (sigmaMap.hasFDerivAt.comp z
      (s.hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).fderiv, h,
    map_sub, map_smul]
  rfl

/-- Angular block of the Hessian via Lie derivative; `Far.lie` lacks
the transport term from the (-Y) component in the base flow. -/
lemma Stereo.screen [CurvatureAPI] (s : Stereo g y c z) (i j : Fin 2) :
    hessian g y z i.succ.succ j.succ.succ = alpha g c z *
      (lie g z (Pi.single i 1) (Pi.single j 1) - z 0 * pd 0 g z i.succ.succ j.succ.succ) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_comm, s.opt.lie, s.angular, s.angular, normal, map_smul, Matrix.smul_apply,
    smul_eq_mul, s.shape_base, lie, ang_vec, ang_vec]
  have hs : (σ (g z)).IsSymm := by
    ext a b
    exact s.hg.isSymm.apply _ _
  rw [bil_comm hs (shiftPd g z j)]
  unfold shiftPd pd
  ring

lemma trace_limit [CurvatureAPI] {C : ℝ} {p : V 4} (hp : p 0 = 0)
    (hg : ContinuousWithinAt g {z | 0 < z 0} p)
    (hd : (g p).det ≠ 0) (hf : f (g p) ≠ 0)
    (hs : ∀ᶠ z in 𝓝[{z | 0 < z 0}] p,
      Stereo g y c z ∧ √(z 0) * ‖pd 0 g z‖ ≤ C)
    (hl : ∀ v w, Tendsto (fun z => lie g z v w) (𝓝[{z | 0 < z 0}] p) (𝓝 0)) :
    Tendsto (fun z => ((g z)⁻¹ * hessian g y z).trace) (𝓝[{z | 0 < z 0}] p) (𝓝 0) := by
  let L := 𝓝[{z | 0 < z 0}] p
  have d (i j : Fin 4) : Tendsto (fun z => z 0 * pd 0 g z i j) L (𝓝 0) := by
    have t : Tendsto (fun z => √(z 0)) L (𝓝 0) := by
      simpa [hp] using ((continuous_apply (0 : Fin 4)).sqrt.tendsto p).mono_left
        (show L ≤ 𝓝 p from nhdsWithin_le_nhds)
    refine squeeze_zero_norm' ?_ (show Tendsto (fun z => √(z 0) * C) L (𝓝 0) by
      simpa using t.mul_const C)
    filter_upwards [hs, self_mem_nhdsWithin] with z hz (h : 0 < z 0)
    rw [norm_mul, Real.norm_of_nonneg h.le]
    nth_rw 1 [← Real.mul_self_sqrt h.le, mul_assoc]
    gcongr
    exact le_trans (mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm _)
      (Real.sqrt_nonneg _)) hz.2
  have a : Tendsto (alpha g c) L (𝓝 (alpha g c p)) :=
    ((show Continuous (weight c) by unfold weight; fun_prop).continuousWithinAt).div
      (((show Continuous f by unfold f; fun_prop).tendsto _).comp hg) hf
  have b (i j : Fin 2) : Tendsto (fun z => (g z)⁻¹ i.succ.succ j.succ.succ *
      hessian g y z i.succ.succ j.succ.succ) L (𝓝 0) := by
    have e := (a.mul ((hl (Pi.single i 1) (Pi.single j 1)).sub (d i.succ.succ j.succ.succ))).div_const 2
    have t : Continuous (fun G : Mat 4 4 => G i.succ.succ j.succ.succ) := by fun_prop
    have r := ((t.tendsto _).comp ((inv_cont hd).tendsto.comp hg)).mul e
    rw [sub_zero, mul_zero, zero_div, mul_zero] at r
    refine r.congr' (hs.mono fun z hz => ?_)
    exact congrArg (_ * ·) (hz.1.screen i j).symm
  have t := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => b i j
  simp only [Finset.sum_const_zero] at t
  exact t.congr' (hs.mono fun z hz => (hz.1.opt.trace _ hz.1.column).symm)

end Screen

/-! ## Tangential bounds and patch chart -/

namespace Patch

def L (a : V 3) : Filter (V 4) := 𝓝[{z | 0 < z 0}] (tx 0 a)

lemma tSp (a : V 3) : Tendsto sp (𝓝 (tx (0 : ℝ) a)) (𝓝 a) := by
  simpa only [sp_tx] using continuous_sp.tendsto (tx (0 : ℝ) a)

lemma tProd (a : V 3) : Tendsto (fun z => (z 0, sp z)) (L a)
    (𝓝[>] 0 ×ˢ 𝓝 a) :=
  (tendsto_nhdsWithin_iff.mpr ⟨(continuous_apply 0).continuousWithinAt,
    self_mem_nhdsWithin⟩).prodMk ((tSp a).mono_left nhdsWithin_le_nhds)

lemma slice_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : V 4 → E} {z} (h : DifferentiableAt ℝ K z) (v : V 3) :
    fderiv ℝ K z (tx 0 v) = fderiv ℝ (K ∘ tx (z 0)) (sp z) v := by
  have ht : DifferentiableAt ℝ (tx (z 0)) (sp z) :=
    (differentiableAt_const _).tx differentiableAt_id
  rw [fderiv_comp _ (by rwa [tx_sp]) ht,
    tx_sp, ContinuousLinearMap.comp_apply, ← jacmat_mulVec, jacmat_tx_mulVec]

lemma horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → V 3 → E} {a : V 3} {f : V 3 → E} {C : ℝ}
    (h : TendsCAt 1 (𝓝[>] 0) F f a) (hc : ‖fderiv ℝ f a‖ < C) :
    ∃ U ∈ L a, ∀ y ∈ U, ∀ z ∈ U, y 0 = z 0 →
      ‖F (y 0) (sp y) - F (z 0) (sp z)‖ ≤ C * ‖y - z‖ ∧
      ‖fderiv ℝ (F (y 0)) (sp y)‖ ≤ C := by
  obtain ⟨U, hU, S, hS, t⟩ := mem_prod_iff.mp ((h.eventually_contDiffAt le_rfl (by decide)).and
    ((h.tendsto_fderiv le_rfl).norm.eventually (ge_mem_nhds hc)))
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨_, inter_mem ((tProd a).fst hU) ((tProd a).snd (Metric.ball_mem_nhds a hr)), ?_⟩
  intro y hy z hz e
  rw [← e]
  have t' w (hw : w ∈ Metric.ball a r) :
      ContDiffAt ℝ 1 (F (y 0)) w ∧ ‖fderiv ℝ (F (y 0)) w‖ ≤ C :=
    t (a := (y 0, w)) ⟨hy.1, sub hw⟩
  refine ⟨((convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (t' w hw).1.differentiableAt one_ne_zero) (fun w hw => (t' w hw).2)
    hz.2 hy.2).trans ?_, (t' _ hy.2).2⟩
  rw [← sp_sub]
  exact mul_le_mul_of_nonneg_left (norm_sp_le _) ((norm_nonneg _).trans hc.le)

/-- Tangential bounds by C² convergence along slices. -/
lemma lateral {K : V 4 → Mat 4 4} {a : V 3} {k : V 3 → Mat 4 4}
    (h : TendsCAt 2 (𝓝[>] 0) (fun y => K ∘ tx y) k a)
    (hd : ∀ᶠ z in L a, DifferentiableAt ℝ K z) :
    Tangential K (tx 0 a) := by
  let K₁ y := fderiv ℝ (K ∘ tx y)
  let k₁ := fderiv ℝ k
  have h₁ : TendsCAt 1 (𝓝[>] 0) K₁ k₁ a := h.fderiv_right le_rfl
  obtain ⟨C, hc, hc'⟩ := exists_gt (max ‖k₁ a‖ ‖fderiv ℝ k₁ a‖) |>.imp (fun _ => max_lt_iff.mp)
  have hc0 := (norm_nonneg _).trans hc.le
  obtain ⟨U, hU, a₀⟩ := horizontal (h.of_le (by decide)) hc
  obtain ⟨S, hS, a₁⟩ := horizontal h₁ hc'
  obtain ⟨W, hW, t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hd.and (show ∀ᶠ z in L a, z ∈ U ∩ S from inter_mem hU hS))
  refine ⟨W, hW, C, ?_⟩
  intro y hy z hz hyp e
  obtain ⟨dy, yU, yS⟩ := t ⟨hy, hyp⟩
  obtain ⟨dz, zU, zS⟩ := t ⟨hz, hyp.trans_eq e⟩
  obtain ⟨val, der⟩ := a₀ y yU z zU e
  simp only [Function.comp_apply, tx_sp] at val
  refine ⟨val, fun v hv => ?_⟩
  have h0 : tx 0 (sp v) = v := by rw [← hv, tx_sp]
  have t₀ := slice_deriv dy (sp v)
  have t₁ := slice_deriv dz (sp v)
  rw [h0] at t₀ t₁
  rw [t₀, t₁, ← sub_apply]
  exact ⟨(ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul der (norm_sp_le _) (norm_nonneg _) hc0),
    (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul (a₁ y yS z zS e).1 (norm_sp_le _)
      (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)))⟩

lemma tangent_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : V 3} {K : V 4 → E} {k : V 3 → E}
    (h : TendsCAt 2 (𝓝[>] 0) (fun y => K ∘ tx y) k a)
    (hd : ∀ᶠ z in L a, DifferentiableAt ℝ K z)
    {v : V 4 → V 3} {w : V 3} (hv : Tendsto v (L a) (𝓝 w)) :
    Tendsto (fun z => fderiv ℝ K z (tx 0 (v z))) (L a) (𝓝 (fderiv ℝ k a w)) := by
  have t := (h.tendsto_fderiv (by decide)).comp (tProd a)
  exact ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (t.prodMk_nhds hv)).congr' (hd.mono fun _ hz => (slice_deriv hz _).symm)

open Far Far.SkyChart

lemma lie_limit {a : V 3} {K : V 4 → Mat 4 4} {k : V 3 → Mat 4 4}
    (h : TendsCAt 2 (𝓝[>] 0) (fun y => K ∘ tx y) k a)
    (hk : Tendsto K (L a) (𝓝 (k a)))
    (hd : ∀ᶠ z in L a, DifferentiableAt ℝ K z)
    (hb : ∀ᶠ z in L a, DifferentiableAt ℝ (bsh ∘ K) z)
    (hu : (σ (k a)).det ≠ 0)
    (v w : V 2)
    (hz : bil (fderiv ℝ (σ ∘ k) a (tx 1 (bsh (k a)))) v w +
      bil (σ (k a)) (fderiv ℝ (bsh ∘ k) a (tx 0 v)) w +
      bil (σ (k a)) v (fderiv ℝ (bsh ∘ k) a (tx 0 w)) = 0) :
    Tendsto (fun z => lie K z v w) (L a) (𝓝 0) := by
  have B := cd_bsh (k := 2) hu
  have S := cd_σ (k := 2)
  have ds := tangent_limit (K := σ ∘ K) (h.post S.contDiffAt)
    (hd.mono fun z dz => (S.contDiffAt.differentiableAt (by decide)).comp z dz)
    ((txCLE 2).continuous.continuousAt.tendsto.comp ((tendsto_const_nhds (x := 1)).prodMk_nhds
      (B.continuousAt.tendsto.comp hk)))
  have s := S.continuous.continuousAt.tendsto.comp hk
  have b (v : V 2) := tangent_limit (K := bsh ∘ K) (h.post B) hb
    (tendsto_const_nhds (x := tx 0 v))
  rw [← hz]
  exact (((ds.bil tendsto_const_nhds tendsto_const_nhds).add
    (s.bil (b v) tendsto_const_nhds)).add (s.bil tendsto_const_nhds (b w)))

def Bound (K : V 4 → Mat 4 4) (p : V 4) : Prop :=
  ∃ C, ∀ᶠ z in 𝓝 p, 0 < z 0 → ∀ v, √(z 0) * ‖fderiv ℝ K z v‖ ≤ C * ‖v‖

def wave (K : V 4 → Mat 4 4) (y : V 4 → ℝ) (z : V 4) : ℝ :=
  ((K z)⁻¹ * hessian K y z).trace

lemma bound_of_half {K : V 4 → Mat 4 4} {p} (hp : p 0 = 0)
    (h : Sky.HalfAt true (ContinuousLinearMap.proj 0) K p) : Bound K p := by
  obtain ⟨C, hc, h⟩ := h.bound
  refine ⟨2*C, ?_⟩
  have hs : √(p 0) < 1 := by rw [hp, Real.sqrt_zero]; exact zero_lt_one
  filter_upwards [h, (continuous_apply 0).sqrt.continuousAt (ge_mem_nhds hs)]
    with z hz (hle : √(z 0) ≤ 1) hpos v
  have t := (hz hpos.ne').2 v
  simp only [Sky.cost, ContinuousLinearMap.proj_apply, Sky.scale, ↓reduceIte,
    abs_of_pos hpos] at t
  have hv : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  calc
    _ ≤ √(z 0) * (C * (‖v‖ + |v 0| / √(z 0))) :=
      mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg _)
    _ = C * (√(z 0) * ‖v‖ + |v 0|) := by
      rw [mul_left_comm, mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
    _ ≤ C * (1 * ‖v‖ + ‖v‖) := by gcongr
    _ = _ := by ring

lemma pos_eq {h : V 4 → Mat 4 4} (b : Bool) {z : V 4} (hz : 0 < z 0) :
    localMetric b (hExt h) z = localMetric b h z := by
  unfold localMetric Coord.pullback
  rw [hExt_pos (by rwa [stereo_zero])]

variable {G T C c : ℝ} {H : V 4 → Mat 4 4}

/-- Assemble the properties locally in a stereo patch, using convergence
and the boundary Lie transport from Far.Trace. -/
lemma coords [CurvatureAPI] (est : SkyEst (2 + 1) H G T C) (hc : 0 < c)
    {K : V 4 → Mat 4 4} {y : V 4 → ℝ} {b : Bool} {a : V 3}
    (ha : InPatch T a)
    (eqK : K =ᶠ[𝓝 (tx 0 a)] localMetric b (hExt H))
    (eqy : y =ᶠ[𝓝 (tx 0 a)] fun z => Screen.weight c z * z 0)
    (hd : (K (tx 0 a)).det ≠ 0)
    (hm : ∀ᶠ z in L a, IsMetricAt 1 K z) :
    Bound K (tx 0 a) ∧ ContDiffWithinAt ℝ 1 K {z | z 0 = 0} (tx 0 a) ∧
      Tangential K (tx 0 a) ∧ Tendsto (wave K y) (L a) (𝓝 0) := by
  have half := (est.half_localMetric b (by decide) ha).congr eqK
  have t : TendsCAt 2 (𝓝[>] 0) (fun Y => K ∘ tx Y) (boundary b H) a := by
    refine (est.boundary_tends b ha).congr ?_ .rfl
    have r : Tendsto (fun z : ℝ × V 3 => tx z.1 z.2) (𝓝[>] 0 ×ˢ 𝓝 a) (𝓝 (tx 0 a)) :=
      ((txCLE 3).continuous.tendsto (0, a)).mono_left (by
        rw [nhds_prod_eq]
        exact prod_mono nhdsWithin_le_nhds le_rfl)
    filter_upwards [r.eventually eqK, tendsto_fst self_mem_nhdsWithin] with z hz hpos
    exact (hz.trans (pos_eq b hpos)).symm
  have d := hm.mono fun z hz => hz.contDiffAt.differentiableAt one_ne_zero
  have v : K (tx 0 a) = boundary b H a :=
    eqK.eq_of_nhds.trans (est.at_face b ha)
  have sh : ∀ᶠ z in L a, Shape (K z) (z 0) := by
    filter_upwards [eqK.filter_mono nhdsWithin_le_nhds,
      (tProd a).snd.eventually ha.eventually, (tProd a).fst.eventually est.evt_height]
      with z eq hz hz'
    rw [eq, pos_eq b hz'.1]
    simpa only [tx_sp] using est.shape b hz' hz
  have shift : ∀ᶠ z in L a, DifferentiableAt ℝ (bsh ∘ K) z := by
    filter_upwards [d, sh] with z dz sz
    exact ((cd_bsh sz.posDef.det_ne).differentiableAt one_ne_zero).comp z dz
  have bound := bound_of_half rfl half
  refine ⟨bound, ?_, lateral t d, ?_⟩
  · have cd : ContDiffAt ℝ 1 (boundary b H ∘ sp) (tx (0 : ℝ) a) :=
      ((show ContDiffAt ℝ 2 (boundary b H) (sp (tx (0 : ℝ) a)) from
        (sp_tx ..).symm ▸ t.contDiffAt).of_le (by decide)).comp _ contDiff_sp.contDiffAt
    apply cd.contDiffWithinAt.congr_of_eventuallyEq _ (by simpa)
    filter_upwards [eqK.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      ((tSp a).eventually ha.eventually).filter_mono nhdsWithin_le_nhds]
      with z eq (hz : z 0 = 0) hz'
    exact eq.trans (by simpa only [← hz, tx_sp, Function.comp_apply] using est.at_face b hz')
  · obtain ⟨C', hd'⟩ := bound
    refine Screen.trace_limit (C := C') (c := c) rfl half.cont.continuousWithinAt hd
      (by rw [v]; exact (est.boundary_shape b ha).f_pos.ne') ?_ ?_
    · have ev : ∀ᶠ z in L a, ∀ᶠ w in 𝓝 z, Shape (K w) (w 0) := by
        obtain ⟨U, hU, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp sh
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hU)]
          with z (hz : 0 < z 0) uz
        exact mem_of_superset (inter_mem uz ((continuous_apply 0).continuousAt
          (lt_mem_nhds hz))) s
      filter_upwards [hm, shift, eqy.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds,
          ev, hd'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with z mz s eq sh d hz
      refine ⟨⟨mz, hc, sh, eq, s⟩, ?_⟩
      simpa [pd, Pi.norm_single] using d hz (Pi.single 0 1)
    · exact fun _ _ => lie_limit t (by rw [← v]; exact half.cont.continuousWithinAt)
        d shift (est.boundary_det b ha) _ _ (est.boundary_lie b (by decide) ha _ _)

lemma as_chart (f : OpenPartialHomeomorph (V 4) N) {z} (hz : z ∈ f.source)
    (hd : ∀ᶠ w in 𝓝 z, CdAt (flat 4) N 3 f w ∧ (jac (flat 4) N f w).det ≠ 0) :
    ∃ e, IsChart N 3 e ∧ z ∈ e.target ∧ ⇑e.symm = f := by
  obtain ⟨U, sub, o, hz'⟩ := mem_nhds_iff.mp hd
  let f' := f.restr U
  have s : f'.source = f.source ∩ U := f.restr_source' U o
  have d (w) (hw : w ∈ f'.source) :
      CdAt (flat 4) N 3 f' w ∧ (jac (flat 4) N f' w).det ≠ 0 :=
    sub (show w ∈ U from (show w ∈ f.source ∩ U from s ▸ hw).2)
  refine ⟨f'.symm, ⟨?_, ?_⟩, show z ∈ f'.source from s.symm ▸ ⟨hz, hz'⟩, rfl⟩
  · intro x hx
    obtain ⟨cd, det⟩ := d _ (f'.map_target hx)
    exact (cdAt_symm (M := flat 4) (N := N) (k := 3) f' (by decide) hx cd det).mono (subset_univ _)
  · exact fun w hw => (d w hw).1.mono (subset_univ _)

/-- Use stereo coordinates as an actual chart on the ambient manifold. -/
lemma patch_chart {j}
    (s : FramePatch H T c j g h F.Ω P D)
    {x} (hx : x ∈ D \ P) :
    ∃ b a, InPatch T a ∧ ∃ e, IsChart N 3 e ∧ x ∈ e.source ∧ e x = tx 0 a ∧
      (h.inChart e).mat =ᶠ[𝓝 (e x)] localMetric b (hExt H) ∧
      F.Ω ∘ e.symm =ᶠ[𝓝 (e x)] fun z => Screen.weight c z * z 0 := by
  obtain ⟨u, hu, rfl⟩ := s.image.symm ▸ hx
  obtain ⟨b, a, ha, rfl⟩ := SkyEst.cover_face hu
  let p := tx (0 : ℝ) a
  let f := (stereoHomeo b).trans j
  have iso := (contDiff_stereo (k := 3) b).continuous.tendsto p |>.eventually (s.iso _ hu)
  have cd (z) : CdAt (flat 4) (flat 4) 3 (stereo b) z :=
    (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (contDiff_stereo b).contDiffAt
  have jc (z) (hz : CdAt (flat 4) N 3 j (stereo b z)) :
      jac (flat 4) N f z = jac (flat 4) N j (stereo b z) * jacmat (stereo b) z :=
    jac_comp (M := flat 4) (N := flat 4) (P := N) (f := stereo b) (g := j) z
      (hz.of_le (by decide)) ((cd z).of_le (by decide))
  obtain ⟨e, he, hp, eq⟩ := as_chart f (z := p) ⟨mem_univ _, s.source hu⟩ (iso.mono fun z hz =>
    ⟨CdAt.comp (M := flat 4) (N := flat 4) (P := N) (f := stereo b) (g := j) z hz.1 (cd z), by
      rw [jc z hz.1, Matrix.det_mul]; exact mul_ne_zero hz.2.1 (det_stereo_ne b z)⟩)
  refine ⟨b, a, ha, e, he, ?_⟩
  rw [show j (stereo b (tx 0 a)) = e.symm p by rw [eq]; rfl, e.right_inv hp]
  refine ⟨e.map_target hp, rfl, iso.mono fun z hz => ?_, iso.mono fun z hz => ?_⟩
  · change pull (h.mat (e.symm z)) (jac (flat 4) N e.symm z) = localMetric b (hExt H) z
    have t : pull (h.mat (f z)) (jac (flat 4) N j (stereo b z)) =
        hExt H (stereo b z) := congrArg Cone.g hz.2.2.1
    rw [eq, jc z hz.1, pull_mul, t]
    rfl
  · change F.Ω (e.symm z) = Screen.weight c z * z 0
    rw [eq, show f z = j (stereo b z) from rfl,
      hz.2.2.2, y_stereo, Screen.weight]
    ring

def SkyResult (g h : Lor N) (F : Sky N) (P D : Set N) (x : N) : Prop :=
  ∃ e, IsChart N 3 e ∧ Collar.Chart ⟨g, h, F.Ω, P, D⟩ x e ∧
    Tangential (h.inChart e).mat (e x) ∧
    Tendsto (wave (h.inChart e).mat (F.Ω ∘ e.symm) ∘ e) (𝓝[P] x) (𝓝 0)

lemma sky_result [CurvatureAPI] (est : SkyEst (2 + 1) H G T C) {j}
    (s : FramePatch H T c j g h F.Ω P D)
    (reg : h.Regular 2 P) {x} (hx : x ∈ D \ P) :
    SkyResult g h F P D x := by
  obtain ⟨b, a, ha, e, he, hx', p, eqK, eqy⟩ := patch_chart s hx
  have pos (z) : 0 < Screen.weight c z := div_pos (Real.exp_pos _) s.c_pos
  have ratio : ∀ᶠ w in 𝓝 x, F.Ω w = e w 0 * Screen.weight c (e w) := by
    filter_upwards [(e.continuousAt hx').eventually eqy, e.open_source.mem_nhds hx']
      with w eq hw
    rwa [Function.comp_apply, e.left_inv hw, mul_comm] at eq
  have side : ∀ᶠ w in 𝓝 x, (w ∈ D ↔ 0 ≤ e w 0) ∧ (w ∈ P ↔ 0 < e w 0) := by
    filter_upwards [s.local_mem x hx.1, ratio] with w h eq
    rwa [eq, mul_nonneg_iff_of_pos_right (pos _), mul_pos_iff_of_pos_right (pos _)] at h
  have t : Tendsto e (𝓝[P] x) (L a) := by
    rw [L, ← p]
    exact tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt hx').continuousWithinAt,
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, side, fun _ hz => hz.1.2.mp hz.2⟩⟩
  have hm : ∀ᶠ z in L a, IsMetricAt 1 (h.inChart e).mat z := by
    rw [L, ← p]
    have h := e.map_source hx'
    have h' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx'] using (e.continuousAt_symm h).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds h),
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h'.eventually side)] with z hz hz' hs
    exact ((reg.inChartOn he).isMetricAt_flat ⟨hz,
      hs.2.mpr (by rwa [e.right_inv hz])⟩).of_le (by decide)
  have he1 : IsChart N 1 e := he.of_le (by decide)
  have det := (inChart_good he1 hx' (s.good.good x (mem_univ x))).det_ne
  rw [p] at eqK eqy det
  obtain ⟨bound, trace, tang, lim⟩ := coords est s.c_pos ha eqK eqy det hm
  rw [← p] at bound trace tang
  refine ⟨e, he, ⟨hx', he.of_le (by decide), side,
    ⟨Screen.weight c ∘ e, pos _, ?_, ratio⟩, trace, bound⟩, tang, lim.comp t⟩
  refine CdAt.comp x ((cdAt_iff_contDiffAt (flat 4) line).mpr ?_) (he1.cdAt hx')
  unfold Screen.weight
  fun_prop

lemma regular (f : F.Frame g h P D) (hg : g.Regular 2 P) :
    h.Regular 2 P :=
  ⟨f.good.mono f.sub, hg.isOpen, hg.reg₂, hg.reg, by
    intro x hx p hp
    have cd := (cdAt_iff_contDiffAt_chart line).mp (f.cd_Ω x (f.sub hx)) p hp
    refine ((cd.pow 2).smul (hg.smooth x hx p hp)).congr_of_eventuallyEq ?_
    have t := ((N.chart p).continuousAt_symm ((N.chart p).map_source hp)).tendsto
    rw [(N.chart p).left_inv hp] at t
    filter_upwards [t (hg.isOpen.mem_nhds hx)] with z hz
    change pull (h.mat ((N.chart p).symm z)) _ = _
    rw [f.conformal _ hz, smul_pull]
    rfl⟩

lemma light (f : F.Frame g h P D) {x} (hx : x ∈ D \ P) :
    Light h ⟨x, (h.mat x)⁻¹ *ᵥ F.dΩ x⟩ := by
  have good := f.good.good x hx.1
  have d : (h.mat x).det ≠ 0 := good.det_ne
  refine ⟨?_, (bil_raise good.isSymm d _ _).trans
    ((f.optical x hx).self_of_nhdsWithin hx.1), ?_⟩
  · change (h.cone x).causal ((h.mat x)⁻¹ *ᵥ F.dΩ x)
    obtain ⟨p, hp, rfl⟩ := f.image.symm ▸ hx
    have t := f.normalization p hp
    have u := inv_mulVec_mulVec₀ d (F.generator p)
    rw [t, Matrix.mulVec_smul] at u
    rw [← Cone.causal_smul_iff _ (f.lapse_pos p hp), u]
    exact f.future p hp
  · intro e
    exact f.nonzero x hx (by
      change (h.mat x)⁻¹ *ᵥ F.dΩ x = 0 at e
      rw [← mulVec_inv_mulVec₀ d (F.dΩ x), e, Matrix.mulVec_zero])

lemma finish [CurvatureAPI] (est : SkyEst 3 H G T C) {j}
    (s : FramePatch H T c j g h F.Ω P D)
    (hg : g.Regular 2 P) (f : F.Frame g h P D) :
    Collar.Strong ⟨g, h, F.Ω, P, D⟩ ∧ WaveZero h P D F.Ω := by
  have reg := regular f hg
  refine ⟨⟨⟨s.reg, hg, reg, f.good, f.sub, f.cd_Ω, fun _ => f.Ω_pos, f.conformal, f.same,
      fun _ hx => light f hx, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨e, -, ch, -⟩ := sky_result est s reg hx
    exact ⟨e, ch⟩
  · intro x hx
    obtain ⟨e, -, ch, tang, -⟩ := sky_result est s reg hx
    exact ⟨e, ch, tang⟩
  · intro x hx
    obtain ⟨e, he, ch, -, lim⟩ := sky_result est s reg hx
    exact ⟨e, he, ch.source, ch.side, lim⟩

end Patch

open Glue Middle

/-- Strong collar and vanishing trace for an individual successful placement. -/
public theorem face_of_layout [CurvatureAPI] {L : Layout} {k gi ge s c d}
    (h : L.Ok k gi ge s c d) :
    let w := L.world c s
    let F := L.sky c
    Collar.Strong ⟨w.g, w.h, F.Ω, w.P, w.D⟩ ∧ WaveZero w.h w.P w.D F.Ω := by
  obtain ⟨_, ht, C, est⟩ := h.canopy.ready.estimates
  exact Patch.finish (est.mono le_rfl est.G_pos le_rfl ht.le le_rfl)
    (h.completed.framePatch est.G_pos) h.ready.regular h.sky.toFrame

public theorem makeFaceAPI [CurvatureAPI]
    [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts] [LayoutsOK] :
    @FaceAPI makeWorlds makeSkies := by
  let := makeWorlds
  let := makeSkies
  constructor
  filter_upwards [LayoutsOK.ok] with n h w F hw hf
  exact face_of_layout h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Plus.makeFaceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
