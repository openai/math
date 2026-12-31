module

public import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.RegularOn.KLinear
import OAI.Analysis.AsymptoticField.Flow.Peano
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Global inversion criteria

Lift segments by translating at constant velocity in the image. For
Col-regular maps with invertible derivative these lifts cannot branch:
two NI paths with equal images that start together stay together (uniform
linearization and bounded inverse over a compact path; IVT). Thus when
lifts from 0 exist for each ray, Peano theory gives NI dependence on the
ray, i.e. we get a global NI right inverse `g`. It's a left inverse too:
follow any segment out of `g 0` and compare it with `g` applied to its image.

We get existence either from bounded preimages of bounded sets, or from
a uniform bound on the inverse derivative. Also corollaries for compact
changes and anti-Lipschitz maps.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

noncomputable section

namespace AsymptoticField

open Function Set Filter

variable [Scale]
  {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {f : X → X}

namespace Hadamard

variable (hf : Regular f) (df : ∀ x, Bijective (fderiv 𝓡 f x))
include hf df

private theorem ni_inv : NearlyInternal (uncurry fun x => invFun (fderiv 𝓡 f x)) := by
  rw [NearlyInternal, ← univ_prod_univ]
  exact ((hf.tangent_open isOpen_univ).invFun_fiber (p := fun x => fderiv 𝓡 f x)
    .univ (fun x _ => df x) (by simpa using df)).ni

private theorem lift_unique {y z : 𝓡 → X} {b : 𝓡}
    (hy : NearlyInternalOn y (uIcc 0 b)) (hz : NearlyInternalOn z (uIcc 0 b)) (init : y 0 = z 0)
    (proj : ∀ t ∈ uIcc 0 b, f (y t) = f (z t)) : y b = z b := by
  by_contra h
  have hk := kSet_uIcc.image hz
  obtain ⟨C, hc, bd⟩ := hk.tube_bound (ni_inv hf df).onSet 1
  have hp := add_pos_of_nonneg_of_pos hc zero_lt_one
  obtain ⟨δ, hd, lin⟩ := hf.klinear uniqueDiffOn_univ hk (subset_univ _) (inv_pos.mpr hp)
  -- Look at a nonzero separation smaller than the linearization radius.
  obtain ⟨r, hr, hi⟩ := exists_between (lt_min hd (norm_sub_pos_iff.mpr h))
  obtain ⟨hrδ, hrb⟩ := lt_min_iff.mp hi
  obtain ⟨t, ht, eq, -⟩ := (hy.sub hz).norm_hit (by simpa [init] using hr.le) hrb.le
  have hx := mem_image_of_mem z ht
  have approx := lin _ hx (y t) (by rwa [dist_eq_norm, eq]) (by simp)
  rw [proj _ ht, sub_self, zero_sub, norm_neg, fderivWithin_univ, eq] at approx
  -- Scale the gap vector to length C+1: too large to map into the unit ball.
  obtain ⟨a, ha⟩ := exists_norm_col_eq (div_pos hp hr)
  have bound : ‖fderiv 𝓡 f (z t) (a • (y t - z t))‖ ≤ 1 := by
    rw [map_smul, norm_smul, ha, div_mul_eq_mul_div, div_le_one hr]
    exact (le_inv_mul_iff₀ hp).mp approx
  have := bd _ hx _ bound
  rw [leftInverse_invFun (df _).1 _, norm_smul, ha, eq, div_mul_cancel₀ _ hr.ne'] at this
  exact (lt_add_one _).not_ge this

private abbrev velocity (f : X → X) (d : X) (_ : 𝓡) (x : X) := invFun (fderiv 𝓡 f x) d

private theorem segment {d x : X} {y : 𝓡 → X} {b t : 𝓡}
    (hy : CTraj (velocity f d) y (uIcc 0 b)) (hi : y 0 = x) (ht : t ∈ uIcc 0 b) :
    f (y t) = t • d + f x := by
  subst x
  apply sub_eq_iff_eq_add.mp
  rw [← intervalIntegral_eq_sub_of_derivWithin ordConnected_uIcc (hf.ni.after hy.ni)
    (g := fun _ => d) _ left_mem_uIcc ht, intervalIntegral_const, sub_zero]
  intro s hs
  have h := hf.atPoint.diff.hasFDerivAt.comp_hasDerivWithinAt s (hy.deriv s hs)
  rwa [velocity, rightInverse_invFun (df _).2 _] at h

private theorem of_lifting
    (ex : ∀ d, NearlyInternalOn (uncurry (velocity f d)) (uIcc 0 1 ×ˢ univ) →
      ∃ y, CTraj (velocity f d) y (uIcc 0 1) ∧ y 0 = 0) : Bijective f := by
  have hv := ni_inv hf df
  have good d : GoodFlow (velocity f d) 0 1 0 := by
    obtain ⟨y, hy, yi⟩ := ex d (hv.after (NearlyInternalOn.id.snd.prod (.const d)))
    refine .of_traj hy yi fun t ht z hz zi => ?_
    have sub := uIcc_subset_uIcc_left ht
    exact lift_unique hf df hz.ni (hy.ni.mono sub) (zi.trans yi.symm) fun s hs => by
      rw [segment hf df hz zi hs, segment hf df hy yi (sub hs)]
  let g z := cflow (velocity f (z - f 0)) 0 1 0
  have fg z : f (g z) = z := by
    simpa using segment hf df (good (z - f 0)).traj cflow_self right_mem_uIcc
  have hg : NearlyInternal g := by
    apply NearlyInternalOn.cflow _ (.const _) (.const _) (.const _) (fun _ _ => good _)
    exact hv.after (NearlyInternalOn.id.snd.snd.prod (NearlyInternalOn.id.fst.sub (.const _)))
  have gf : LeftInverse g f := by
    intro x
    have path : NearlyInternalOn (fun t : 𝓡 => g 0 + t • (x - g 0)) (uIcc 0 1) := by fun_prop
    simpa using lift_unique hf df (hg.after (hf.ni.after path)) path
      (by simp [fg]) (fun _ _ => fg _)
  exact ⟨gf.injective, fun z => ⟨_, fg z⟩⟩

end Hadamard

open Hadamard

/-- Bounded preimages criterion (all partial lifts stay bounded). -/
public theorem Regular.bijective_proper (hf : Regular f) (hd : ∀ x, Bijective (fderiv 𝓡 f x))
    (hb : ∀ S, Bornology.IsBounded S → Bornology.IsBounded (f ⁻¹' S)) : Bijective f := by
  refine of_lifting hf hd fun d hv => ?_
  have seg : NearlyInternalOn (fun t : 𝓡 => t • d + f 0) (uIcc 0 1) := by fun_prop
  obtain ⟨B, bd⟩ := (hb _ (kSet_uIcc.image seg).isBounded).exists_norm_le
  exact NearlyInternalOn.exists_traj_of_bound hv fun _ ht _ hy yi =>
    bd _ ⟨_, ht, (segment hf hd hy yi right_mem_uIcc).symm⟩

/-- A compact change to the identity with no local singularities is bijective. -/
public lemma Regular.bijective_of_compact_change (hf : Regular f) (hd : ∀ x, Bijective (fderiv 𝓡 f x))
    {S : Set X} (hs : Bornology.IsBounded S)
    (hg : ∀ x, x ∉ S → f x = x) : Bijective f :=
  hf.bijective_proper hd fun _ ht => (hs.union ht).subset fun x hx =>
    or_iff_not_imp_left.mpr fun h => by rwa [← hg x h]

/-- Lower derivative bound criterion (lift velocity bounded). -/
public theorem Regular.hadamard [FiniteDimensional 𝓡 X]
    (hf : Regular f) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x y, ‖y‖ ≤ C * ‖fderiv 𝓡 f x y‖) :
    Bijective f ∧ ∀ x, Bijective (fderiv 𝓡 f x) := by
  have bij x : Bijective (fderiv 𝓡 f x) := by
    have hi := ((fderiv 𝓡 f x).antilipschitz_of_bound (K := ⟨C, hc⟩) (hb x)).injective
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv 𝓡 f x).toLinearMap)).mp hi⟩
  refine ⟨of_lifting hf bij fun d hv => ?_, bij⟩
  refine NearlyInternalOn.exists_traj hv (B := C * ‖d‖) (fun _ _ x => ?_) _
  simpa only [rightInverse_invFun (bij x).2 d] using hb x (invFun (fderiv 𝓡 f x) d)

open Topology

/-- Anti-Lipschitz criterion. -/
public theorem invertible_of_coercive [FiniteDimensional 𝓡 X]
    (hf : Regular f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖x - y‖ ≤ C * ‖f x - f y‖) :
    Bijective f ∧ ∀ x, Bijective (fderiv 𝓡 f x) := by
  refine hf.hadamard hC fun x v => ?_
  have d := (hf.atPoint (x := x)).diff.hasFDerivAt.hasLineDerivAt v
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp d).norm.const_mul C) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [slope_def_module, sub_zero, zero_smul, add_zero, norm_smul, norm_inv,
    mul_left_comm, le_inv_mul_iff₀ (norm_pos_iff.mpr ht)]
  simpa only [add_sub_cancel_left, norm_smul] using h (x + t • v) x

public theorem Regular.invertible_of_deriv {f : 𝓡 → 𝓡} (hf : Regular f)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, b ≤ ‖deriv f x‖) :
    Bijective f ∧ ∀ x, Bijective (fderiv 𝓡 f x) := by
  refine hf.hadamard (inv_nonneg.mpr hb.le) fun x y => ?_
  rw [le_inv_mul_iff₀ hb, fderiv_eq_deriv_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

end AsymptoticField

end

end OAI.Analysis
