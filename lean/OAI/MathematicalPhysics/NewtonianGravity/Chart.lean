module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Global analytic canonical charts

Basic API including inversion and transporting symplectic patches.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Symp Module
open scoped ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Bil E} {σ : Bil F} {τ : Bil G} {c : E ≃ F} {d : F ≃ G} {a b : ℝ}

theorem isSymp_std (d : ℕ) : IsSymp (std d) :=
  (isSymp_canon _).pull (pcIso d).bijective

namespace IsChart

theorem contDiff {k : ℕ∞ω} (hc : IsChart Ω σ c a) : ContDiff ℝ k c :=
  hc.analytic.of_le le_top

theorem differentiable (hc : IsChart Ω σ c a) : Differentiable ℝ c :=
  hc.analytic.differentiable (by simp)

theorem refl (Ω : Bil E) : IsChart Ω Ω (Equiv.refl _) 1 :=
  ⟨one_ne_zero, contDiff_id, fun _ => by
    rw [one_smul, Equiv.coe_refl, fderiv_id]
    exact preserves_id _⟩

theorem trans (hc : IsChart Ω σ c a) (hd : IsChart σ τ d b) :
    IsChart Ω τ (c.trans d) (a * b) where
  ne := mul_ne_zero hc.ne hd.ne
  analytic := hd.analytic.comp hc.analytic
  preserves x := by
    rw [Equiv.coe_trans, fderiv_comp x (hd.differentiable _) (hc.differentiable _), mul_comm]
    exact (hd.preserves _).comp_scaled (hc.preserves _)

theorem linear (L : E ≃L[ℝ] F) (ha : a ≠ 0)
    (hp : Preserves (a • Ω) σ L.toContinuousLinearMap) :
    IsChart Ω σ L.toEquiv a :=
  ⟨ha, L.contDiff, fun x => by
    change Preserves _ _ (fderiv ℝ L x)
    rw [L.hasFDerivAt.fderiv]
    exact hp⟩

theorem addRight (Ω : Bil E) (x : E) : IsChart Ω Ω (Equiv.addRight x) 1 :=
  ⟨one_ne_zero, contDiff_id.add contDiff_const, fun z => by
    change Preserves _ _ (fderiv ℝ (fun y => id y + x) z)
    rw [one_smul, fderiv_add_const, fderiv_id]
    exact preserves_id _⟩

theorem trans_one (hc : IsChart Ω σ c a) (hd : IsChart σ τ d 1) :
    IsChart Ω τ (c.trans d) a := by
  simpa only [mul_one] using hc.trans hd

theorem one_trans (hc : IsChart Ω σ c 1) (hd : IsChart σ τ d b) :
    IsChart Ω τ (c.trans d) b := by
  simpa only [one_mul] using hc.trans hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem finrank_eq (hc : IsChart Ω σ c a) (hΩ : IsSymp Ω) : finrank ℝ E = finrank ℝ F := by
  apply le_antisymm
  · exact (fderiv ℝ c 0).toLinearMap.finrank_le_finrank_of_injective
      ((hc.preserves 0).injective (hΩ.smul hc.ne))
  · have h := ((hc.contDiff (k := 1)).differentiable (by simp)).dimH_range_le
    rw [Set.range_eq_univ.mpr c.surjective, Real.dimH_univ_eq_finrank] at h
    exact Nat.cast_le.mp h

theorem isInvertible (hc : IsChart Ω σ c a) (hΩ : IsSymp Ω) (x : E) :
    (fderiv ℝ c x).IsInvertible :=
  (hc.preserves x).isInvertible_of_finrank_eq (hΩ.smul hc.ne) (hc.finrank_eq hΩ)

theorem symm (hc : IsChart Ω σ c a) (hΩ : IsSymp Ω) : IsChart σ Ω c.symm a⁻¹ := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have ha : ContDiff ℝ ω c.symm := by
    have := FiniteDimensional.complete ℝ E
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := c.surjective y
    obtain ⟨A, hA⟩ := hc.isInvertible hΩ x
    have hs := (hc.analytic.contDiffAt (x := x)).hasStrictFDerivAt hn
    rw [← hA] at hs
    exact (hc.analytic.contDiffAt.to_localInverse hs.hasFDerivAt hn).congr_of_eventuallyEq
      (hs.localInverse_unique (g := c.symm) (Filter.Eventually.of_forall c.left_inv))
  refine ⟨inv_ne_zero hc.ne, ha, fun y => ?_⟩
  have h := fderiv_comp y (hc.differentiable _) (ha.differentiable hn y)
  rw [show c ∘ c.symm = id from funext c.right_inv, fderiv_id] at h
  have hp := ((hc.preserves _).rightInverse (C := fderiv ℝ c.symm y)
    (fun x => congrArg (fun A => A x) h.symm)).smul a⁻¹
  rwa [inv_smul_smul₀ hc.ne] at hp

theorem symm_one (hc : IsChart Ω σ c 1) (hΩ : IsSymp Ω) : IsChart σ Ω c.symm 1 := by
  simpa only [inv_one] using hc.symm hΩ

end IsChart

theorem isChart_pcIso (d : ℕ) : IsChart (std d) (canon _) (pcIso d).toEquiv 1 :=
  IsChart.linear _ one_ne_zero (by rw [one_smul]; exact preserves_pull _ _)

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-! ## Further operations and transporting patches -/

namespace OAI.MathematicalPhysics.NewtonianGravity
open Two

open Symp Metric Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Bil E} {σ : Bil F} {c : ℝ}

namespace Two

/-- Dilation by a nonzero scalar. -/
def scaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (h : c ≠ 0) : E ≃L[ℝ] E where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ h x
  right_inv x := smul_inv_smul₀ h x
  map_add' := smul_add c
  map_smul' r := smul_comm c r
  continuous_toFun := continuous_id.const_smul _
  continuous_invFun := continuous_id.const_smul _

lemma IsChart.scale (Ω : Bil E) {c : ℝ} (h : c ≠ 0) :
    IsChart Ω Ω (scaleCLE E c h).toEquiv (c ^ 2) := by
  refine .linear _ (pow_ne_zero _ h) ?_
  intro x y
  change Ω (c • x) (c • y) = c ^ 2 • Ω x y
  rw [map_smul, map_smul, smul_apply, pow_two, mul_smul]

lemma IsChart.addLeft (Ω : Bil E) (a : E) :
    IsChart Ω Ω (Equiv.addLeft a) 1 := by
  have : Equiv.addLeft a = Equiv.addRight a := Equiv.ext fun _ => add_comm _ _
  rw [this]
  exact .addRight ..

lemma IsChart.patch {f : E ≃ E} (hf : IsChart Ω Ω f 1) {K : Set E}
    (hk : IsCompact K) (hc : Convex ℝ K) : PatchEmb Ω K f where
  compact := hk
  convex := hc
  smooth := Eventually.of_forall fun _ => hf.contDiff.contDiffAt
  injOn := f.injective.injOn
  preserves := Eventually.of_forall fun x => by simpa only [one_smul] using hf.preserves x

end Two

namespace Symp

variable {ι : Type*} {A B : E ≃ F}

private lemma symm_maps {E F : Type*} (e : E ≃ F) (K : Set E) : MapsTo e.symm (e '' K) K := by
  rintro _ ⟨x, hx, rfl⟩
  simpa only [e.symm_apply_apply] using hx

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma PatchEmb.transport {K : Set E} {f : E → E}
    (hf : PatchEmb Ω K f) (hΩ : IsSymp Ω)
    (hA : IsChart Ω σ A c) (hB : IsChart Ω σ B c)
    (hc : Convex ℝ (A '' K)) :
    PatchEmb σ (A '' K) (B ∘ f ∘ A.symm) := by
  have ha := hA.symm hΩ
  have ht := ha.analytic.continuous.tendsto_nhdsSet (symm_maps A K)
  refine ⟨hf.compact.image hA.analytic.continuous, hc, ?_, ?_, ?_⟩
  · exact (ht.eventually hf.smooth).mono fun x he =>
      hB.contDiff.contDiffAt.comp x (he.comp x ha.contDiff.contDiffAt)
  · intro x hx y hy e
    exact A.symm.injective (hf.injOn (symm_maps _ _ hx) (symm_maps _ _ hy) (B.injective e))
  · refine (ht.eventually (hf.smooth.and hf.preserves)).mono ?_
    rintro x ⟨hs, hp⟩
    have hd := hs.differentiableAt (by simp)
    rw [fderiv_comp x (hB.differentiable _) (hd.comp x (ha.differentiable x)),
      fderiv_comp x hd (ha.differentiable x)]
    simpa only [mul_inv_cancel₀ hA.ne, one_smul] using!
      (hB.preserves (f (A.symm x))).comp_scaled (hp.comp (ha.preserves x))

lemma Patches.transport {K : ι → Set E} {f : ι → E → E}
    (hf : Patches Ω K f) (hΩ : IsSymp Ω)
    (hA : IsChart Ω σ A c) (hB : IsChart Ω σ B c)
    (hc : ∀ i, Convex ℝ (A '' K i)) :
    Patches σ (fun i => A '' K i) (fun i => B ∘ f i ∘ A.symm) where
  patch i := (hf.patch i).transport hΩ hA hB (hc i)
  disjoint := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp (hf.disjoint hij)
      ⟨_, symm_maps A _ hx, rfl⟩ ⟨_, symm_maps A _ hy, B.injective he⟩

end Symp
end OAI.MathematicalPhysics.NewtonianGravity
