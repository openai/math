module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
## A small transversality lemma

In a normed space of controls, prescribe avoidance of simultaneous zeros
for tests depending on finitely many additional real parameters. This is
generic as soon as the control derivative at a bad coincidence has rank
exceeding the parameter dimension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter Topology Module Function

variable {Z W Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

-- Lipschitz graph in the directions of a rank minor; its projection to
-- those directions has smaller Hausdorff dimension.

private theorem avoidance {g : Z × W → Y} {z : Z} {D : Z × W →L[ℝ] Y}
    (hd : finrank ℝ Z < finrank ℝ W)
    (hg : HasStrictFDerivAt g D (z, 0))
    (hi : Injective (fun w => D (0, w))) :
    ∃ U ∈ 𝓝 z, ∃ᶠ w in 𝓝 (0 : W), ∀ y ∈ U, g (y, w) ≠ g (z, 0) := by
  obtain ⟨L, hL⟩ := (D ∘L .inr ℝ Z W).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  have hinv : ((P ∘L D) ∘L .inr ℝ Z W).IsInvertible :=
    ⟨.refl ℝ W, ContinuousLinearMap.ext fun w => (LinearMap.congr_fun hL w).symm⟩
  have hs := P.hasStrictFDerivAt.comp _ hg
  let f := hs.implicitFunctionOfProdDomain hinv
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp
    (hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv)
  obtain ⟨K, S, hS, hl⟩ :=
    (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).exists_lipschitzOnWith
  refine ⟨_, inter_mem hU hS, ?_⟩
  intro hno
  have hmem : f '' S ∈ 𝓝 (0 : W) := by
    filter_upwards [hV, hno] with w hv hn
    by_contra hnot
    refine hn fun y hy heq => hnot ⟨y, hy.2, ?_⟩
    exact (h (a := (y, w)) ⟨hy.1, hv⟩).mp (congrArg P heq)
  have hdim : dimH (f '' S) ≤ dimH S := hl.dimH_image_le
  rw [Real.dimH_of_mem_nhds hmem, Real.dimH_of_mem_nhds hS] at hdim
  exact hd.not_ge (Nat.cast_le.mp hdim)

/-- It suffices to avoid the closure, locally in the comparison variables.
No second countability is needed of the *control* space: for each incident
pair, its projection lies on the frontier of one of countably many closed
projections using a compact basis in the comparison variables. -/
private theorem projection_aux {X : Type} [TopologicalSpace X] {A : Set (X × Z)}
    (h : ∀ x z, (x, z) ∈ A → ∃ U ∈ 𝓝 z, ∃ᶠ y in 𝓝 x, ∀ u ∈ U, (y, u) ∉ closure A) :
    IsMeagre (Prod.fst '' A) := by
  obtain ⟨b, hc, -, hb⟩ := TopologicalSpace.exists_countable_basis Z
  let c := {v ∈ b | IsCompact (closure v)}
  have : Countable c := (hc.mono (show c ⊆ b from fun _ h => h.1)).to_subtype
  let P (i : c) := Prod.fst '' ((fun a : X × closure i.val => (a.1, a.2.val)) ⁻¹' closure A)
  have hbad : IsMeagre (⋃ i, frontier (P i)) := by
    refine isMeagre_iUnion fun i => IsNowhereDense.isMeagre ?_
    have : CompactSpace (closure i.val) := isCompact_iff_compactSpace.mp i.property.2
    have hp : IsClosed (P i) :=
      isClosedMap_fst_of_compactSpace _ (isClosed_closure.preimage (by fun_prop))
    rw [IsNowhereDense, isClosed_frontier.closure_eq, interior_frontier hp]
  apply hbad.mono
  rintro _ ⟨⟨x, z⟩, hxz, rfl⟩
  obtain ⟨U, hU, hu⟩ := h x z hxz
  obtain ⟨K, hcK, hK, hKU⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨V, hbV, hV, hVK⟩ := hb.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hsub := closure_minimal hVK hcK.isClosed
  let i : c := ⟨V, hbV, hcK.of_isClosed_subset isClosed_closure hsub⟩
  refine mem_iUnion.mpr ⟨i, subset_closure ?_, ?_⟩
  · exact ⟨(x, ⟨z, subset_closure hV⟩), subset_closure hxz, rfl⟩
  · intro hmem
    obtain ⟨_, ⟨⟨_, u⟩, hgood, rfl⟩, hno⟩ :=
      frequently_iff.mp hu (mem_interior_iff_mem_nhds.mp hmem)
    exact hno _ (interior_subset (hKU (hsub u.property))) hgood

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The incidence projection is meagre when the derivative along controls
has independent directions exceeding the number of auxiliary parameters. -/
theorem projection {A : Set (X × Z)} {f : X × Z → Y}
    (hd : finrank ℝ Z < finrank ℝ W)
    (hz : ∀ p ∈ A, f p = 0)
    (hf : ∀ p ∈ A, ContDiffAt ℝ 1 f p)
    (hr : ∀ p ∈ A, ∃ L : W →L[ℝ] X, Injective (fun w => fderiv ℝ f p (L w, 0))) :
    IsMeagre (Prod.fst '' A) := by
  refine projection_aux fun x z h => ?_
  obtain ⟨L, hL⟩ := hr _ h
  obtain ⟨P, hP, Q, hQ, hcont⟩ :=
    mem_nhds_prod_iff.mp ((hf _ h).eventually (by decide))
  let g : Z × W → X × Z := fun v => (x + L v.2, v.1)
  have h0 : g (z, 0) = (x, z) := by simp [g]
  have hg : HasStrictFDerivAt g _ (z, 0) :=
    ((L.hasStrictFDerivAt.comp _ hasStrictFDerivAt_snd).const_add x).prodMk hasStrictFDerivAt_fst
  have hs : HasStrictFDerivAt f (fderiv ℝ f (x, z)) (g (z, 0)) := by
    rw [h0]
    exact (hf _ h).hasStrictFDerivAt one_ne_zero
  obtain ⟨U, hU, hav⟩ := avoidance hd (hs.comp _ hg) hL
  have ht : Tendsto (fun w => x + L w) (𝓝 0) (𝓝 x) := by
    simpa using ((L.continuous.tendsto 0).const_add x)
  refine ⟨_, inter_mem hQ hU, ht.frequently ?_⟩
  refine (hav.and_eventually (ht.eventually hP)).mono ?_
  rintro w ⟨hne, hw⟩ u ⟨hq, hu⟩ hc
  have ct : ContDiffAt ℝ 1 f (g (u, w)) := hcont ⟨hw, hq⟩
  have hm : f (g (u, w)) ∈ ({0} : Set Y) :=
    isClosed_singleton.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.mp hc).mono hz) ct.continuousAt
  exact hne u hu ((show f (g (u, w)) = 0 from hm).trans (by rw [h0, hz _ h]))

/-- Criterion using several tests admitting independent variations. -/
public theorem projection_diagonal {n r : ℕ} {A : Set (X × Z)} {f : Fin n → X × Z → Y}
    (hd : finrank ℝ Z < n * r)
    (hz : ∀ p ∈ A, ∀ i, f i p = 0)
    (hf : ∀ p ∈ A, ∀ i, ContDiffAt ℝ 1 (f i) p)
    (hr : ∀ x z, (x, z) ∈ A → ∀ i, ∃ v : Fin r → X,
      LinearIndependent ℝ (fun k => fderiv ℝ (fun y => f i (y, z)) x (v k)) ∧
      ∀ j, j ≠ i → ∀ k, fderiv ℝ (fun y => f j (y, z)) x (v k) = 0) :
    IsMeagre (Prod.fst '' A) := by
  have hrk : finrank ℝ Z < finrank ℝ (Fin n × Fin r → ℝ) := by
    rw [finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hd
  refine projection (f := fun p i => f i p) hrk
    (fun p hp => funext (hz p hp)) (fun p hp => contDiffAt_pi.mpr (hf p hp)) ?_
  rintro ⟨x, z⟩ hp
  choose v hv hv' using hr x z hp
  let L : (Fin n × Fin r → ℝ) →L[ℝ] X := ∑ i, ∑ k,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (i,k)).smulRight (v i k)
  have hdif i := (hf _ hp i).differentiableAt one_ne_zero
  let D i := fderiv ℝ (fun y => f i (y, z)) x
  have hD i : D i = (fderiv ℝ (f i) (x, z)) ∘L .inl ℝ X Z :=
    ((hdif i).hasFDerivAt.comp (f := fun t => (t, z)) x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x))).fderiv
  have test (w : Fin n × Fin r → ℝ) i :
      fderiv ℝ (fun p j => f j p) (x, z) (L w, 0) i = ∑ k, w (i,k) • D i (v i k) := by
    calc
      _ = D i (L w) := by rw [hD, fderiv_pi hdif]; rfl
      _ = ∑ j, ∑ k, w (j,k) • D i (v j k) := by
        simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
          map_sum, map_smul]
        rfl
      _ = _ := Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ h => by
        exact Finset.sum_eq_zero fun k _ => by
          rw [show D i (v j k) = 0 from hv' j i h.symm k, smul_zero]
  refine ⟨L, fun w w' he => funext fun (i,k) => ?_⟩
  have h := (test w i).symm.trans ((congrFun he i).trans (test w' i))
  exact Fintype.linearIndependent_iffₛ.mp (hv i) (fun k => w (i,k)) (fun k => w' (i,k)) h k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality
