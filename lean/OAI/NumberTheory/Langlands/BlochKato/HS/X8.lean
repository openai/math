module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Stage
import OAI.NumberTheory.Langlands.BlochKato.HS.Reward
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Flat Hilbert–Schmidt inequality

Main statement: `x8 : X8`.
It remains to allow arbitrary sensors; for this we rotate them and the input basis
simultaneously. The rotation may depend on the stage; we can use its limit
on the input side, while rotating the sensors to exact orthogonality.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {ι : Type} [Fintype ι]

section Rotate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : OrthonormalBasis ι ℝ E) (w : ι → H)

private def rotate : E →ₗ[ℝ] H :=
  ∑ j, (innerₗ _ (b j)).smulRight (w j)

private lemma rotate_apply (x) :
    rotate b w x = ∑ j, ⟪b j,x⟫ • w j := by
  rw [rotate, LinearMap.sum_apply]
  rfl

private lemma rotate_basis (j) : rotate b w (b j) = w j := by
  rw [rotate_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, one_smul]
  · intro k _ hk
    rw [b.orthonormal.inner_eq_zero hk, zero_smul]

private lemma diagonalize [FiniteDimensional ℝ E] :
    ∃ q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ j k, j ≠ k → ⟪rotate b w (q j), rotate b w (q k)⟫ = 0 := by

  let T' : H →ₗ[ℝ] E := ∑ j, (innerₗ _ (w j)).smulRight (b j)
  let T := T'.comp (rotate b w)
  have ha (x y) : ⟪T x,y⟫ = ⟪rotate b w x, rotate b w y⟫ := by
    change ⟪T' (rotate b w x),y⟫ = _
    rw [rotate_apply _ _ y, inner_sum]
    unfold T'
    rw [LinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪⟪w j,_⟫ • b j,y⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ (w j), mul_comm]
  have h : T.IsSymmetric := by
    intro x y; rw [ha, real_inner_comm _ x, ha, real_inner_comm]
  refine ⟨h.eigenvectorBasis rfl, fun j k hjk => ?_⟩
  rw [← ha, h.apply_eigenvectorBasis, real_inner_smul_left,
    (h.eigenvectorBasis _).orthonormal.inner_eq_zero hjk, mul_zero]

private lemma sum_norm {κ : Type} [Fintype κ] (q : OrthonormalBasis κ ℝ E) :
    ∑ j, ‖rotate b w (q j)‖^2 = ∑ j, ‖w j‖^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  have h (x) : ⟪rotate b w x, rotate b w x⟫ =
      ∑ j, ⟪w j, rotate b w (⟪x,b j⟫ • x)⟫ := by
    conv_lhs => lhs; rw [rotate_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, map_smul, real_inner_smul_right, real_inner_comm _ (b j)]

  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [← inner_sum, ← map_sum, q.sum_repr', rotate_basis]

end Rotate

private lemma flat_ci (v : Flat U S E) [U.CI] (hl : 0 < lam) : v.Conclusion := by
  refine ⟨_,_,v.tubes,?_⟩
  intro ι _ b s
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b.toBasis
  let w := fun i k => (s k).w i
  choose q hq using fun i => diagonalize b (w i)
  let w' := fun i j => rotate b (w i) (q i j)

  -- Limit input edges, still resolving the identity.
  choose p hp₁ hp using fun j =>
    compact_ultra (U := U) (f := fun i => q i j) (isCompact_closedBall (0:E) 1)
      (Eventually.of_forall fun i => by
        rw [Metric.mem_closedBall,dist_zero_right,(q i).norm_eq_one])
  have hp' (x) : ∑ j, ⟪p j,x⟫ • p j = x := by
    have ht := tendsto_finsetSum Finset.univ (fun j _ =>
      ((hp j).inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))).smul (hp j))
    simp only [OrthonormalBasis.sum_repr'] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

  -- Rotated sensors, including their sizes and responses.
  have hN : Tendsto (fun i => ∑ j, ‖w' i j‖ ^ 2) U.f (𝓝 (∑ k, (s k).normSq)) := by
    simp only [w', sum_norm]
    exact tendsto_finsetSum _ fun k _ => (s k).level
  have hN' (j) : ∃ z, Tendsto (fun i => ‖w' i j‖ ^ 2) U.f (𝓝 z) := by
    refine bounded_ultra (r := (∑ k, (s k).normSq)+1) ?_
    filter_upwards [hN.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun k => ‖w' i k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_of_lt hi)
  choose z hz using hN'
  let R (j) := ∑ k, ⟪b k,p j⟫ • (s k).response
  let s' (j) : Sensor v :=
    { w := fun i => w' i j
      normSq := z j
      response := R j
      level := hz j
      slope := fun x => by
        simp only [R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        simp only [w', rotate_apply, sum_inner, real_inner_smul_left, Finset.sum_div,
          mul_div_assoc]
        exact tendsto_finsetSum _ fun k _ =>
          (tendsto_const_nhds.inner (hp j)).mul ((s k).slope x) }
  -- The summed reward is unchanged.
  have hn : ∑ j, z j = ∑ k, (s k).normSq :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hz j) hN
  have hr : ∑ j, R j (p j) = ∑ k, (s k).response (b k) := by
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← map_smul, ← map_sum, real_inner_comm _ (b k), hp']

  simp only [Metric.mem_closedBall,dist_zero_right] at hp₁
  have h := v.reward_ortho hl p hp₁ s' hq
  change ∑ j, (R j (p j) - z j / 2) ≤ _ at h
  rwa [Finset.sum_sub_distrib, ← Finset.sum_div, ← hn, ← hr, Finset.sum_div,
    ← Finset.sum_sub_distrib]

private lemma flat_descend {J : Type} {V : UFrame J} [V.CI] (f : V.Reindex U)
    (v : Flat U S E) (hl : 0 < lam) : v.Conclusion := by
  let v' : Flat V (fun j => S (f j)) E :=
    { f := fun j => v.f (f j)
      a := v.a
      g := v.g
      rate := v.rate
      sharp := by
        obtain ⟨p,hp,h⟩ := v.sharp
        exact ⟨p ∘ f, hp.comp f.tendsto, f.tendsto.eventually h⟩
      bound := by
        obtain ⟨s,hs⟩ := v.bound
        exact ⟨s,fun x => f.tendsto.eventually (hs x)⟩
      metric := fun x y => (v.metric x y).comp f.tendsto
      degree := fun x => (v.degree x).comp f.tendsto
      horizontal := fun x => (v.horizontal x).comp f.tendsto }
  have hf (g : I → ℝ) {x} (h : Tendsto (g ∘ f) V.f (𝓝 x)) : Tendsto g U.f (𝓝 x) := by
    rwa [← f.map_eq, tendsto_map'_iff]
  obtain ⟨r,h,ht,he⟩ := flat_ci v' hl
  refine ⟨r,h,⟨hf _ ht.motion, hf _ ht.cost, fun x y => hf _ (ht.tubes x y)⟩,?_⟩
  intro ι _ b s
  exact he b fun j =>
    { w := fun k => (s j).w (f k)
      normSq := (s j).normSq
      response := (s j).response
      level := (s j).level.comp f.tendsto
      slope := fun x => ((s j).slope x).comp f.tendsto }

/-- Flat Hilbert–Schmidt inequality. -/
public theorem x8 : X8 where
  flat {_ _ _ _ U _ _ _ _} hl v := flat_descend (U.prodFst UFrame.omega) v hl

end OAI.NumberTheory.Langlands.BlochKato.HS
