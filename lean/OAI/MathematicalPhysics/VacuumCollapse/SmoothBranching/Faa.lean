module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A sharp chain-rule estimate

In the `n`th derivative of a composite (`2 ≤ n`), after separating out the
two top-order terms the remainder is bounded in terms of lower jets only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Faa

set_option autoImplicit false

open Filter Function Set
open scoped Topology ContDiff

variable {n : ℕ}

open OrderedFinpartition

private def all (hn : 2 ≤ n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := by omega
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono _ _ h := (h.ne (Subsingleton.elim _ _)).elim
  disjoint _ _ _ _ h := (h (Subsingleton.elim _ _)).elim
  cover i := ⟨0, i, rfl⟩

private lemma size_le (c : OrderedFinpartition n) (i : Fin c.length) :
    c.partSize i + c.length ≤ n + 1 := by
  have hsum : ∑ i, c.partSize i = n := by
    simpa using Fintype.card_congr c.equivSigma
  rw [← Finset.univ.add_sum_erase c.partSize (Finset.mem_univ i)] at hsum
  have ht : ∑ _ ∈ Finset.univ.erase i, 1 ≤ _ :=
    Finset.sum_le_sum (g := c.partSize) fun j _ => c.partSize_pos j
  simp [Finset.card_erase_of_mem] at ht
  omega

private lemma length_lt {c : OrderedFinpartition n} (h : c ≠ atomic n) :
    c.length < n := by
  apply lt_of_le_of_ne c.length_le
  intro heq
  apply h
  have hp : c.partSize = fun _ => 1 := funext fun i => by
    have h₁ := size_le c i
    have h₂ := c.partSize_pos i
    omega
  rcases c with ⟨k, size, hsize, emb, hm, hpmono, hd, hc⟩
  change k = n at heq
  change size = fun _ => 1 at hp
  subst k size
  have he : emb = fun i _ => i := by
    funext i j
    fin_cases j
    exact (hpmono.le_id i).antisymm (hpmono.id_le i)
  subst emb; rfl

private lemma partSize_lt (hn : 2 ≤ n) {c : OrderedFinpartition n}
    (h : c ≠ all hn) (i : Fin c.length) :
    c.partSize i < n := by
  by_contra! hi
  apply h
  have h₁ := size_le c i
  have hk : c.length = 1 := by have := i.isLt; omega
  rcases c with ⟨k, size, hsize, emb, hm, hpmono, hd, hc⟩
  change k = 1 at hk
  subst k
  change size i + 1 ≤ n + 1 at h₁
  change n ≤ size i at hi
  have hp : size = fun _ => n := by
    funext j
    obtain rfl : j = i := Subsingleton.elim _ _
    omega
  subst size
  have he : emb = fun _ => id := by
    funext j i
    exact ((hm j).le_id i).antisymm ((hm j).id_le i)
  subst emb; rfl

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

lemma norm_iteratedFDerivWithin_comp_sub_le
    {s : Set E} {t : Set F} {f : E → F} {g : F → G} {x : E}
    (hn : 2 ≤ n) (hg : ContDiffWithinAt 𝕜 n g t (f x))
    (hf : ContDiffWithinAt 𝕜 n f s x)
    (ht : UniqueDiffOn 𝕜 t) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s)
    (hst : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    {M : ℝ} (hM : 1 ≤ M)
    (Bg : ∀ j, 0 < j → j < n → ‖iteratedFDerivWithin 𝕜 j g t (f x)‖ ≤ M)
    (Bf : ∀ j, 0 < j → j < n → ‖iteratedFDerivWithin 𝕜 j f s x‖ ≤ M) :
    ‖iteratedFDerivWithin 𝕜 n (g ∘ f) s x -
      (iteratedFDerivWithin 𝕜 n g t (f x)).compContinuousLinearMap
        (fun _ => fderivWithin 𝕜 f s x) -
      (fderivWithin 𝕜 g t (f x)).compContinuousMultilinearMap
        (iteratedFDerivWithin 𝕜 n f s x)‖ ≤
        Fintype.card (OrderedFinpartition n) * M ^ (n + 1) := by
  classical
  rw [iteratedFDerivWithin_comp_of_eventually_mem hg hf ht hs hx hst le_rfl]
  let term := fun c : OrderedFinpartition n =>
    c.compAlongOrderedFinpartition (iteratedFDerivWithin 𝕜 c.length g t (f x))
      (fun i => iteratedFDerivWithin 𝕜 (c.partSize i) f s x)
  change ‖(∑ c, term c) - _ - _‖ ≤ _
  have ht₁ : term (atomic n) =
      (iteratedFDerivWithin 𝕜 n g t (f x)).compContinuousLinearMap
        (fun _ => fderivWithin 𝕜 f s x) := by
    ext v
    change (iteratedFDerivWithin 𝕜 n g t (f x))
        (fun i => (iteratedFDerivWithin 𝕜 1 f s x) (fun _ => v i)) = _
    simp_rw [iteratedFDerivWithin_one_apply (hs x hx)]
    rfl
  have ht₂ : term (all hn) =
      (fderivWithin 𝕜 g t (f x)).compContinuousMultilinearMap
        (iteratedFDerivWithin 𝕜 n f s x) := by
    ext v
    change (iteratedFDerivWithin 𝕜 1 g t (f x)) (fun _ => (iteratedFDerivWithin 𝕜 n f s x) v) = _
    rw [iteratedFDerivWithin_one_apply (ht _ (hst.self_of_nhdsWithin hx))]
    rfl
  let A := Finset.univ.erase (atomic n)
  have hA : all hn ∈ A := by
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    have : 1 = n := congrArg OrderedFinpartition.length h
    omega
  rw [← ht₁, ← ht₂, ← Finset.univ.add_sum_erase term (Finset.mem_univ (atomic n)),
    add_sub_cancel_left, ← A.add_sum_erase term hA, add_sub_cancel_left]
  let B := A.erase (all hn)
  have hm : 0 ≤ M := zero_le_one.trans hM
  calc
    _ ≤ ∑ _ ∈ B, M ^ (n + 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
      rcases Finset.mem_erase.mp hc with ⟨hc₂, hc⟩
      have hc₁ := (Finset.mem_erase.mp hc).1
      rw [pow_succ']
      refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      refine mul_le_mul (Bg _ (c.length_pos (by omega)) (length_lt hc₁)) ?_ (by positivity) hm
      refine le_trans (b := ∏ _ : Fin c.length, M) ?_ ?_
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
          Bf _ (c.partSize_pos i) (partSize_lt hn hc₂ i)
      · simpa using pow_le_pow_right₀ hM c.length_le
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (pow_nonneg hm _)

lemma norm_iteratedFDeriv_comp_sub_le
    {f : E → F} {g : F → G} {x : E}
    (hn : 2 ≤ n) (hg : ContDiffAt 𝕜 n g (f x)) (hf : ContDiffAt 𝕜 n f x)
    {M : ℝ} (hM : 1 ≤ M)
    (Bg : ∀ j, 0 < j → j < n → ‖iteratedFDeriv 𝕜 j g (f x)‖ ≤ M)
    (Bf : ∀ j, 0 < j → j < n → ‖iteratedFDeriv 𝕜 j f x‖ ≤ M) :
    ‖iteratedFDeriv 𝕜 n (g ∘ f) x -
      (iteratedFDeriv 𝕜 n g (f x)).compContinuousLinearMap (fun _ => fderiv 𝕜 f x) -
      (fderiv 𝕜 g (f x)).compContinuousMultilinearMap (iteratedFDeriv 𝕜 n f x)‖ ≤
        Fintype.card (OrderedFinpartition n) * M ^ (n + 1) := by
  simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
    norm_iteratedFDerivWithin_comp_sub_le hn hg.contDiffWithinAt hf.contDiffWithinAt
      uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ _) (Eventually.of_forall fun _ => mem_univ _)
      hM (by simpa only [iteratedFDerivWithin_univ]) (by simpa only [iteratedFDerivWithin_univ])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Faa
