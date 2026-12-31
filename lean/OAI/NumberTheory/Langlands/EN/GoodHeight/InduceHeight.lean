module

public import OAI.NumberTheory.Langlands.EN.CostDefs
public import OAI.Geometry.Langlands.SimilarSq
import OAI.NumberTheory.Langlands.SunJ
import Mathlib.Topology.Semicontinuity.Basic

/-! # Inducing height axioms -/

public section

namespace OAI.NumberTheory.Langlands.EN

open Geometry.Langlands

variable {V X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
    [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)]
    {wt : V → ℝ} {height : X → EReal} {R : ∀ p, SunMap X (Y p)}
variable {X' : Type} [MetricSpace X'] [Zero X'] [CAT0Cone X']
    {Y' : RefSite V → Type} [∀ p, MetricSpace (Y' p)] [∀ p, Zero (Y' p)]
    [∀ p, CAT0 (Y' p)] [∀ p, CompleteSpace (Y' p)]
    {wt' : V → ℝ} {height' : X' → EReal} {R' : ∀ p, SunMap X' (Y' p)}

/-- Inherit the axioms via an isometric embedding at each site. -/
theorem GoodHeight.induce (h : GoodHeight wt' height' R')
    (f : X → X') (g : ∀ p, Y p → Y' p)
    (hf : SimilarSq 1 f) (hg : ∀ p, SimilarSq 1 (g p)) (hf0 : f 0 = 0)
    (hs : ∀ p x, R' p (f x) = g p (R p x))
    (hw : wt' = wt) (he : ∀ x, height' (f x) = height x) :
    GoodHeight wt height R := by
  subst wt
  have j (p x y) : (R p).J x y = (R' p).J (f x) (g p y) := by
    rw [(R p).J_of_dist_sq _ f (g p) 1 hf0 hf (hg p) (hs p), one_mul]
  refine ⟨h.wt_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← he]; exact h.nonneg _
  · rw [← he, hf0, h.zero]
  · have eq : height = height' ∘ f := funext fun x => (he x).symm
    rw [eq]
    exact h.lsc.comp hf.continuous
  · intro x c hc
    rw [← he, hf.dilate hf0, h.hom _ hc, he]
  · intro s z
    unfold baseCost
    simp_rw [j, ← he]
    intro x a ha y b hb t ht ht'
    simp only [hf.interp]
    exact h.convex s (fun v => g _ (z v)) ha hb ht ht'
  · intro z
    simp_rw [j]
    refine ⟨by unfold GeoConvex; intros; exact Set.mem_univ _, ?_⟩
    intro x _ y _ t ht ht'
    simp only [hf.interp]
    exact (h.concaveGen _).2 (Set.mem_univ _) (Set.mem_univ _) ht ht'

end OAI.NumberTheory.Langlands.EN
