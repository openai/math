module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Slip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Single
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Tensor.BudgetClosure

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostCompare

/-!
# Closure of CostComparisonAPI
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Runway Tensor
open scoped Topology

theorem costComparisonAPI : CostComparisonAPI where
  comparison {F} _ _ {G L v r} h := by
    let := scoreAPI
    let := scoreBudgetAPI
    choose g μ hg hl hj using h.joint
    have hs : standard.Slip G.U g μ v r :=
      ⟨h.top,fun K => ⟨_,⟨standard_iso,(hj K).geolaw,rfl⟩,(hj K).support,(hj K).budget⟩⟩
    have a {B} {s : Assay F B} {p A} (x : s.Page p A) :
        Tendsto (fun K => (standard.ofPrice (g K)).val (.single Complex.I) (x.tri K))
          G.U (𝓝 (G.vol x)) := by
      refine (G.tendsto_vol _).congr ?_
      intro K; rw [hg]; rfl
    have b {B} {s : Assay F B} {p A} (x : s.Page p A) :
        Tendsto (fun K => (standard.mean (μ K)).val (.single Complex.I) (x.tri K))
          G.U (𝓝 (L.vol x)) := by
      rw [← h.eq]
      refine (L.tendsto_vol _).congr ?_
      intro K; rw [hl]; rfl
    exact
      { le := fun x => hs.lower x _ (a _) (b _)
        probe := fun x f hx => hs.upper x f hx _ (a _) (b _) }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
