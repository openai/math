import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Composition and products of continuous linear maps

Operator norm convergence is preserved by composition. Product maps of invertible
operators are invertible.
-/

open Filter
open scoped Topology

namespace OAI.Analysis.Calculus

variable {E F G H J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma tendsto_clm_comp {S : Type*} {m : Filter S}
    {p : S → F →L[ℝ] G} {q : S → E →L[ℝ] F} {a : F →L[ℝ] G} {b : E →L[ℝ] F}
    (hp : Tendsto p m (𝓝 a)) (hq : Tendsto q m (𝓝 b)) :
    Tendsto (fun s => p s ∘L q s) m (𝓝 (a ∘L b)) :=
  (ContinuousLinearMap.compL ℝ E F G).continuous₂.continuousAt.tendsto.comp (hp.prodMk_nhds hq)

lemma isInvertible_prodMap {A : E →L[ℝ] F} {B : H →L[ℝ] J}
    (ha : A.IsInvertible) (hb : B.IsInvertible) : (A.prodMap B).IsInvertible := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a.prodCongr b, rfl⟩

end OAI.Analysis.Calculus
