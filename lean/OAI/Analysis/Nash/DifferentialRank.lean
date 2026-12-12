module

public import OAI.Analysis.AnalyticFiber
public import OAI.Analysis.Nash.Theory
public import OAI.Analysis.Nash.Matrix
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-! # Stability of differential rank at algebraically independent tuples -/

set_option autoImplicit false

namespace OAI.Analysis.Nash.NashAt

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable [NashTheory] {ι : Type} [Fintype ι] {x : ι → ℂ}
  {m n : Type*} [Fintype m] [Fintype n]

/-- At an algebraically independent tuple a matrix with Nash entries
has locally constant rank. -/
public lemma eventually_rank {f : (ι → ℂ) → Matrix m n ℂ} (hf : NashAt x f)
    (hx : AlgebraicIndependent ℚ x) :
    ∀ᶠ y in 𝓝 x, (f y).rank = (f x).rank := by
  have hzero {g : (ι → ℂ) → ℂ} (hg : NashAt x g) :
      ∀ᶠ y in 𝓝 x, g y ≠ 0 ↔ g x ≠ 0 := by
    by_cases h : g x = 0
    · filter_upwards [hg.eventuallyEq_of_eq .zero hx h] with y hy
      rw [hy, h]
    · filter_upwards [hg.continuousAt.eventually_ne h] with y hy using iff_of_true hy h
  have hle (r : ℕ) : ∀ᶠ y in 𝓝 x, r ≤ (f y).rank ↔ r ≤ (f x).rank := by
    simp_rw [Matrix.le_rank_iff_minor]
    filter_upwards [eventually_all.mpr fun a : Fin r → m =>
      eventually_all.mpr fun b : Fin r → n => hzero (hf.submatrix a b).det] with y hy
    exact exists_congr fun a => exists_congr (hy a)
  filter_upwards [hle (f x).rank, hle ((f x).rank + 1)] with y _ _
  omega

end OAI.Analysis.Nash.NashAt

namespace OAI.Analysis.Nash

open OAI.Analysis Filter Topology Function
open scoped Matrix.Norms.Elementwise

/-- Rank stability when a derivative is Nash up to an embedding. -/
public lemma eventually_differentialRank [NashTheory] {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {x : ι → ℂ} {f : (ι → ℂ) → E}
    (hx : AlgebraicIndependent ℚ x) (embed : (ι → ℂ) → E →ₗ[ℂ] κ → ℂ)
    (hi : ∀ᶠ y in 𝓝 x, Injective (embed y))
    (hn : ∀ v : (ι → ℂ) → ι → ℂ, NashAt x v →
      NashAt x (fun y => embed y (fderiv ℂ f y (v y)))) :
    ∀ᶠ y in 𝓝 x, differentialRank f y = differentialRank f x := by
  classical
  let M (y) := LinearMap.toMatrix' ((embed y).comp (fderiv ℂ f y).toLinearMap)
  have n : NashAt x M := by
    refine NashAt.matrix fun k i => ?_
    simp only [M, LinearMap.toMatrix'_apply]
    refine (hn (fun _ => Pi.single i 1) ?_).apply k
    refine .pi fun j => ?_
    simp only [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have e : ∀ᶠ y in 𝓝 x, differentialRank f y = (M y).rank := by
    filter_upwards [hi] with y hy
    unfold M differentialRank
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ hy _).finrank_eq
  filter_upwards [e, n.eventually_rank hx] with y ey r
  rw [ey, r, ← e.self_of_nhds]

end OAI.Analysis.Nash
