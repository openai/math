module

public import OAI.NumberTheory.EllipticRank.Geo.Base
public import OAI.NumberTheory.EllipticRank.Geo.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Input to Geo. -/
def Large (L : ℝˢ) : Prop := 0 < L ∧ 1 ≺ₐ[Ej 4] L ∧ hlog L ≺ (n : ℝˢ)

theorem large_Ej (j : ℕ) (h : 4 < j) : Large (Ej j) := by
  refine ⟨by trop, Ej_gap h, ?_⟩
  trop

@[internal] def env (L : ℝˢ) : ★(Housing.Env) := ★[n := N0](envelope n L)

theorem env_ballast (L : ℝˢ) : ★[e := env L](e.d) = ballast := by unfold ballast; standardize; rfl
theorem env_s (L : ℝˢ) : ★[e := env L](e.s) = hexp (- (N0 : ℝˢ)^40) := by standardize; rfl
theorem env_zmin (L : ℝˢ) : ★[e := env L](e.zmin) = hexp L := by standardize; rfl
theorem env_M (L : ℝˢ) : ★[e := env L](e.M) = hexp (L^20) := by standardize; rfl
theorem env_eps (L : ℝˢ) : ★[e := env L](e.eps) = hexp (-L^30) := by standardize; rfl

end OAI.NumberTheory.EllipticRank.Geo
