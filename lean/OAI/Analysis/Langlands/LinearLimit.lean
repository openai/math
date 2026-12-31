module

public import Mathlib.Analysis.Normed.Module.Basic
import OAI.LinearAlgebra.Langlands.LinearChoice

/-!
# Linear extension of a limit
-/

public section

open Filter Topology
namespace OAI.Analysis.Langlands

open LinearAlgebra.Langlands

variable {I : Type*}

private theorem exists_limit (l : Filter I) :
    ∃ L : (I → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → Tendsto f l (𝓝 (L f)) := by
  obtain ⟨L, h, _⟩ := linear_choice ℝ (fun f (x : ℝ) => Tendsto f l (𝓝 x))
    tendsto_const_nhds Tendsto.add (fun c _ _ h => h.const_mul c)
  exact ⟨L, h⟩

/-- An everywhere-linear limit operator. -/
noncomputable def linearLimit (l : Filter I) : (I → ℝ) →ₗ[ℝ] ℝ :=
  (exists_limit l).choose

theorem linearLimit_eq {l : Filter I} [l.NeBot] {f : I → ℝ} {x}
    (h : Tendsto f l (𝓝 x)) : linearLimit l f = x :=
  tendsto_nhds_unique ((exists_limit l).choose_spec f x h) h

theorem linearLimit_tendsto {u : Ultrafilter I} {f : I → ℝ} {C}
    (h : ∀ᶠ i in (u : Filter I), |f i| ≤ C) :
    Tendsto f (u : Filter I) (𝓝 (linearLimit u f)) := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f)
    (h.mono fun _ => abs_le.mp)
  exact (exists_limit _).choose_spec f x hx

end OAI.Analysis.Langlands
