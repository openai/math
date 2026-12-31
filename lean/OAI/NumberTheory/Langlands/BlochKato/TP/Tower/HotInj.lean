module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Thermal

/-! # Injectivity in the rational fibre transfers to injectivity under zoom -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower
open Function Filter Thermal
open scoped ENNReal Topology

variable {E : Point} {X Y : Tower E.R} {p : ℕ}
  {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {μ : ι → Cardinal.{0}}
  {k : ι → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
  (hk : Tendsto k u atTop)
  (hs : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))

include hk hs

lemma hotInj [Fact p.Prime] (hx : X.Thin p) (hy : Y.Thin p)
    (f : X ⟶t Y) (i : Injective (f.L p)) :
    Injective (P.lin fun i => f.f (k i)) := by
  let F := P.lin fun i => f.f (k i)
  have tot := cost P hk hs hx
  have large : ENNReal.ofReal (X.slope p) ≤ P.target.length F.range := by
    let g := f.comp (core X).incl
    obtain ⟨r,b,t⟩ := (thin hx).range hy g (g.ker_budget (flat hx) hy.budget)
    rw [Hom.comp_L,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (core_iso X p))] at b
    rw [hx.rank.eq b (LinearEquiv.ofInjective _ i)]
    let A := P.submodule (fun i => (g.f (k i)).range)
    have incl : A ≤ F.range := by
      rw [← P.submodule_range]
      apply P.submodule_mono
      filter_upwards with i
      rintro _ ⟨x,rfl⟩
      exact ⟨x.1,rfl⟩
    refine le_of_eq_of_le (Eq.symm ?_) (P.target.length_mono incl)
    refine tendsto_nhds_unique (P.tendsto_submodule_length _)
      (slope_rescale ?_ t hk hs _ fun _ => rfl)
    exact fun n => ne_top_of_le_ne_top (hy.finite_all n) (E.length_submodule_le _)
  have rk := (P.target.length_range_add_length_ker F).trans tot
  have z : P.target.length F.ker = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left
      (a := ENNReal.ofReal (X.slope p)) ENNReal.ofReal_ne_top).mp ?_)
    rw [add_zero]
    exact (add_le_add_left large _).trans_eq rk
  rw [← LinearMap.ker_eq_bot, ← P.submodule_ker]
  apply bot_unique
  rw [← P.submodule_bot]
  let K := fun i => (f.f (k i)).ker
  let B := fun i => (⊥ : Submodule E.R (X.X (k i)))
  refine P.reflect _ _ (Point.Transfer.submoduleStable K)
    (Point.Transfer.submoduleStable B) ?_
  change P.target.h (P.submodule K : Set (P.Obj fun i => X.X (k i))) (P.submodule B) = 0
  rw [P.submodule_bot,P.submodule_ker]
  exact (P.target.length_submodule _).symm.trans z

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower
