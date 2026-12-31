module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymIter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Bridge between coordinate symbols and absolute jet bounds

For example, suppose Cur-control of the coordinate jets in a region gives
`ordinary.Sym` at arbitrary sequences of points. Then `Sym.jetBound` with an
arbitrarily slow divergent factor can be used to obtain an actual uniform
bound by overspill. This bridge to `JetBound` (which uses iterated Fréchet
derivatives) is convenient for applying standard PDE results.

Also an axes instance in `Wave.Nested` for two-index arrays.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology

variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : ℋ (E → F)} {x : ℋ E} {ε M : ℋ ℝ}

namespace Wave.Nested

scoped instance [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Axes (ι → κ → ℝ) (ι × κ) where
  vec i j k := if (j, k) = i then 1 else 0
  coord i := (ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj i.1 : (ι → κ → ℝ) →L[ℝ] _)
  ext h := funext fun j => funext fun k => h (j, k)
  self i := by exact ite_eq_left rfl
  ne h := by exact ite_eq_right h

end Wave.Nested

open Gauge Wave

theorem Gauge.Sym.jetBound [Finite ι] (h : ordinary.Sym n f x 1 ε)
    (hM : Tendsto @M curU atTop) : Ev (JetBound n f x (M * |ε|)) := /-impl-/ by
  have hbound : Ev (∀ k ∈ Iic n, ‖iteratedFDeriv ℝ k f x‖ ≤ M * |ε|) := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun k hk => ?_
    obtain ⟨c, hc⟩ := h.iter_one k (Nat.cast_le.mpr hk)
    filter_upwards [hc, hM.eventually (eventually_ge_atTop c)] with i hi hm
    exact hi.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  evt [h.uc n le_rfl, hbound] with hs hb
  exact ⟨hs, hb⟩

theorem CvJet.jetBound [Finite ι] {f₀ : E → F} {x₀ : E} (h : CvJet n f x f₀ x₀)
    (hM : Tendsto @M curU atTop) : Ev (JetBound n f x M) := /-impl-/ by
  simpa using h.sym.jetBound hM

theorem Gauge.Sym.of_jetBound {P : Gauge} (h : Ev (JetBound n f x M)) (hM : P.Dom M ε) :
    P.Sym n f x 1 ε := /-impl-/ by
  refine Sym.of_iter_one (fun k hk => h.mono fun hb => hb.smooth.lower hk) fun k hk => ?_
  exact hM.mono_left (h.mono fun hb => (hb.bound k (Nat.cast_le.mp hk)).trans (le_abs_self _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
