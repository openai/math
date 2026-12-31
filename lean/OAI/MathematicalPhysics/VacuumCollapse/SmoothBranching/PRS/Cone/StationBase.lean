module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Uncapped stations

We use the same punctured cylinder and normalization as for the branching
construction. Here there is no cap (`α = 2`), so there is no need for local
Killing witnesses. Regularity uses the global intrinsic range test, with geometry
coefficients charged separately.

This file gives the notions and a solver contract `Station.API`, for use in the
independent-radiation argument. The API is for stations themselves; solving with
an interior fill is a different matter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Damping Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

/-- Vacuum station. Damping budget `M` need not require derivatives through `M`.
For solver applications use with both budgets at least `Render.coreLevel`. -/
structure VacGood (M k p : ℕ) (g : Tensor) : Prop where
  pos : 0 < p
  echo : Echo p g
  vac : grav g = 0
  intrinsic : Intrinsic 2 p g
  damped : Damped M g
  mem : (cdGauge k).mem g

/-- Gas station, not requiring CSS. -/
structure GasGood (p : ℕ) (y : Seed) : Prop where
  pos : 0 < p
  loops : Loops p y
  exact : stressOp y = 0
  intrinsic : IntrinsicSeed (gasMode 2) p y
  gentle : Gentle (gasBudget coreLevel) y.1
  mem : (seedC (gasMode 2) coreLevel).mem y

variable {M k p : ℕ} {g : Tensor} {y : Seed}

namespace VacGood

variable (h : VacGood M k p g)
include h

theorem base : Base g := h.damped.ma.base
theorem good : Good g := h.base.good
theorem cd : IsCd k g := h.mem.choose_spec.isCd
theorem loops : Loops p g := (loops_field _).mpr h.echo

theorem mono {M' k' : ℕ} (hM : M' ≤ M) (hk : k' ≤ k) : VacGood M' k' p g :=
  { h with damped := h.damped.of_le hM, mem := (cdGauge_drop hk).mem h.mem }

end VacGood

namespace GasGood

variable (h : GasGood p y)
include h

theorem base : Base y.1 := h.gentle.base
theorem good : Good y.1 := h.base.good
theorem damped : Damped coreLevel y.1 := h.gentle.damped.of_le (le_gasBudget _)
theorem cd : IsCd coreLevel y.1 := h.mem.choose_spec.1.isCd
theorem echo : Echo p y.1 := h.loops.fst.echo

end GasGood

namespace Station

/-- Solver interface at uncapped stations. `retract`: simultaneously through
higher orders, only asking proximity at one lower order; `twist`: a uniform
linear solution estimate including nearby stations; `gas`: a local retraction on
CSS seeds with correction controlled by residual (if the latter is sufficiently
regular). For continuity we give `SmoothNear` of order one. -/
class API : Prop where
  stable {M p : ℕ} {g : Tensor} (hM : coreLevel ≤ M) (h : VacGood M coreLevel p g) :
    ∃ ε > (0 : ℝ), ∀ {q : ℕ}, 0 < q → p ∣ q → ∀ {f : Tensor}, Echo q f → grav f = 0 →
      cdGauge coreLevel (f - g) ε → VacGood M coreLevel q f

  retract {M m p : ℕ} {K : Set Tensor}
    (hp : 0 < p) (hm : coreLevel + loss 1 ≤ m) (hmM : m ≤ M)
    (hc : (cdGauge m).Compact K) (h : ∀ g ∈ K, VacGood M m p g) :
    ∃ ε > (0 : ℝ), ∃ P : Tensor → Tensor, ∀ k ∈ Icc m M, ∀ {g : Tensor},
      Echo p g → IsCd (k : ℕ) g → (∃ g₀ ∈ K, cdGauge m (g - g₀) ε) →
      VacGood M (k - loss 1) p (P g) ∧
      (grav g = 0 → P g = g) ∧
      Gauge.SmoothNear (cdGauge k) (cdGauge (k - loss 1)) 1 P g

  twist (s : ℕ) :
    ∃ k ≥ s, ∀ {p : ℕ} {g : Tensor}, VacGood k k p g →
      ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {h : Tensor}, VacGood k k p h → cdGauge k (h - g) ε →
        ∀ (z : Circle) (R : Fin 2 → Tensor) (M : ℝ), LoopTwist p z R →
          (∀ i, divert h (R i) = 0) → (∀ i, cdGauge k (R i) M) →
          ∃ u : Fin 2 → Tensor, LoopTwist p z u ∧ (∀ i, gravLin h (u i) = R i) ∧
            ∀ i, cdGauge s (u i) (C * M)

  physical {p : ℕ} {y : Seed} :
    0 < p → Loops p y → stressOp y = 0 →
      Gentle (gasBudget coreLevel) y.1 → (seedC (gasMode 2) coreLevel).mem y →
      PhysicalDense (gasMode 2) p y → GasGood p y

  gas {p k : ℕ} {y : Seed}
    (hk : coreLevel + loss 1 ≤ k) (h : GasGood p y) (hg : Gentle (gasBudget k) y.1)
    (hm : (seedC (gasMode 2) k).mem y) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ P : Seed → Seed, ∀ {z : Seed},
      IsCSS z → seedC (gasMode 2) k (z - y) ε →
      GasGood p (P z) ∧ IsCSS (P z) ∧
      Gauge.SmoothNear (seedC (gasMode 2) k) (seedC (gasMode 2) (k - loss 1)) 1 P z ∧
      (stressOp z = 0 → P z = z) ∧
      ∀ d, cdGauge (k - 2) (stressOp z) d →
        seedC (gasMode 2) (k - loss 1) (P z - z) (C * d)

end Station

theorem VacGood.of_dvd [Station.API] {q : ℕ}
    (h : VacGood M k p g) (hM : coreLevel ≤ M) (hk : coreLevel ≤ k)
    (hq : 0 < q) (hpq : p ∣ q) : VacGood M k q g := by
  obtain ⟨ε, he, hs⟩ := Station.API.stable hM (h.mono le_rfl hk)
  have h' := hs hq hpq (h.echo.of_dvd hpq) h.vac
    (by rw [sub_self]; exact (cdGauge_valid _).zero_of_nonneg he.le)
  exact { h' with mem := h.mem }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
