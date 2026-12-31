module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# Gas-side eligibility for core creation

Cf. PRS I.G. Here we pursue the cap construction using a spacetime
metric with an ordinary regular center of spacetime. `Berth` gives
conditions at an anchor allowing us ultimately to approximate by
vacuum stations *while retaining attached cores*.

* `WeightedDense`: weighted version of `Render.PhysicalDense`.
* `Stage`: geometry of an actual core on the gas side.
  Exact exponent of convergence unimportant. Exact constancy in a
  neighborhood of the puncture is convenient to keep.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Center
open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

/-- A punctured constant. -/
def IsFlat (g : Tensor) : Prop :=
  g 0 = 0 ∧ ∃ a, ∀ x, x ≠ 0 → g x = a

/-- Gas core `y`, flat with metric `gL` near the tip and converging at
infinity to `yR`. The Einstein-gas equation is asked on the puncture. -/
structure Stage (m : ℕ) (y yR : Seed) (gL : Tensor) : Prop where
  mem : (seedC (gasMode 2) m).mem y
  base : Base y.1
  genuine : Carve.Genuine y
  flat : IsFlat gL
  left : ∃ r : ℝ, 0 < r ∧ (∀ x, rad x ≤ r → y.1 x = gL x) ∧
    (∀ u, rad u ≤ r → y.2 u = 0)
  right : ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
    (∀ x, x ≠ 0 → ‖y.1 x - yR.1 x‖ ≤ C * Real.exp (-σ * ell x)) ∧
    (∀ u p, u ≠ 0 → |y.2 u p - yR.2 u p| ≤ C * Real.exp (-σ * ell u))

/-- Linearized stress of perturbation dressed with weight (on metric
and launch), divided again by weight. -/
def dressedLin (Ω : Weight) (y x : Seed) : Tensor :=
  Ω.val⁻¹ • gravLin y.1 (Ω.val • x.1) - Carve.dg Ω.val y x

attribute [irreducible] dressedLin

/-- Approximate weighted solvability on conserved sources, all twists. -/
def WeightedDense (σ : ℝ) (y : Seed) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor), LoopTwist 1 z R →
    (∀ i, IsCd (1000000 + baseLevel : ℕ) (R i)) →
    (∀ i, divert y.1 ((Weight.ofPerm σ).val • R i) = 0) →
    ∀ ε > (0 : ℝ), ∃ (x : Fin 2 → Seed) (T : Fin 2 → Tensor),
      LoopTwist 1 z x ∧ (∀ i, (seedC (gasMode 2) (900 + baseLevel)).mem (x i)) ∧
      LoopTwist 1 z T ∧ (∀ i, cdGauge (800 + baseLevel) (T i) ε) ∧
      ∀ i, dressedLin (Weight.ofPerm σ) y (x i) = R i + T i

/-- Admission ticket for the core construction; to be used on
continuously self-similar regular gas stations. -/
def Berth (m : ℕ) (yR : Seed) : Prop :=
  (∀ σ : ℝ, 0 ≤ σ → WeightedDense σ yR) ∧ ∃ y gL, Stage m y yR gL

variable {m n : ℕ} {y yR : Seed} {gL : Tensor}

theorem Stage.mono (h : Stage m y yR gL) (hn : n ≤ m) : Stage n y yR gL :=
  { h with mem :=
      h.mem.imp fun _ hy => ⟨CdBall.lower hy.1 hn, hy.2.1, Gas.PhaseBall.of_le hy.2.2 hn⟩ }

theorem Berth.mono (h : Berth m yR) (hn : n ≤ m) : Berth n yR :=
  ⟨h.1, h.2.imp fun _ => Exists.imp fun _ h => h.mono hn⟩

open Filter

namespace IsFlat

variable {g : Tensor} (h : IsFlat g)
include h

theorem eq {x y} (hx : x ≠ 0) (hy : y ≠ 0) : g x = g y :=
  let ⟨_,ha⟩ := h.2
  (ha x hx).trans (ha y hy).symm

theorem const {x} (hx : x ≠ 0) : g =ᶠ[𝓝 x] fun _ => g x :=
  (eventually_ne_nhds hx).mono fun _ hy => h.eq hy hx

theorem scroll_eq (j : ℤ) : scroll j g = g := by
  funext x
  rw [scroll_apply]
  by_cases hx : x = 0
  · simp [hx]
  exact h.eq (by simpa) hx

theorem echo (p : ℕ) : Echo p g := congrFun (h.scroll_eq p)

open scoped ContDiff in
theorem cd (k : ℕ∞ω) : IsCd k g :=
  ⟨h.1, fun hx => contDiffAt_const.congr_of_eventuallyEq (h.const hx)⟩

theorem mem (k : ℕ) : (cdGauge k).mem g :=
  (h.echo 1).cd_mem one_pos (h.cd _)

theorem rpd_eq (i) : rpd i g = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx, rpd]
  rw [rpd, pd, (h.const hx).fderiv_eq]
  simp

open EAlg

theorem vac : grav g = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hf : rj2 g x = scaleJet2 0 (rj2 g x) := by
    simp [rj2_eq (h.cd _), rj1_eq, h.rpd_eq, rpd_zero, scaleJet2, scaleJet1]
    exact ⟨rfl,rfl⟩
  rw [grav, puncture_eq _ hx, hf, ein_scale_zero]
  simp

end IsFlat

theorem Stage.base_left (h : Stage m y yR gL) : Base gL := by
  obtain ⟨r,hr,agree,_⟩ := h.left
  have point (x : V 4) : ∃ g : Tensor, Base g ∧ met gL x = met g x := by
    obtain ⟨j,hj,_⟩ := exists_mem_Ico_zpow (div_pos hr (show 0 < rad x + 1 by
      have := rad_nonneg x; positivity)) one_lt_two
    have hj' := (le_div_iff₀ (by have := rad_nonneg x; positivity)).mp hj
    have he : rad (dy j x) ≤ r := by
      rw [rad_dy]
      refine le_trans ?_ hj'
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    refine ⟨_,h.base.recenter j, congrArg EAlg.mat ?_⟩
    exact ((agree _ he).trans (congrFun (h.flat.scroll_eq j) x)).symm
  constructor
  · intro x hx
    obtain ⟨g,hg,he⟩ := point x
    rw [he]
    exact hg.good _ hx
  · intro u hu
    obtain ⟨g,hg,he⟩ := point (place .i u)
    rw [ori, he]
    exact hg.tau u hu
  · intro u hu
    obtain ⟨g,hg,he⟩ := point (place .e u)
    rw [ori, he]
    exact hg.t u hu
  · intro u hu
    obtain ⟨g,hg,he⟩ := point (place .e u)
    rw [ori, he]
    exact hg.rear u hu

end Center
end

namespace Weight
open Carve
open scoped ContDiff
variable {Ω : Weight} {k : ℕ} {C : ℝ}

theorem Control.outward (h : Ω.Control k C) :
    OutwardWeight k Ω.val C where
  nonneg := zero_le_one.trans h.one_le
  pos := Ω.pos
  reg _ hx := (h.proper.smooth_val hx).of_le <|
    (WithTop.coe_natCast (α := ℕ∞) k).ge.trans (WithTop.coe_le_coe.mpr le_top)
  bound _ := h.cnorm_val
  inv _ := h.cnorm_inv
  growth _ y hx hy := (div_le_iff₀ (Ω.pos y)).mp <|
    h.growth hx hy (le_max_left ..) (le_max_right ..)

theorem Proper.outward (h : Ω.Proper) (k : ℕ) :
    ∃ C, OutwardWeight k Ω.val C :=
  (h.control k).imp fun _ => Control.outward

end Weight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
