module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# The target class

Payload regularity for tokens: a symbol bound in label space.
Basic calculus, and interaction with plots.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open Ep (K)

/-- Target with band `d` (in width units for tokens), cost `c`.
All-derivatives symbol bound at every point. In particular there
is **no** spatial decay or support requirement in this predicate. -/
@[expose] def Target (d c : ℝ) (F : ℋ (X 3 → ℂ)) : Prop :=
  ∀ x : ℋ (X 3), K.Sym d (-c) F x

namespace Target
open scoped Dominance Price

variable {d d' c c' : ℝ} {F G : ℋ (X 3 → ℂ)}

theorem pays (h : Target d c F) : K.Pays c F := /-impl-/
  fun x => (h x).kval

theorem congr (h : Target d c F) (he : Ev (F = G)) : Target d c G := /-impl-/
  fun x => (h x).congr (he.mono fun he => he.symm.eventuallyEq)

theorem mono (h : Target d c F) (hd : d ≤ d') (hc : c' ≤ c) : Target d' c' F := /-impl-/
  fun x => ((h x).kcost hd).kmono (neg_le_neg hc)

theorem zero : Target d c 0 := /-impl-/
  fun _ => .zero

theorem one : Target d 0 1 := /-impl-/
  fun _ => .const (by dominance)

theorem add (h : Target d c F) (h' : Target d c G) : Target d c (F + G) := /-impl-/
  fun x => (h x).add (h' x)

theorem neg (h : Target d c F) : Target d c (-F) := /-impl-/
  fun x => (h x).neg

theorem sub (h : Target d c F) (h' : Target d c G) : Target d c (F - G) := /-impl-/
  fun x => (h x).sub (h' x)

theorem mul (h : Target d c F) (h' : Target d c' G) : Target d (c+c') (F*G) := /-impl-/
  fun x => ((h x).kmul (h' x)).kmono (by price only)

variable {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [Module 𝕜 ℂ]
  [IsBoundedSMul 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {z : ℋ 𝕜}

theorem smul (h : Target d c F) (hz : K.Bd c' z) : Target d (c-c') (z • F) := /-impl-/
  fun x => ((Gauge.Sym.kconst hz).ksmul (h x)).kmono (by price only)

theorem smul_zero (h : Target d c F) (hz : K.Bd 0 z) : Target d c (z • F) := /-impl-/
  (h.smul hz).mono le_rfl (sub_zero _).ge

variable {ι : Type} {s : ℋ (Finset ι)} {u : ℋ (ι → X 3 → ℂ)} {p : ℝ}

theorem hsum (hs : K.Bd p (s.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Target d c (u i)) :
    Target d (c-p) (∑ i ∈ s, u i) := /-impl-/ by
  intro x
  refine ((Gauge.Sym.hsum_card (fun i hi => h i hi x)).mono ?_).congr ?_
  · dominance only [hs]
  evt []
  exact Filter.Eventually.of_forall fun _ => Finset.sum_apply ..

theorem plots_const (h : Target d c F) (k : PlotKind) : K.Plots k (fun _ => F) := /-impl-/
  fun x => .const_bd (h.pays x)

theorem shift (h : Target d c F) {v : ℋ (X 3)} (hv : K.Fine d v) :
    K.Plots .arc (fun t y => F (y + t • v)) := /-impl-/
  fun _ => Scale.plot_shift (fun y _ => h y) hv

/-- Update cost from value bounds. -/
theorem renew (h : Target d c F) (hp : K.Pays c' F) : Target d c' F := /-impl-/
  fun _ => Scale.sym_of_plot (fun y _ => h y) (fun y _ => hp y)
    (fun _ _ _ hv => h.shift hv _)

end Target

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
