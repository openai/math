module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lilt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Chronicle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField PhysicalCascade Set
open scoped FastVector

variable [Scale] [Params]

namespace Lilt
open Activation

variable [Almanac] [Screens]

/-- Actual apparent exterior of wake. -/
class Latent : Prop where
  quiet : Ev i, ∀ (M : Mesh i), ∀ x ∈ R.region i, D i stop x ≤ 0.42 → curl M x = 0

variable [Overture] [Width] [Pilot]

class Guarded : Prop where
  garrison : Ev i, ∀ (a : Sky i), ‖a.1‖ ≤ (big 992 i)⁻¹ →
    |a.2.1 - 1| ≤ 0.5 → |a.2.2 - 1| ≤ 0.5 → ∀ g, Call a g →
    ∀ t ∈ times, ∀ x ∈ R.region i, D i t x ≤ 0.42 →
      ‖whirl a g t x‖ ≤ chilly 0.017 i

end Lilt

/-!
## How to get tails and wind payments on actual solutions

These are room-scale charges once the preparation and handoff
theorems supply size and coarsest accuracy. Tails are paid
separately on each side of the handoff, so we can also use the
early charge when **making** the handoff.
-/

namespace Activation

open Main
open scoped ContDiff

namespace R
open Cage

/-- Tail payment on a single field. -/
def Tail [Almanac] (i : ℕ) (t level price : ℝ) (w : R3 → R3) : Prop :=
  ∀ x ∈ region i, D i t x ≤ level → ‖w x‖ ≤ chilly price i

variable [Cloud]

/-- Coarse connection credited on chamber legs after writing. -/
structure LightAir (i : ℕ) (l : Chamber.Load) (I : Set ℝ) : Prop where
  ν : ∀ t ∈ I, l.ν t ≤ vpow (-1) i
  σ : ∀ t ∈ I, |l.σ t - 1| ≤ (big 800 i)⁻¹
  cool : ∀ t ∈ I, JetBoundOn 1 1 1 (l.H t - Cloud.sky i t) univ (big 800 i)⁻¹

/-- General estimates used on both legs. -/
structure Sea (i : ℕ) (w : Movie) (l : Chamber.Load) (I : Set ℝ) : Prop where
  sol : Chamber.Sol (AmbientField.P i) l w I
  air : LightAir i l I
  high_cost : ∀ t ∈ I, bcNorm 1 (w t) ≤ high 929 i

variable [Downbeat]

/-- Extra vorticity estimate on page. -/
def Breezy (i : ℕ) (w : Movie) : Prop :=
  ∀ t ∈ page i, ∀ x, ‖w t x‖ ≤ (big 589 i)⁻¹

variable [Almanac]

structure Seawall (i : ℕ) : Prop where
  page_tail {w l} : Sea i w l (page i) → Breezy i w →
    Tail i 0.18 0.40 0.0144 (w 0.18) →
    ∀ t ∈ page i, Tail i t 0.37 0.014 (w t)

/-- Available independently of full leaf fees. -/
class PageGuard : Prop where
  good : Ev i, Seawall i

variable [Castle]

/-- Extra vorticity estimate through remaining life. -/
def Flying (i : ℕ) (w : Movie) : Prop :=
  ∀ t ∈ rest i, ∀ x ∈ region i, ‖w t x - Castle.ω i t x‖ ≤ (big 920 i)⁻¹

structure Crosswind (i : ℕ) : Prop where
  rest_tail {w l} : Sea i w l (rest i) → Flying i w →
    Tail i (Downbeat.stop i) 0.37 0.014 (w (Downbeat.stop i)) →
    ∀ t ∈ rest i, Tail i t 0.34 0.0134 (w t)
  wind {w l} : Sea i w l (life i) → Breezy i w → Flying i w →
    ∀ t ∈ life i, ∀ x, ‖x‖ ≤ cash 219 i →
      ‖biotSavart (AmbientField.P i) (w t) x‖ ≤ big 301 i

variable [Tests.Cuts]

structure LeafGuard (i : ℕ) : Prop where
  fees {w l} : Sea i w l (life i) → Breezy i w → Flying i w → LeafFee i w l

class Guardline : Prop where
  good : Ev i, Seawall i ∧ Crosswind i ∧ LeafGuard i

end R

/-!
## Clearing up the mist

A tiny weather correction which needn't lie in either weather
space, but has clearance in the chamber core. On each side of
the handoff split it into regular (all Gevrey orders) and the
rest (very tiny locally). No need that the split fits together
across handoff.
-/

open R

variable [Almanac]

namespace R

structure Mist (i : ℕ) (w : Movie) :
    Prop extends Chamber.ClosedTwo (AmbientField.P i) w (life i) where
  cost : ∀ t ∈ life i, JetBoundOn m 1 1 (w t) univ (high 954.1 i)⁻¹
  core : ∀ t ∈ life i, ∀ x, ‖x‖ ≤ AmbientField.P i / 4 → 0.77 ≤ D i t x →
    ‖curl (w t) x‖ ≤ chilly 0.002 i

lemma Mist.zero (i) : Mist i 0 where
  toClosedTwo := .zero
  cost _ _ _ _ := JetBoundAt.zero.weaken (inv_nonneg.mpr (scalePower_pos ..).le)
  core _ _ _ _ _ := by
    rw [Pi.zero_apply, curl_op.zero, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

abbrev thin (i : ℕ) := (high 950 i)⁻¹

end R

abbrev Air (i) := Chamber.ClosedTwo (AmbientField.P i)
abbrev farRadius (i) := (cash 211 i)⁻¹
abbrev shortRadius (i) := (big 510 i)⁻¹

/-- Receipt to charge a velocity error on a chamber leg: `g` gives the
regular part, `f - g` is very cheap in the core. -/
structure Split (i) (f : Movie) (r : ℝ) (I : Set ℝ) (g : Movie) : Prop where
  air : Air i g I
  jet {t} : t ∈ I → ∀ k, JetBoundOn k 2 r (g t) univ (thin i)
  residual : Air i (f - g) I
  crude {t} : t ∈ I → JetBoundOn m 1 1 (f t - g t) univ (thin i)
  interior {t} : t ∈ I → ∀ x, ‖x‖ ≤ AmbientField.P i / 5 → 0.86 ≤ D i t x →
    JetBoundAt 2 1 1 (f t - g t) x (chilly 0.0015 i)

class Disperses [Downbeat] (i : ℕ) : Prop where
  early_mist {f} : Mist i f → ∃ g, Split i f (farRadius i) (page i) g
  late_mist {f} : Mist i f → ∃ g, Split i f (shortRadius i) (rest i) g

namespace R

class Dispersal [Downbeat] : Prop where
  disperses : Ev i, Disperses i

end R
end Activation
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
