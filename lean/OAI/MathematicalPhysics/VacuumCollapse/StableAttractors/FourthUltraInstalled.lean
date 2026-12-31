module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Canonical media and working scales

Conclusions about these fields are exported in `InstalledAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

section
namespace Slab.SM
open scoped Classical

/-- Bundle a function as a smooth periodic field if possible. -/
def bundle {d : ℕ} {P : Torus.Z 3 → X d} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X d → E) : SM P E :=
  if h : ∃ g : SM P E, g.val = f then h.choose else 0

open scoped ContDiff in
theorem bundle_eq {d : ℕ} {P : Torus.Z 3 → X d} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}
    (smooth : ContDiff ℝ ∞ f) (per : ∀ x k, f (x + P k) = f x) :
    (bundle (P := P) f).val = f := by
  have h : ∃ g : SM P E, g.val = f := ⟨⟨f, smooth, per⟩, rfl⟩
  rw [bundle, dite_eq_left h]
  exact h.choose_spec

end Slab.SM
end

namespace Fourth.Ultra

open Slab
open Ep (K)

variable [Epoch]

/-- Canonical medium of each region. -/
def std [Cur] (R : Region) (k : Shape) : Medium k.Idx :=
  SM.bundle (k.wave R.frozen R.actual)

/-- A larger-cap perturbation of the canonical interior medium. -/
structure Close (k : Shape) (G : ℋ (Medium k.Idx)) : Prop where
  symm : Ev (∀ z i j, (G z).p.c i j = (G z).p.c j i)
  band : (View.all K _).Band 0 100 (-Epoch.big 1000000) (G - std .interior k : Medium k.Idx).val

/-- Working ultra scale for exterior continuation. -/
def xScale : Scale := Ep.H.power (Epoch.big 19320000) (Epoch.big_pos _)

theorem powers_xScale : Ep.H.Powers (Epoch.big 19320000) xScale :=
  Ep.H.powers _ _

/-- Lane used for exterior continuation (both sides). -/
def xLane : Lane := ⟨-0.5, Epoch.tiny 19310000, 0, le_rfl⟩

omit [Epoch] in
theorem early_xLane : Early 19310001 xLane :=
  (Early.tiny (by decide : 19310000 < 19310001)).map (fun a => Lane.mk (-0.5) a 0 le_rfl)

end Fourth.Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
