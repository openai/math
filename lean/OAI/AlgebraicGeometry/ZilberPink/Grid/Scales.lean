module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action

/-!
Type of raw wavelets.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

def ScaleCap : Therm := ⟨1/4, 3/4, by norm_num⟩

theorem rig_width : ScaleCap.width = 1/2 := by norm_num [ScaleCap,Therm.width]

abbrev LocalScale (a : Arena) := ℤ × ℤ → ComplexState a ScaleCap Unit
abbrev ScaleFamily := ∀ e : Engine, LocalScale e.arena

namespace Rig

def lower : Therm.unit.Span :=
  ⟨1/4, by constructor <;> norm_num [Therm.unit]⟩

def higher : (Therm.unit.top lower).Span :=
  ⟨3/4, by constructor <;> norm_num [Therm.top,lower,Therm.unit]⟩

def clip {a : Arena} {I : Type} [Finite I] (x : StateSpace a .unit I) : StateSpace a ScaleCap I :=
  (x.sliceHigh lower).sliceLow higher

end Rig

end OAI.AlgebraicGeometry.ZilberPink.Grid
