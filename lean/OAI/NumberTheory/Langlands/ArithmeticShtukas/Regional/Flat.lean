module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Flat booking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable {W : Pallas g} {I : Type} {U : UFrame I} {L : Daylight g.setup}
variable {p : Pass g W.T.K I}
variable {c : County g W.T.K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {s : Sign} {fc : Col → g.clock.Color}

lemma flat {X : Col → g.clock.Color}
    (hq : p.v.d.p ∉ g.S₀)
    (zero : p.v.k = 0) (colors : ∀ i, x.colors i = X) :
    (p.v.hover x (W.scope p.v.d hq)).base =
      fun _ => g.plainLag (W.scope p.v.d hq) 0 X := by
  funext i
  change g.plainLag _ (p.v.k i) (g.clock.fold _ (g.d.highFold (p.v.k i)) ∘ x.colors i) = _
  rw [zero, colors]
  congr 1
  funext b
  simp only [Function.comp_apply, ClockData.fold, Lists.lag_highFold, Pi.zero_apply,
    Lists.highLag_zero, neg_zero, ClockData.shift_zero]

lemma Pass.Hot.flat_books [VelocityKit.{0}] (Y : W.YearReady)
    {hq : p.v.d.p ∉ g.S₀}
    (e : p.Hot (slotPrice g L W.scope) U c x s fc)
    {t : AlleyTerrain (W.scope p.v.d hq)}
    (level : (p.v.hover x (W.scope p.v.d hq)).base = fun _ => t) :
    p.Books W hq U x t L c s fc := by
  have fitting := (e.world_fitting Y hq).fits
  rw [level] at fitting
  obtain ⟨_, fits⟩ := fitting.exists
  exact ⟨e, fits, fits.legal.climate (by rw [level]; exact .of_forall fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
