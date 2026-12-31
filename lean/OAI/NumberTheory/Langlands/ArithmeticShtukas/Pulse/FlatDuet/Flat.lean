module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs

/-! Observation lemma: preserving activation and distance via emission. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

/-- axes:overlap chord argument, internal interface. -/
class FlatDuet : Prop where
  struck {G : Geo finiteKit} [Split G] [Control G]
      {W : Lab finiteKit} {D : ALab finiteKit} {z : W → D} {t : ℝ}
      {x r : State G D.lab} :
    Caps D x 0 t → Caps D r 0 t →
    Emits D r x → Struck (listen D z r) → Struck (listen D z x)
  dist {G : Geo finiteKit} [Split G] [Control G]
      {W : Lab finiteKit} {D : ALab finiteKit} {z : W → D} {t : ℝ}
      {x y r : State G D.lab} {X Y : State G W} :
    Caps D x 0 t → Caps D y 0 t → Caps D r 0 t →
    Emits D r x → Emits D r y → Struck (listen D z r) →
    Heard D z t x X → Heard D z t y Y → dist X Y = dist x y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
