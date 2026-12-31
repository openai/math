module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Weather
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf.Light
import OAI.NumberTheory.Langlands.LatticeModifications.TrackClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MenuClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.FiligreeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Gloaming
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications Clearance
open scoped AG.Concrete Concrete
variable [Zenith]

theorem weather : ∀ᶠ t in season, Weather t.W.tree t.d t.r := by
  have := Concrete.radial
  filter_upwards [seller, tendsto_day.eventually Day.port] with t sell port
  refine indoor ?_ sell
  intro i
  exact (port (t.W.booking i.val i.property (t.g.strong _ i.property))).ignition.fuel

theorem illuminated : ∀ᶠ t in season,
    ∀ (d : Donor t.W.T.K) hd,
      ∃ s : Shelf t.g (t.W.scope d hd), s.Illuminated t.r := by
  have := Concrete.radial
  have := haveBridge
  filter_upwards [dusk] with t lit d hd
  exact Shelf.illuminate (Closure.menu _
    (t.g.arcRise_ordinary (t.W.scope d hd)) ((t.W.scope d hd).portrait Unit)) (lit _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
