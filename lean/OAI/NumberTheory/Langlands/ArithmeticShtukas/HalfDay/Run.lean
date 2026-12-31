module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Execute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ServeRation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw.RayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BarePlus
import OAI.NumberTheory.Langlands.LatticeModifications.DayPlusLaw.ClosePlus
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.OpenPantry
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermostatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ShopClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem ground : ∀ᶠ t in season, t.W.Ground := by
  exact (passport.and promenade).mono fun t ⟨pass, walk⟩ =>
    let W := t.W
    let q := W.bg.fuel t.g.setup
    have gnd : W.Ground :=
      { runway :=
          { flight := fun _ => pass.flight (W.τ _)
            probe := fun hd _ => pass.probe (W.τ _) hd }
        access :=
          { visit := by
              intro d hd I J U V b c p x y T D a ok
              exact pass.arrives hd q a ok rfl
            probe := fun hd ss e d => pass.exposure (W.τ _) hd q ss e d rfl }
        rCharter := walk.rb q
        gCharter := fun ss s => walk.gb ss (W.τ s) q
        audit := fun ss s => pass.inspected (W.τ s) q ss
        enlarge := by
          intro S S' ss inc s I U x D
          exact pass.upgrade (W.τ s) q inc ss }
    gnd

private theorem both :
    ∀ᶠ t in season, t.W.Hearth ∧ t.W.Stores := by
  have := cableKit
  have := sprintKit
  have := Supply.Vacuum.VacuumKit.proved
  have := Kiln.thermostatClosure
  have := Lander.shopFloorKit
  have := Dust.chartKit
  filter_upwards [tendsto_day.eventually Day.ecology,
    tendsto_day.eventually Day.perennial] with t eco per
  have pos := t.day.hd
  constructor
  · intro d hd
    have pack := eco.gains (W := t.day.W) pos per d.p (t.W.strong d hd) d.eval
      (t.W.scope d hd)
    exact ⟨_, pack.cafe, pack.house.toWarm⟩
  · intro d hd
    have pack := eco.gains (W := t.day.W) pos per d.p (t.W.strong d hd) d.eval
      (t.W.scope d hd)
    exact ⟨_, pack.toStock.register pos (per _)
      (eco.winter _ (t.W.strong d hd) _) pack.cafe.docks⟩

theorem hearth : ∀ᶠ t in season, t.W.Hearth := by
  exact both.mono fun _ => And.left

theorem stores : ∀ᶠ t in season, t.W.Stores := by
  exact both.mono fun _ => And.right

theorem executed : ∀ᶠ t in season, t.W.Executed := by
  have := cableKit
  have := ticketKit
  have := Emission.bareDepotLaw
  have := DayPlusLaw.proved
  have := RayLaw.proved
  have := Supply.standardLaw
  filter_upwards [ground, both, value] with t g h val
  have := t.g.hasDonors t.W.T.K
  exact Hanger.execute (Emission.BareLaw.valid _ _).toLaw (Emission.barePlus _)
    (Rush.tempo_valid Supply.StandardLaw.main_valid) g h.1 val

theorem rationed : ∀ᶠ t in season, t.W.Rgov.Rationed := by
  filter_upwards [executed, ground, both] with t exe g h
  exact exe.seal.rationed g.access h.2

theorem gRationed :
    ∀ᶠ t in season, ∀ S, t.g.S₀ ⊆ S → ∀ s, (t.W.G S s).GRationed s := by
  filter_upwards [executed, ground, both] with t exe g h
  have := t.g.hasDonors t.W.T.K
  exact fun _ => exe.seal.gRationed g.access h.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
