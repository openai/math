module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Exposed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Office
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit

/-!
# Exposure: reuse the primary draw at a secondary booking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission Regional

namespace Ephemeris

variable {α : Preamble W} {e : Ephemeris α} {L : Daylight g.setup}

theorem Accepted.exposed [StandardLaw]
    (a : e.Accepted L) (sky : W.toPallas.YearReady) (amber : AmberLaw W L) :
    e.Exposed L where
  r lit := by
    obtain ⟨t, c⟩ := a.rooted.sky lit.good
    refine ⟨t, fun d => ?_⟩
    have b := a.rooted.books lit.good c d
    exact
      { q := g.clock.vol_zero
        backs := (amber.rvenue (lit.room d zero_lt_one) b).backs
        red := b.red (α.red_flag d)
        patron := fun _ pos => (amber.rvenue (lit.room d pos) b).patron
        claim := a.seeded.r lit c d }
  hall ok := by
    obtain ⟨t, c⟩ := a.rooted.sky (ok.bright 0).good
    refine ⟨t, fun d => ?_⟩
    have b := a.rooted.invites ok c d
    exact
      { q := g.clock.vol_zero
        backs := (amber.gvenue (Preamble.hall_room a.rooted.gu d zero_lt_one) b).backs
        red := b.red (α.glade_red_flag d)
        patron := fun _ pos => (amber.gvenue (Preamble.hall_room a.rooted.gu d pos) b).patron
        claim := a.seeded.hall ok c d }

  sea := by
    intro I U q w p ok lit
    obtain ⟨t, c⟩ := a.rooted.sky lit.good
    let cost := slotPrice g L W.scope
    obtain ⟨t', b₂⟩ := (α.secondary_hot cost ok).books sky q.good
    refine ⟨t', fun d => ?_⟩
    have b := a.rooted.books lit.good c d
    have b' : (α.secondary cost w).Books W.toPallas q.good U (w.glow.pal α.b)
        t' L w.glow.land (α.flag d) α.b.colors :=
      ⟨α.hot_flag d b₂.hot, b₂.fits, b₂.climate⟩
    refine
      { q := g.clock.vol_zero
        backs := (amber.rvenue (lit.room d zero_lt_one) b').backs
        red := b'.red (α.red_flag d)
        patron := fun _ pos => (amber.rvenue (lit.room d pos) b').patron
        claim := fun j pos => ?_ }
    exact amber.rtransfer (lit.room d pos) b b' (a.seeded.r lit c d j pos)
      le_rfl (le_max_right _ _) le_rfl

end Ephemeris
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
