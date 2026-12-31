module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.OfWind

/-!
# Sampling a program after handoff

A nonzero mark read with a slope from the compact solver must
come from a good site (a programming tent). Thus it can only
be read when the region of interest meets a low aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Rendition

set_option autoImplicit false

public section

open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

local notation "zs" => ahead.slip

theorem read [WalletTheory] {t c w} (ready : Clip.purse.Ready t c w)
    {a : Year.Cell} {l e neg z x} {U : Set K4}
    (ink : Coat.ofWind w 0 a l e neg (z, x) ≠ 0)
    (hx : x ∈ Rotate.Samples ((zs).year.pen a 20000)
      (Rotate.offsets (ahead.stave .full a 0)) U ((ahead.stave .full a 0).wing e)) :
    ∃ y ∈ U, ahead.hall.level y ≤ 0.003 * (zs).dial.Ldiam ∧
      (zs).dial.Admit ahead.hall.ann 245 y := by
  suffices staged : Clip.Stageable a e x by
    apply WalletTheory.attic_pen staged (Sky.rest 0)
    rw [Clip.cabinet_lobby_rest]
    exact hx
  unfold Coat.ofWind Studio.Roster.ink Studio.Roster.field at ink
  split_ifs at ink with h m
  · let s : (Clip.cabinet true).Slot := ⟨a, ⟨l, h⟩, e, neg, m.1, m.2⟩
    refine Clip.stageable (s := s) (ready.sheltered_zero _ _ ?_)
    rw [Wind.program_zero]
    exact ink
  · exact (ink rfl).elim
  · exact (ink rfl).elim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Rendition
