module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Rendition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CapeSleeve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Comparing earnings after low edits

At the compact step, before and after edits of the low strip,
the summary from the full ahead preview agrees on the high
region. The two static systems used in that summary agree
there up to very high price; the sampling condition for
stability follows because any mark encountered would have to
read from low down.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false

public section

open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

local notation "zs" => ahead.slip
local notation "upper" => above ahead.hall.ann (0.09 * ahead.slip.dial.Ldiam)

private theorem silent [WalletTheory] {t c w} (ready : Clip.purse.Ready t c w)
    {a : Year.Cell} {l e neg z x}
    (hx : x ∈ Rotate.Samples ((zs).year.pen a 20000)
      (Rotate.offsets (ahead.stave .full a 0)) upper ((ahead.stave .full a 0).wing e)) :
    Coat.ofWind w 0 a l e neg (z, x) = 0 := by
  by_contra ink
  obtain ⟨y, hy, lo, -⟩ := Rendition.read ready ink hx
  have p := (zs).L_pos
  have bad := (Fuzzy.trans_right hy lo).two_mul (by positivity)
  linarith only [bad, p]

variable [E.Size] [G.Maker]

theorem Arch.tie [WalletTheory] [Cape.Ahead] [Sleeve]
    {c c' w w' g g'} (h : Cape.Cut c w g) (h' : Cape.Cut c' w' g')
    (beds : ∀ x ∈ upper, g 0 x = g' 0 x) {x} (hx : x ∈ upper) :
    Prize.Tie (100 * (zs).year.P 31) x (Cape.note c w g 0) (Cape.note c' w' g' 0) := by
  have lo : 40 * (zs).dial.a ≤ 0.09 * (zs).dial.Ldiam := by
    ezprice +sign [(zs).dial_a, (zs).L_price, (zs).L_pos, WalletTheory.seq.delta_lt_x,
      (zs).prices_a, (zs).pos]
  have hi : 0.09 * (zs).dial.Ldiam ≤ 0.10 * (zs).dial.Ldiam :=
    mul_le_mul_of_nonneg_right (by norm_num) (zs).L_pos.le
  refine Cape.Ahead.scepter.tie (Cape.ν_simple c) (Cape.ν_simple c')
    h.deal.eligible h'.deal.eligible lo hi ((Cape.ν_zero c).trans (Cape.ν_zero c').symm)
    beds (.inr ?_) hx
  intro i _
  simp only [Cape.jacket, Cape.ν_zero]
  intro _ e neg z y _ sample
  exact (silent h.ready sample).trans (silent h'.ready sample).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
