module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Prices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Transport: comparing calendar fees

This is the final step for the packages `MusicTheory` and `CrystalTheory`.
See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Clock

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

section
open scoped ZoomCalc.KGrow
variable [Zoom] {a : Wave} (h : a.Valid)
include h

/-- Longitude probes. In the short regime this is still below the
fee of the precession rate; in the long regime it's chosen as a
fraction of the ridge width fee. -/
theorem probes :
    0 < a.j ∧ 100*a.j ≤ a.mist ∧
    a.p.delay ≤ a.j ∧ a.premium ≤ a.j := by
  unfold Harbor.Port.delay Wave.j
  split
  · rename_i hs
    rw [Wave.premium, ite_eq_left hs]
    eprice [h.short hs, h.ladder]
  · rename_i hs
    eprice [h.dw,h.premium,h.wide_long hs,h.wide_mist]

theorem fees :
    0 ≤ a.p.w ∧ a.p.w ≤ 0.05 * a.baseCost ∧ a.p.w ≤ a.mist := by
  unfold Harbor.Port.w Harbor.width
  eprice [h.dw,h.ladder.2.1]

theorem fog : a.j ≤ a.mist := by
  linarith only [(probes h).1, (probes h).2.1]

theorem spin : a.p.s ≤ 1 ∧ a.d 640 ≤ a.p.s^2 / 2000 := by
  kgrow [h.s_eq, h.d_eq 640, h.small]

theorem gap2 : a.d 258 + 4 * a.d 640 ≤ a.d 257 := by
  kgrow [h.d_eq 257, h.d_eq 258, h.d_eq 640, h.small]

theorem score : Score a where
  valid := h
  core := h.core_mem.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  ridge := h.ridge_core
  zone _ hc := by
    obtain ⟨lo,hi⟩ := h.ridge_mem hc
    kgrow [lo,hi]
  buffer := a.buffer_core
  buffer_axis := a.buffer_axis
  buffer_ridge := a.buffer_ridge
  w := (fees h).1
  reserve := (fees h).2.1
  cheap := (fees h).2.2
  delay := (probes h).2.2.1
  j := (probes h).1.le
  fog := fog h
  gap := by eprice [a.y.pos,fog h]
  spare := by eprice [a.y.pos]
  chord := by eprice [a.y.pos]
  beat := by eprice [a.y.pos]
  late := by eprice [a.y.pos]
  τpos := h.τ.pos
  period := ⟨_,h.premium.1,(probes h).2.2.2,h.τ.exactPrice⟩
  clock_add := a.clock_add
  loop := h.loop_time
  turn g := by
    rw [Wave.clock,g.v,a.shift_zero,add_zero]
    exact h.turn_time g
  slow := h.slow.exactPrice
  power := (h.pow _).price.mono (by unfold Wave.baseCost; apply le_of_eq; ring)
  spin := ⟨h.ps.pos.le,(spin h).1⟩
  gap1 := by kgrow [h.d_eq 258, h.d_eq 259, h.small]
  gap2 := gap2 h
  tiny := by kgrow [h.d_eq 257, h.small]
  tiny2 := (spin h).2
  nonneg := (h.dp _).pos.le

theorem travel :
    Price (-(a.w 160)) a.travel ∧ 2 * mon (2*a.w 160) ≤ a.travel := by
  have t : 0 < a.w 160 := by eprice [a.y.pos]
  unfold Wave.travel
  split
  · kgrow [t]
  rename_i hy
  have b : 0 ≤ a.mw ∧ a.mw ≤ a.w 160 := by
    eprice [h.x_ge 2 (by omega),h.dw,a.y.pos]
  kgrow [h.slow.exactPrice,h.slow.pos,t,b]

theorem concert : Concert a where
  toScore := score h
  fog_pos := by eprice [a.y.pos]
  chord_cheap := by eprice [a.y.pos]
  chord_high := by eprice [a.y.pos]
  beat_fog := by eprice [a.y.pos]
  beat_cheap := by eprice [a.y.pos]
  beat_high := by eprice [a.y.pos]
  beat_fee := by eprice [a.y.pos]
  travel := (travel h).1
  duration := (travel h).2
  open_pos := by eprice [a.y.pos]
  chime_fee := by eprice [a.y.pos,fog h]

theorem long_fee (hy : ¬ a.y.age.val ≤ 20) : a.baseCost ≤ a.j := by
  rw [Wave.j, ite_eq_right hy]
  eprice [h.wide_long hy, h.dw]

theorem wide (hy : ¬ a.y.age.val ≤ 20) (f : Firm a) (ch : Choir a.p a.peak) : Wide a where
  toFirm := f
  choir := ch
  peak_mem := by
    apply a.subset_pad
    show |a.peak - a.peak| ≤ 53 * a.δ
    kgrow [h.δ.pos]
  jpos := (probes h).1
  δ x hx := by
    rw [← neg_sub,Wave.j,ite_eq_right hy]
    exact (h.ridge_price hx).neg.mono (by eprice [h.cut.wide_pos])
  cv := by linarith only [(fees h).1,(fees h).2.1,long_fee h hy]
  mass := h.pm.low.mono (long_fee h hy)
  premium := (probes h).2.1
  read_m := h.read_pow (s 800)
  read_τ := by rw [Wave.τ, ite_eq_right hy]; exact h.read_period
  no_shift _ := by rw [Wave.shift, ite_eq_right (by omega)]

theorem clearance [ArcTheory] [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory]
    [TransferTheory] [FilterTheory] (ch : Choir a.p a.peak) : Cone.Clearance a := by
  have f := (score h).firm
  by_cases hy : a.y.age.val ≤ 20
  · apply clear_short a f h.ps.exactPrice
    · rw [Wave.j,ite_eq_left hy]
      eprice [h.short hy]
    · eprice [h.ladder.2.1,h.dw]
    · rw [Wave.j,ite_eq_left hy]
      eprice [h.short hy]
  exact (wide h hy f ch).clear

end

theorem music [ArcTheory] [GenericTheory] : MusicTheory :=
  ⟨fun _ h => (score h).music⟩

theorem crystal [ArcTheory] [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory]
    [TransferTheory] [FilterTheory] [FourierTheory] [Glow.Theory] : CrystalTheory :=
  ⟨fun _ h => (concert h).plays (clearance h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.RSky.Crystal.Clock.music SmoothBranching.ADS.Ext.RSky.Crystal.Clock.crystal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Clock
