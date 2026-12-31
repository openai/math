module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.OfWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Keeping the allowances

We need the outgoing rescue programs at the Satin rating
(`Coat.Silk`). We take a merged station wind in the active cabinet
and freeze the spectator at zero.

* Uniformity and price are already promised per slot; we give them
  for the full roster ink and check reality by slot pairing.
* The beat condition gives the periods. We may roll the merged
  beat to next year's inherited spacing since it divides; this
  suffices to start the year after the handoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen.Print Rotate Stage Silo

variable [Request] [Design] [Forecast]

section
variable [Zoom]
  (r : Studio.Roster) (f : r.Slot → K4 → KC)

/-- To test a pair of signs, test paired slots and the zero pair. -/
private theorem signs (a l e σ)
    {P : (K4 → KC) → (K4 → KC) → Prop}
    (off : P 0 0) (on : ∀ s, P (f s) (f s.flip)) :
    P (sample (r.ink f) a l e σ) (sample (r.ink f) a l e (!σ)) := by
  unfold sample
  by_cases hl : l < r.staff.lanes
  · let k : r.staff.Lane := ⟨l, hl⟩
    by_cases g : r.enabled a (r.staff.batch k)
    · let s : r.Slot := ⟨a, k, e, σ, g.1, g.2⟩
      erw [Studio.Roster.ink_slot f s, Studio.Roster.ink_slot f s.flip]
      exact on s
    rw [Studio.Roster.ink_off f g, Studio.Roster.ink_off f g]
    exact off
  rw [r.ink_out _ hl, r.ink_out _ hl]
  exact off

private theorem satin_of_slots {s : Slip} {mz : K}
    (sparse : Sparse s.year (r.ink f))
    (uniform : ∀ i, UniformZ (s.x * c 75) (f i))
    (price : ∀ i, Price (16 * s.year.p 0) (f i))
    (paired : ∀ i x, star (f i x) = f i.flip x)
    (period : ∀ t z : K, IntK (s.time.inherited * t / (2*K.pi)) →
      IntK (mz*z/(2*K.pi)) → ∀ i x, f i ((Iso.az t z).pos x) = f i x) :
    Satin s mz (r.ink f) where
  sparse := sparse
  flat _ _ _ _ _ _ := rfl
  uniform a l e σ := signs r f a l e σ (P := fun g _ => UniformZ _ g)
    ⟨.const 0, fun _ => .const 0⟩ uniform
  price a l e σ x := signs r f a l e σ (P := fun g _ => Price _ (g x))
    Price.zero (fun i => (price i).apply x)
  conj a l e σ x := signs r f a l e σ (P := fun g h => star (g x) = h x)
    (star_zero _) (fun i => paired i x)
  periodic a l e σ t z u v x := signs r f a l e σ (P := fun g _ => g _ = g x)
    rfl (fun i => period t z u v i x)

end

section
variable [Zoom]
  {p : Purse} {w : Wind p.active}
  (h : p.Ready 16 .merged w)
include h

private theorem slot_uniform (i) : UniformZ (p.width 75) (w.f 0 i) := by
  have g : UniformZ (p.width 75) (w.program (Cadence.merged.project 0) i) :=
    Studio.uniform_freeze (h.f_joint i) 0
  rwa [Cadence.project_zero, Wind.program_zero] at g

private theorem slot_price (i) : Price (16 * p.z.year.p 0) (w.f 0 i) := by
  have g := h.f_price 0 i
  rwa [Cadence.project_zero, Wind.program_zero] at g

private theorem slot_pair : p.active.PairedProgram (w.f 0) (w.f 0) := by
  have g := h.paired 0
  rwa [Cadence.project_zero, Wind.program_zero] at g

private theorem slot_period {t z}
    (u : IntK (p.y.time.merged * t / (2*K.pi))) (v : IntK (p.h.mz * z / (2*K.pi))) (i x) :
    w.f 0 i ((Iso.az t z).pos x) = w.f 0 i x := by
  have g := (h.beats ![t, z, 0] ⟨v, rfl, u⟩ 0).2
  rw [Cadence.project_zero, add_zero, Wind.program_zero] at g
  exact congrFun (congrFun g i) x

end

section
variable [Block] [Forecast.Ready]

private theorem roll [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables] [Desk.Compact] {t : K}
    (u : IntK ((Calendar.slip 1).time.inherited * t / (2*K.pi))) :
    IntK ((Calendar.slip 0).time.merged * t / (2*K.pi)) := by
  have pos : (Calendar.slip 1).time.inherited ≠ 0 :=
    (Calendar.train Calendar.today.next).inherited_pos.ne'
  have r := Calendar.roll Calendar.today
  rw [zero_add] at r
  have g := r.mul u
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ pos] at g

end

variable [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

attribute [local instance] Scenario.calendar

class Dress : Prop where
  satin [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {w} :
    Clip.purse.Ready 16 .merged w →
    Satin (Calendar.slip 1) Scenario.hall.mz (ofWind w 0)

theorem makeDress [Forecast.Ready] : Dress where
  satin := by
    intro _ _ _ _ _ w h
    exact satin_of_slots (Clip.cabinet true).toRoster (w.f 0)
      (Dress.sparse w _) (slot_uniform h) (slot_price h) (slot_pair h)
      (fun _ _ u v => slot_period h (roll u) v)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Coat.makeDress

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat
