module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Dossier for the actual years

Before calculating with the geometry we check the budgets and
compatibilities needed to call on the constructions. There are two
stages. First for the year in progress; then, after more construction
of soft metrics and nomination of the next, for a pair of years.

These combined checks are before activating packets, or even choosing
a toll schedule. We're just quoting the width at which we can afford the
nominations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc Stage Desk Relay

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

section
variable [Zoom] [Desk] [Compact] [Scenario]

/-- Width to use for the current nomination. -/
def wage : ℝ :=
  if (y).age = 0 then Warden.stipend y else (y).x * c 92

/-- Width to use for the next nomination. -/
def advance : ℝ := (y).x * c 98

structure Vault (s : Stagebill) : Prop where
  fresh : s.b.toTicket.vintage.Fresh
  coat : Coat s.w s.b.toTicket.vintage s.b.nom
  taut : Taut s.w Scenario.hall Scenario.venue s.b.nom
  relay : Scenario.lane = .main → s.OK Province.actual
  nom {v w t} : Round (y).time.inherited (y).time.slow (w-v) t →
    ∀ x, s.b.nom w (AxK.shiftT t x) = s.b.nom v x
  graze {v w t} : Round (y).time.inherited (y).time.slow (w-v) t →
    ∀ u r φ,
      let g := (s.b.ledger v).graze
      let g' := (s.b.ledger w).graze
      g'.x (u+t) r φ = g.x u r φ ∧ g'.ζ (u+t) r φ = g.ζ u r φ ∧
      g'.a (u+t) φ = g.a u φ

variable [RSky.Lamp] [Cast] [Hand]

abbrev todayBill [NomNow] : Stagebill := ⟨0, current, wage⟩
abbrev laterBill [NomNext] : Stagebill := ⟨1, ahead, advance⟩

abbrev both [NomNow] [NomNext] : Ensemble := ⟨todayBill, laterBill, true⟩
end

variable [RSky.Lamp] [Cast] [NomNow]

class Draw : Prop where
  today [Zoom] [Desk] [Compact] [Scenario] [Hand] : Vault todayBill

class NextDraw [NomNext] : Prop where
  later [Zoom] [Desk] [Compact] [Scenario] [Hand] : Vault laterBill
  joint [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    Scenario.lane = .main → both.OK Province.actual

end

/-!
## Toll choices

For the actual years we can afford the nomination and the geometry
with generic tolls. With the lite option on the next year, we can
even use the *current* year toll.

This file collects the options that are needed, certifies their
compatibility with the nomination and relay budget requirements,
and pairs them with the basic checks and periods needed for
either year.
-/

open Ultra ZoomCalc Stage Desk Relay Warden Calendar Rotate

variable [Request] [Design] [Forecast] [Block]

/-! ## Relay budgets -/

section
variable [Forecast.Ready] [Bell] [AlmanacTables] [Zoom] [Desk] [Compact] [Calendar]

local notation "y" => slip 0
local notation "z" => slip 1

/-- Cheap compared to the year fee (even the previous one). -/
theorem dw_mul (hl : lane = .main) {i} (hi : Run i) :
    dw * s 650 < (slip i).x := by
  have h := (patterns hl hi).x_base
  eprice [(slip i).pos, h, dw_nonneg]

theorem roomy_base (hl : lane = .main) {i} (hi : Run i)
    {w} (hw : w ≤ (slip i).x * c 98) (k r) :
    Roomy (Toll.base (slip i).year) i (slip i) w k r := by
  have u := tailored hl hi
  refine ⟨?_, fun _ => ?_, fun _ => ?_, i, .inr rfl, le_rfl, .inl rfl⟩ <;>
    change _ ≤ (slip i).x * c 99
  · eprice [u.finer_old, u.old_mul, hw, u.old_pos, dw_mul hl hi]
  · unfold rimFee; split <;> eprice [u.old_mul, u.old_pos]
  · eprice [u.pole_upper, u.old_mul, u.old_pos]

theorem roomy_lite (hl : lane = .main) {w} (hw : w ≤ (y).x * c 98) (r) :
    Roomy (Toll.base (y).year) 1 (z) w .lite r := by
  have u := tailored hl (i := 1) (run (by decide))
  have hs : (y).SendsTo (z) := sendsTo today
  refine ⟨?_, fun _ => ?_, fun _ => ?_, 0, .inl rfl, le_rfl, .inl rfl⟩ <;>
    change _ ≤ (y).x * c 99
  · eprice [u.finer_old, hw, dw_mul hl today]
  · dsimp only [rimFee]
    eprice [hs.old, u.old_pos]
  · eprice [u.pole_upper, hs.old, u.old_pos]

end

/-! ## Options -/

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Compact] [Scenario]
attribute [local instance] Scenario.calendar

local notation "y" => slip 0
local notation "z" => slip 1

structure Bid (s : Stagebill) (q : Survey) (t : Toll) : Prop extends Vault s where
  date : (s.i = 0 ∧ s.b.toTicket = nowTicket) ∨ (s.i = 1 ∧ s.b.toTicket = nextTicket)
  width : s.w ≤ (y).x * c 98
  rate : t = Toll.base s.b.slip.year ∨ (s.i = 1 ∧ q = .lite ∧ t = Toll.base (y).year)
  az {v v' a b} : Round (y).time.inherited (y).time.slow (v'-v) a →
    IntK (Scenario.hall.mz*b/(2*K.pi)) →
    NomMatch (Iso.az a b) Set.univ (s.b.nom v) (s.b.nom v')

section
variable [RSky.Lamp] [Cast] [Hand] [NomNow]

theorem today_bid [Archive] [Now] [Draw] (q) :
    Bid todayBill q (Toll.base (y).year) :=
  ⟨Draw.today, .inl ⟨rfl,rfl⟩,
   by
     change wage ≤ _
     unfold wage stipend
     split <;> eprice [(y).pos],
   .inl rfl, wage_nomMatch Now.paid.toGross⟩

variable [NomNext] [TrayBed] [Next] [NextDraw]

theorem later_bid (q) : Bid laterBill q (Toll.base (z).year) :=
  ⟨NextDraw.later, .inr ⟨rfl,rfl⟩, le_rfl, .inl rfl, wage_nomMatch Next.paid.toGross⟩

theorem lite_bid : Bid laterBill .lite (Toll.base (y).year) :=
  ⟨NextDraw.later, .inr ⟨rfl,rfl⟩, le_rfl, .inr ⟨rfl,rfl,rfl⟩, wage_nomMatch Next.paid.toGross⟩

end

namespace Bid

variable {s : Stagebill} {q t} (h : Bid s q t)
include h

theorem index : s.i = 0 ∨ s.i = 1 := h.date.imp And.left And.left

theorem ticket : s.b.toTicket = nowTicket ∨ s.b.toTicket = nextTicket :=
  h.date.imp And.right And.right

theorem hall : s.b.hall = Scenario.hall := by
  rcases h.ticket with h|h <;> rw [h] <;> rfl

theorem slip_eq : s.b.slip = slip s.i := by
  rcases h.date with ⟨hi,hd⟩|⟨hi,hd⟩ <;> rw [hd,hi] <;> rfl

theorem run : Calendar.Run s.i := Calendar.run (by have := h.index; omega)

theorem later (hi : s.i = 1) : s.b.slip = z := by rw [h.slip_eq, hi]

theorem x_mono : (y).x ≤ s.b.slip.x := by
  rw [h.slip_eq]
  rcases h.index with hi|hi <;> rw [hi]
  eprice []

theorem roomy [Forecast.Ready] (hl : Scenario.lane = .main) (r) :
    Roomy t s.i s.b.slip s.w q.crop r := by
  rcases h.rate with ht|⟨hi, hq, ht⟩
  · have hw := h.width.trans (mul_le_mul_of_nonneg_right h.x_mono (Nat.cast_nonneg _))
    rw [ht, h.slip_eq]
    exact roomy_base hl h.run (h.slip_eq ▸ hw) _ _
  · rw [ht, hq, h.later hi, hi]
    exact roomy_lite hl h.width r

theorem min_charge : (y).x * c 99 ≤ t.charge := by
  rcases h.rate with ht|⟨_,_,ht⟩ <;> rw [ht]
  · exact mul_le_mul_of_nonneg_right h.x_mono (Nat.cast_nonneg _)
  · exact le_rfl

theorem max_charge : t.charge ≤ s.b.slip.year.charge := by
  rcases h.rate with ht|⟨_,_,ht⟩ <;> rw [ht]
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right h.x_mono (Nat.cast_nonneg _)

theorem width_charge : s.w ≤ t.charge := by eprice [h.width, h.min_charge]

theorem cushion : 10^500 * (s.w + (y).x * c 69) ≤ t.charge := by
  eprice [h.width, h.min_charge]

theorem lining [ElemTheory] :
    Lining t.charge (base s.b.nom) s.b.hall.ann (zone s.b.toTicket.vintage) :=
  (h.coat.mono h.width_charge).lining h.fresh

end Bid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
