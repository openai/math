module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Checks for the actual nomination geometry

We now gather the budgets enabled by width controls, registration,
the year margins and quietness of the annulus. We put them together
with the periods and graze estimates to satisfy the input checks
for each of the two nominations, and to allow their simultaneous
use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open Ultra ZoomCalc Stage Desk Relay Calendar Harbor RSky

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-! ## The grazing data -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Script] [Zoom] [Desk] [Compact] [Scenario]

public theorem port_dw : scenario.dw = dw := by
  dsimp only [scenario]
  split
  · exact (dw_late ‹_›).symm
  · exact (dw_early ‹_›).symm

variable [Bell] [AlmanacTables]

theorem dw_first (hy : (y).age = 0) : dw = 1 :=
  dw_early (today.early (hy ▸ by decide))

/-- The slow mesh: allows the shift even if we change the observer. -/
public theorem time_first (hl : Scenario.lane = .main) (hy : (y).age = 0)
    {a t} (hr : Round (y).time.inherited (y).time.slow a t) :
    scenario.Time (a / scenario.slow + t) := by
  rw [year_slow today, ite_eq_left ⟨hl, hy⟩] at hr
  refine ⟨_, hr.slow, .inr ⟨port_dw.trans (dw_first hy), ?_⟩⟩
  change a / slow + t = _ * (2*K.pi / slow)
  have := tag_slow.pos
  have := K.pi_pos
  field_simp

variable [Forecast.Ready]

/-- The fast mesh: allows the shift, without observer change. -/
public theorem time_later (hl : Scenario.lane = .main) (hy : (y).age ≠ 0)
    {a t} (hr : Round (y).time.inherited (y).time.slow a t) :
    scenario.Time t := by
  refine ⟨_, (harbor today hl hy).mul hr.fast, .inl ?_⟩
  change t = _ * (multiple * (2*K.pi / slow))
  have := tag_slow.pos
  have := tag_multiple.pos
  have := (train today).inherited_pos
  have := K.pi_pos
  field_simp
end

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script]

section
variable [Zoom] [Desk] [Compact] [Scenario]

/-- Fairness on main, period for every lane. -/
structure Matches (g : K → Grazing K) : Prop where
  fair : Scenario.lane = .main →
    Grazing.Fair dw Scenario.hall.d Scenario.hall.m slow g
  period {v w t} : Round (y).time.inherited (y).time.slow (w-v) t →
    ∀ u r φ, (g w).x (u+t) r φ = (g v).x u r φ ∧
      (g w).ζ (u+t) r φ = (g v).ζ u r φ ∧
      (g w).a (u+t) φ = (g v).a u φ

variable [T.Glide.Early] [FrontTheory] [Lamp] [Lit] [Cast] [Hand]

omit [Lamp] [Lit] [Cast] [Hand] in
theorem matches_blank : Matches (fun _ => .blank) where
  fair _ := .blank FrontTheory.conditions.coins.d.pos.le FrontTheory.conditions.coins.m.pos.le
  period _ _ _ _ := ⟨rfl, rfl, rfl⟩

omit [T.Glide.Early] [FrontTheory] [Cast] [Hand] in
theorem lamp_free (hl : Scenario.lane = .main) (hy : (y).age = 0) (r : Slip) :
    Matches (Lamp.k Scenario.world r) where
  fair _ := by rw [← port_dw]; exact (Lit.main hl r).fair
  period {v w t} hr u r' φ := by
    refine (Lit.main hl r).period _ _ _ _ _ _ _ (time_first hl hy hr) ?_
    rw [add_sub_cancel_left, mul_add,
      mul_div_cancel₀ _ (show scenario.slow ≠ 0 from tag_slow.ne_zero)]

variable [Forecast.Ready]

omit [T.Glide.Early] [FrontTheory] [Cast] [Hand] in
theorem lamp_fixed (hl : Scenario.lane = .main) (hy : (y).age ≠ 0) (r : Slip) :
    Matches (fun _ => Lamp.k Scenario.world r 0) where
  fair _ := by rw [← port_dw]; exact (Lit.main hl r).fixed
  period hr u r' φ := by
    refine (Lit.main hl r).period _ _ _ _ _ _ _ (time_later hl hy hr) ?_
    rw [add_sub_cancel_left, sub_self, zero_add]

theorem matches_current [NomNow] : Matches (fun v => (current.ledger v).graze) := by
  dsimp only [current]
  split
  · exact matches_blank
  split
  · exact lamp_fixed ‹_› ‹_› y
  · exact matches_blank

theorem matches_ahead [NomNext] : Matches (fun v => (ahead.ledger v).graze) := by
  dsimp only [ahead]
  split
  · split
    · exact lamp_free ‹_› ‹_› z
    · exact lamp_fixed ‹_› ‹_› z
  · exact matches_blank

omit [Forecast.Ready] [FrontTheory] in
theorem graze_equal [NomNow] [NomNext] (hl : Scenario.lane = .main) (hy : (y).age ≠ 0)
    (v : K) : (current.ledger v).graze = (ahead.ledger v).graze := by
  dsimp only [current, ahead]
  rw [ite_eq_right hy, ite_eq_left hl, ite_eq_left hl, ite_eq_right hy]
  exact congrFun ((Lit.main hl y).indep z) _

end

/-! ## Comparing the nominations -/

open Warden

public theorem next_nom_vs_now [Cast] [NomNow] [TrayBed] [NomNext] [Home] [Tray] [Next]
    [Zoom] [Desk] [Compact] [Scenario] [Hand] (v x) :
    Price ((y).x * (y).page.v 221) (NomNow.g v x - NomNext.g v x) := by
  rw [← neg_sub, ← sub_add_sub_cancel (NomNext.g v x) (TrayBed.g v x)]
  refine ((Next.pair v x |>.mono ?_).add (Tray.pair _ _)).neg
  rw [show (z).x = (y).f from (sendsTo today).x]
  eprice [(y).pos]

/-! ## Current year -/

section
open scoped KArith
variable [Zoom] [Desk] [Compact] [Scenario]

omit [Aperture] [Vista] in
theorem wage_bound : wage ≤ (y).x * c 95 := by
  unfold wage stipend
  split <;> eprice [(y).pos]

omit [Aperture] [Vista] in
theorem advance_bound : advance ≤ (z).x * c 95 := by
  rw [advance, show (z).x = (y).f from (sendsTo today).x]
  eprice [(y).pos]

variable [Cast] [Archive] [NomNow] [Hand] [Now] [Entry]

theorem wage_taut : Taut wage Scenario.hall Scenario.venue NomNow.g := by
  unfold wage
  split
  · next h =>
    rw [funext (Now.zero h)]
    exact Entry.budget.paid.taut
  · exact Now.paid.taut

theorem wage_coat [T.Glide.Early] [T.Fill.Entry] (hf : nowTicket.vintage.Fresh) :
    Coat wage nowTicket.vintage NomNow.g := by
  unfold wage
  split
  · next h =>
    rw [funext (Now.zero h)]
    exact coat_repair hf Entry.budget T.Fill.Entry.holds.mink
  · exact coat_now hf

theorem wide_current [Rider] [Cordial]
    (hl : Scenario.lane = .main) (hy : (y).age = 0)
    (v x) (hx : |Scenario.hall.level x| ≤ Scenario.hall.d ^ s 630 / 100) :
    NomNow.g v x = Scenario.hall.ann.gCart x := by
  rw [Now.zero hy]
  have e : Scenario.hall.d ^ s 630 * 1000 ≤ Scenario.hall.ann.a * Scenario.hall.ann.quiet :=
    (Cordial.ok hl).quiet (dw_first hy)
  apply Entry.budget.central
  karith [hx, e, abs_nonneg (Scenario.hall.level x)]
end

variable [Forecast.Ready] [T.Glide.Early] [FrontTheory]
variable [T.Glide.Safe] [T.Fill.Entry]
variable [Lamp] [Lit] [Cast]

public theorem draw [NomNow] [Archive] [Entry] [Now] [Rider] [Cordial] : Draw where
  today := by
    intros
    refine ⟨fresh_now, wage_coat fresh_now, wage_taut, ?_, ?_, fun hr => matches_current.period hr⟩
    · intro hl
      exact
        { edition := FrontTheory.now
          hall := rfl
          index := Or.inl rfl
          taut := wage_taut
          nonneg := (wage_coat fresh_now).minWidth
          width := wage_bound
          near := Now.near
          wide := wide_current hl
          fair := matches_current.fair hl }
    · intro v w t hr x
      simpa only [add_sub_cancel] using! Now.paid.time hr v x

/-! ## Next year -/

variable [TrayBed] [NomNext] [Next]

theorem future_vault [Zoom] [Desk] [Compact] [Scenario] [Hand] : Vault laterBill where
  fresh := fresh_next
  coat := coat_next fresh_next
  taut := Next.paid.taut
  relay hl :=
    have hs : (y).SendsTo (z) := sendsTo today
    { edition := FrontTheory.next
      hall := rfl
      index := Or.inr rfl
      taut := Next.paid.taut
      nonneg := (coat_next fresh_next).minWidth
      width := advance_bound
      near := show Near _ (z).oldX _ from hs.oldX ▸ Next.near
      wide := fun h => (hs.age_ne_zero h).elim
      fair := matches_ahead.fair hl }
  nom {v w t} hr x := by
    simpa only [add_sub_cancel] using! Next.paid.time hr v x
  graze hr := matches_ahead.period hr

public theorem nextDraw [NomNow] [Home] [Tray] [Draw] : NextDraw where
  later := future_vault
  joint hl :=
    { «y» := Draw.today.relay hl
      «z» := future_vault.relay hl
      solo := fun h => Bool.noConfusion h
      pair := fun _ => ⟨rfl,rfl,
        { graze := graze_equal hl
          price := next_nom_vs_now
          width := Next.paid.width.mono' (show _ ≤ (y).x * c 99 by eprice [(y).pos]) }⟩ }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Passport.draw
  SmoothBranching.ADS.Ext.Silo.Passport.nextDraw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
