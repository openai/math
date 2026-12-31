module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralEngine

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer.Retrain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform

/-!
# Preparing solver positions

ADS “Stationary data and the neutral equations”.
Here we set up seats and game in the actual unloaded junction solver:
we are to solve the neutral equations in a `Venue`. Before considering
changes in pilot or team, we check basic eligibility and wages.

* Widths, reset claims, row validity, symmetries.
* Static wage inputs.
* Extra wages for changes at a fixed pilot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped StampCalc

/-!
# Spending reset prices

Coordination of the jump badge with `Trainer`, `ResetTheory`.
See ADS, “Stationary data and the neutral equations”.

* `flashOf`: jump from badge; use the full width-dependent reset.
  This is the jump in training.
* `lightOf`: brief version. After scaling it will be used as an
  input to the raw solves.
* Across a fixed pilot, charge differences of reset to differences
  of badge.
* Across a pilot step, for a fixed badge, charge **pilot step price
  plus badge price** by the mixed-difference estimate from zero.

We also obtain `Trainer.Report`.
-/

section

open ZoomCalc
open scoped FastAdd

open Soft Trainer Reset ResetKit

variable [Zoom] [Request] [Design] [Forecast]

/-- Badge settings during solving. -/
structure Lit (s : Stage) (G : Rest) (w i : ℝ) (b : Ribbon) : Prop where
  pilot : Eligible s G w
  trains : s.Trains G i
  wide : w ≤ i
  thin : i < 10 * w
  data : JumpData s i b
  price : Price (badgePay s) b

variable {s : Stage} {G H : Rest} {w w' i i' : ℝ} {b b' : Ribbon}

theorem Lit.zero (h : Lit s G w i b) : Lit s G w i 0 :=
  { h with data := .zero, price := .zero }

theorem Lit.legal (h : Lit s G w i b) : Legal s G i b :=
  ⟨h.trains, h.pilot.pos.trans_le h.wide,
    h.thin.le.trans (mul_le_mul (by norm_num) h.pilot.bound h.pilot.pos.le (by norm_num)),
    h.data.awake,
    h.price.mono (by stamp_calc s.weight_pos [])⟩

theorem Lit.sleeve_le (h : Lit s G w i b) :
    2 * i ≤ 100 * w := by
  linarith [h.thin, h.pilot.pos]

theorem Lit.both (h : Lit s G w i b) (h' : Lit s H w' i' b')
    (hw : w ≤ w') :
    2 * max i i' ≤ 100 * w' := by
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (h.sleeve_le.trans (by gcongr)) h'.sleeve_le

variable [ResetKit]

def flashOf (s : Stage) (G : Rest) (i : ℝ) (b : Ribbon) :=
  real (full s G i b)

/-- The scaled reset. -/
def lightOf (s : Stage) (G : Rest) (b : Ribbon) :=
  penF s.α (brief s G b)

variable [ResetTheory]

/-- Reset pricing on a fixed pilot. -/
theorem Lit.pen {q} (h : Lit s G w i b) (h' : Lit s G w' i' b') (hp : Price q (b-b')) :
    ∀ y ∈ core s, Price (q - Reset.fee s) ((lightOf s G b - lightOf s G b') y) := by
  rw [lightOf, lightOf, ← penF_sub]
  exact ResetTheory.cheap h.legal h'.legal hp

omit [ResetTheory] in
private theorem flash_price {q y}
    (hp : Price q (full s G i b y - full s H i' b' y)) :
    Price q (flashOf s G i b y - flashOf s H i' b' y) := by
  intro r c
  rw [Matrix.sub_apply, flashOf, flashOf, real, real, Matrix.map_apply, Matrix.map_apply, ← KC.sub_re]
  exact (hp r c).re

/-- Full jump pricing on a fixed pilot. -/
theorem Lit.flash {q} (h : Lit s G w i b) (h' : Lit s G w' i' b') (hp : Price q (b-b'))
    (hw : w ≤ w') :
    Anchor.Close (sleeve (100*w')) (q - Reset.toll s) (flashOf s G i b) (flashOf s G i' b') :=
  fun y hy => flash_price ((ResetTheory.diff h.legal h'.legal hp).full y
    (High.mono hy (h.both h' hw)))

theorem Lit.price_pen (h : Lit s G w i b) :
    ∀ y ∈ core s, Price (badgePay s - Reset.fee s) (lightOf s G b y) := by
  have hp := h.pen h.zero (sub_zero b ▸ h.price)
  rw [show lightOf s G 0 = 0 by
    rw [lightOf, (ResetTheory.zero h.zero.legal).2, penF_zero], sub_zero] at hp
  exact hp

theorem Lit.price_flash (h : Lit s G w i b) :
    ∀ y ∈ sleeve (100*w), Price (badgePay s - Reset.toll s) (flashOf s G i b y) := by
  intro y hy
  have hp := h.flash h.zero (sub_zero b ▸ h.price) le_rfl y hy
  have hz : flashOf s G i 0 y = 0 := by
    unfold flashOf real
    rw [(ResetTheory.zero h.zero.legal).1 (High.mono hy h.sleeve_le)]
    ext; simp
  rwa [hz, sub_zero] at hp

theorem Lit.report (h : Lit s G w i b) :
    Report s G w (flashOf s G i b) := by
  have hr := ResetTheory.full_spec h.legal
  exact
    { adapted :=
        ⟨hr.uniform.lifts.mono (Set.subset_univ _),
          fun y _ => Hol.mono (hr.uniform.hol y) (disc_anti h.sleeve_le)⟩
      symm := fun y _ => (hr.awake.sym y).map KC.re
      still := by
        intros y _ a u t ht
        unfold flashOf real
        rw [hr.awake.still _ _ _ _ ht]
      rev := by
        intro y _
        ext r c
        refine Eq.trans ?_ (congrArg KC.re
          (congrFun (congrFun (congrFun hr.awake.reversible y) r) c))
        rw [revF, Matrix.of_apply, revF, Matrix.of_apply, KC.smul_re]
        rfl
      price := fun y hy => (h.price_flash y hy).mono (by stamp_calc s.weight_pos [])
      vacuum := fun y hy => hr.vacuum y (High.mono hy h.sleeve_le) }

omit [ResetKit] [ResetTheory] in
theorem price_pen {q} {v : MF} (h : Price q v) : Price (q - s.fy 1) (penF s.α v) := by
  have he : ExactPrice (s.fy ((1 - s.β)/2)) s.α := .mon _
  have ha := he.price.mono (show 0 ≤ _ by stamp_calc s.weight_pos [])
  have hp (i) : Price 0 (dilWeight s.α i) := by
    fin_cases i
    · exact ha
    · exact (ha.pow 2).mono (by norm_num)
    · exact ha
    · exact Price.one
  intro y i j
  rw [penF_apply]
  exact ((((hp i).mul (hp j)).div (he.low.pow 2)).smul (h _ _ _)).mono
    (by stamp_calc s.weight_pos [])

variable {δ : ℝ}

/-- Flash and scaled brief prices across a pilot step for a fixed badge. -/
theorem Lit.change_pilot (h : Lit s G w i b) (h' : Lit s H w' i' b)
    (hw : w ≤ w')
    (hd : tiny s / 2 ≤ δ) (hc : G.Close H δ) :
    Anchor.Close (sleeve (100*w')) (badgePay s + δ - Reset.toll s)
      (flashOf s G i b) (flashOf s H i' b) ∧
    Price (badgePay s + δ - Reset.toll s - s.fy 1) (lightOf s G b - lightOf s H b) := by
  have hr := ResetTheory.mixed (p := badgePay s)
    h.legal h.zero.legal h'.legal h'.zero.legal hd hc
    (by rw [sub_zero]; exact .zero)
    (by rw [sub_zero]; exact h.price) (by rw [sub_zero]; exact h.price)
    (by rw [sub_self]; exact .zero) le_rfl
  obtain ⟨e, f⟩ := ResetTheory.zero h.zero.legal
  obtain ⟨e', f'⟩ := ResetTheory.zero h'.zero.legal
  constructor
  · intro y hy
    have hp := hr.full y (High.mono hy (h.both h' hw))
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      e (High.mono hy (h.sleeve_le.trans (by gcongr))),
      e' (High.mono hy h'.sleeve_le), Pi.zero_apply, sub_zero, sub_zero] at hp
    exact flash_price hp
  · rw [lightOf, lightOf, ← penF_sub]
    exact Cabin.price_pen (by simpa only [f, f', sub_zero] using hr.brief)

end

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Soft
open Anchor (Step)
open Trainer (Eligible)

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Pilot and width estimates -/

variable {s : Stage} {G : Rest} {w : ℝ}

/-- Working width of a solver position. -/
abbrev working (s : Stage) := 1.5 * s.fy s.b'

theorem working_width (s) : Width s (working s) := by
  constructor <;> stamp_calc s.weight_pos []

theorem span_ok (s) : Reset.span s ≤ s.bandN := by stamp_calc s.weight_pos []

section
variable (hp : Eligible s G w)
include hp

theorem calm : Calm s G where
  timber := hp.trains.timber
  reversible := hp.trains.reversible
  trans := hp.trains.transverse
  vacuum _ hy := hp.trains.vacuum _ (High.mono hy (by stamp_calc s.weight_pos [hp.bound]))

theorem isThin {i} (h : w ≤ i) : Thin s G i :=
  have t := Trainer.trains_mono hp.trains h
  ⟨t.uniform, t.frame.plane⟩

theorem widthOk : 10*w ≤ s.fy s.b' :=
  (mul_le_mul_of_nonneg_left hp.bound (by norm_num)).trans (by stamp_calc s.weight_pos [])

theorem narrow : Narrow s w where
  pos := hp.pos
  size := (mul_le_mul_of_nonneg_left hp.bound (by norm_num)).trans_lt (by stamp_calc s.weight_pos [])
  spool_good :=
    Classical.epsilon_spec (Boundary.exists (show 0 < freqLow s by stamp_calc s.weight_pos []))

end

/-! ## Positions -/

variable [Casting]

/-- Setting for a neutral solve. -/
structure Venue (S : Seats) (s : Stage) (G : Rest) (w : ℝ) (t : Step) : Prop where
  stock : S.Stock s G t
  pilot : Eligible s G w
  ready : S.Ready s G t

/-- Position during a neutral solve (possibly with a pending team). -/
structure Boarding (S : Seats) (s : Stage) (G : Rest) (w : ℝ) (t : Step)
    (p : Option Team) (r : S.Dock) : Prop
    extends Venue S s G w t, S.Aboard s w p r

variable {S : Seats} {t : Step} {p : Option Team} {r : S.Dock}

theorem venue [BrokerTheory] (hp : Eligible s G w) (hr : S.Ready s G t) :
    Venue S s G w t :=
  ⟨hr.stock hp.trains.valid (calm hp), hp, hr⟩

namespace Venue
variable (h : Venue S s G w t)
include h

theorem board (ha : S.Aboard s w p r) : Boarding S s G w t p r :=
  ⟨h, ha⟩

theorem isValid : s.Valid := h.pilot.trains.valid

theorem isCalm : Calm s G := calm h.pilot

theorem valid : S.toAlbum.Valid s := h.stock.valid

theorem appears (i) : Appears t (S.team i) := by
  cases hi : S.team i with
  | reserve => exact h.stock.reserve _ hi
  | tanner => exact h.stock.tanner _ hi
  | _ => exact True.intro

end Venue

theorem boarding [BrokerTheory] (hp : Eligible s G w) (hr : S.Ready s G t)
    (ha : S.Aboard s w p r) : Boarding S s G w t p r :=
  (venue hp hr).board ha

/-! ## Reset fields -/

namespace Boarding
variable (h : Boarding S s G w t p r)
include h

theorem width_pos : 0 < r.width := h.pilot.pos.trans_le h.wide
theorem width_le : r.width ≤ s.fy s.b' := h.thin.le.trans (widthOk h.pilot)

theorem lit : Lit s G w r.width r.badge :=
  ⟨h.pilot, Trainer.trains_mono h.pilot.trains h.wide, h.wide, h.thin, h.badge, h.price_badge⟩

variable [ResetKit] [ResetTheory]

theorem reset :
    Reset.Response s G r.width (Reset.span s) r.badge (ResetKit.brief s G r.badge) :=
  ResetTheory.brief_spec h.lit.legal

theorem reset_real : bar (r.reset s G) = r.reset s G := by
  rw [Book.Dock.reset, bar_penF, h.reset.awake.reality]

theorem reset_rev : revF (r.reset s G) = r.reset s G := by
  rw [Book.Dock.reset, revF_penF, h.reset.awake.reversible]

theorem reset_badge : keep s 0 (mid s G 0 (r.reset s G)) = r.badge := by
  funext u
  have e : sight s 0 (mid s G 0 (r.reset s G)) u = r.badge u := congrFun h.reset.badge u
  by_cases hu : Free s 0 u
  · rwa [sight, pins, Pi.add_apply, mask, ite_eq_right hu.1, zero_add] at e
  · rw [keep, mask, ite_eq_right hu]
    exact (congrFun h.badge.free u).symm.trans (ite_eq_right hu) |>.symm

theorem reset_field [ColdTheory] :
    Tine s S.toBook 0 0 (r.reset s G) ∧ NormalF (r.reset s G) :=
  (ColdTheory.handbook h.isValid h.valid.toValid).awake
    h.reset.awake h.reset.normal h.width_le (span_ok s)

end Boarding

/-! ## DC fares -/

abbrev faresReset (s : Stage) := 2*s.rCost - s.fy (s.v 208)

abbrev faresCore (s : Stage) := 2*s.rCost - s.ny (s.v 230.475)

abbrev faresStrike (s : Stage) (w : Weight) := s.amplitude w - s.volume/2

/-- Fares for DC solutions and their differences. Charges may be
split by side for strike and velocity. For Mint estimates we will
also need a sharper price for reset on the core (treated separately). -/
structure Fares (s : Stage) {b : Book} (x : ℤˣ → ℝ) (a : Row b) : Prop where
  dc : a.DC
  thru : a.thru = 0
  strike (i) : Price (faresStrike s (b.weight i.2) + x (b.side i.2)) (a.strike i 0)
  pace (i) : Price (velPay s (b.side i) + x (b.side i)) (a.pace i 0)
  reset (o) : Price (faresReset s + x o) a.reset
  needle (o) : Price (scriptPay s + x o) (a.needle 0)

/-- The extra core price on the Reset side. -/
def CoreFare (s : Stage) {b : Book} (q : ℝ) (a : Row b) : Prop :=
  ∀ y ∈ core s, Price (faresCore s + q) (a.reset y)

variable {x : ℤˣ → ℝ}

namespace Fares

variable {b : Book} {a a' : Row b}

omit [Casting]

omit [Request] [Design] [Forecast] in
theorem dc_sub (h : a.DC) (h' : a'.DC) : (a - a').DC := by
  have both {M : Type} [AddGroup M] {u v : M} {P : Prop}
      (hu : u ≠ 0 → P) (hv : v ≠ 0 → P) (ne : u-v ≠ 0) : P := by
    by_cases e : u = 0
    · exact hv (fun e' => ne (sub_eq_zero.mpr (e.trans e'.symm)))
    · exact hu e
  exact ⟨fun _ _ => both (h.strike _ _) (h'.strike _ _),
    fun _ _ => both (h.pace _ _) (h'.pace _ _),
    fun _ _ => both (h.thru _ _) (h'.thru _ _),
    fun _ => both (h.needle _) (h'.needle _)⟩

end Fares

/-! ## Reset fares -/

section
omit [Casting]

variable [ResetKit] [ResetTheory]
variable {i i' : ℝ} {y y' : Ribbon} {q : ℝ}

namespace Lit

theorem cost (h : Lit s G w i y) (h' : Lit s G w i' y')
    (hp : Price (badgePay s + q) (y-y')) :
    Price (faresReset s + q) (lightOf s G y - lightOf s G y') := by
  rw [lightOf, lightOf, ← penF_sub]
  exact (Cabin.price_pen (ResetTheory.diff h.legal h'.legal hp).brief).mono
    (by stamp_calc s.weight_pos [])

theorem reset_fare (h : Lit s G w i y) :
    Price (faresReset s + 0) (lightOf s G y) := by
  have hp := h.cost h.zero (q := 0) (by rw [sub_zero, add_zero]; exact h.price)
  rwa [show lightOf s G 0 = 0 by
    rw [lightOf, (ResetTheory.zero h.zero.legal).2, penF_zero], sub_zero] at hp
end Lit
end

/-! ## Reading the row -/

variable [ResetKit]

section
omit [Casting]

variable {b : Book}

theorem row_strike (r : b.Dock) (i) :
    (r.row s G).strike i 0 = (r.amp i.2 : KC) :=
  ite_eq_left rfl

theorem row_pace (r : b.Dock) (i) :
    (r.row s G).pace i 0 = (r.vel i : KC) :=
  ite_eq_left rfl

theorem row_needle (r : b.Dock) : (r.row s G).needle 0 = r.script :=
  ite_eq_left rfl

theorem row_dc (r : b.Dock) : (r.row s G).DC where
  strike _ _ hi := of_not_not (fun hn => hi (ite_eq_right hn))
  pace _ _ hi := of_not_not (fun hn => hi (ite_eq_right hn))
  thru _ _ hi := (hi rfl).elim
  needle _ hi := of_not_not (fun hn => hi (ite_eq_right hn))

end

variable [ResetTheory]

namespace Boarding
variable (h : Boarding S s G w t p r)
include h

theorem fares : Fares s 0 (r.row s G) where
  dc := row_dc r
  thru := rfl
  strike i := by
    rw [row_strike, Pi.zero_apply, add_zero]
    exact (h.price_amp h.valid.toPriced i.2).ofK
  pace i := by
    rw [row_pace, Pi.zero_apply, add_zero]
    exact (h.price_vel _).ofK
  reset _ := h.lit.reset_fare
  needle _ := by rw [row_needle, Pi.zero_apply, add_zero]; exact h.price_script

theorem core_fare : CoreFare s 0 (r.row s G) :=
  fun y hy => (h.lit.price_pen y hy).mono (by stamp_calc s.weight_pos [])

end Boarding

/-! ## Fares for changes in the configuration -/

/-- Fixed-pilot motion. -/
structure Cruise (S : Seats) (s : Stage) (G : Rest) (w : ℝ) (t : Step)
    (p : Option Team) (x : ℤˣ → ℝ) (r r' : S.Dock) : Prop
    extends Split s p x, Steps s S.toAlbum x r.toGame r'.toGame where
  before : Boarding S s G w t p r
  after : Boarding S s G w t none r'
  compensates : Compensates S.toAlbum S.fill r.toGame r'.toGame
  badge : Price (badgePay s + x (-1)) (r'.badge - r.badge)
  script : Price (scriptPay s + x (-1)) (r'.script - r.script)

variable {r' : S.Dock}

namespace Cruise

variable (h : Cruise S s G w t p x r r')
include h

omit [ResetKit] [ResetTheory] in
theorem top (o) : x o ≤ x (-1) := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · exact h.order
  · exact le_rfl

theorem fares : Fares s x (r'.row s G - r.row s G) where
  dc := Fares.dc_sub (row_dc _) (row_dc _)
  thru := sub_zero _
  strike i := by
    change Price _ ((r'.row s G).strike i 0 - (r.row s G).strike i 0)
    rw [row_strike, row_strike, ← KC.ofK_sub]
    exact (h.before.valid.sub_amp (h.fraction _)).ofK
  pace i := by
    change Price _ ((r'.row s G).pace i 0 - (r.row s G).pace i 0)
    rw [row_pace, row_pace, ← KC.ofK_sub]
    exact (h.vel i).ofK
  reset o := (h.after.lit.cost h.before.lit h.badge).mono (add_le_add le_rfl (h.top o))
  needle o := by
    change Price _ ((r'.row s G).needle 0 - (r.row s G).needle 0)
    rw [row_needle, row_needle]
    exact h.script.mono (add_le_add le_rfl (h.top o))

theorem core_fare : CoreFare s (x (-1)) (r'.row s G - r.row s G) :=
  fun y hy => (h.after.lit.pen h.before.lit h.badge y hy).mono (by stamp_calc s.weight_pos [])

end Cruise

/-! ## Validity and symmetry of DC rows -/

section

omit [Casting] [ResetKit] [ResetTheory]

variable {b : Book} {a : Row b}

section
omit [Request] [Design] [Forecast]

theorem dc_strike (h : a.DC) (i) {j} (hj : j ≠ 0) : a.strike i j = 0 :=
  of_not_not (fun ne => hj (h.strike _ _ ne))

theorem dc_pace (h : a.DC) (i) {j} (hj : j ≠ 0) : a.pace i j = 0 :=
  of_not_not (fun ne => hj (h.pace _ _ ne))

theorem dc_needle (h : a.DC) {j} (hj : j ≠ 0) : a.needle j = 0 :=
  of_not_not (fun ne => hj (h.needle _ ne))

end

/-- DC check for legal raw inputs. -/
theorem valid_dc [ColdTheory] (hs : s.Valid) (hb : b.Valid s)
    (hw : Width s w)
    (h : a.DC) (ht : a.thru = 0)
    (lr : Lifts (fun i => a.strike i 0)) (lp : Lifts (fun i => a.pace i 0))
    (hr : Tine s b 0 0 a.reset) (hn : NormalF a.reset) (hi : HighNote s 0 (a.needle 0)) :
    a.Valid s w := by
  have hz := (ColdTheory.handbook hs hb).zero hw
  have ok : s.Allows w 0 := ⟨fun _ => rfl, .zero⟩
  classical

  exact
    { width := hw
      lifts_strike := by
        refine ((LiftsOn.id.snd.eq (.const 0)).if_then_else (LiftsOn.id.fst.post lr)
          (.const 0)).congr ?_
        rintro ⟨i, j⟩ _
        by_cases e : j = 0
        · subst j; exact ite_eq_left rfl
        · exact (ite_eq_right e).trans (dc_strike h i e).symm
      lifts_pace := by
        refine ((LiftsOn.id.snd.eq (.const 0)).if_then_else (LiftsOn.id.fst.post lp)
          (.const 0)).congr ?_
        rintro ⟨i, j⟩ _
        by_cases e : j = 0
        · subst j; exact ite_eq_left rfl
        · exact (ite_eq_right e).trans (dc_pace h i e).symm
      lifts_thru _ := by rw [ht]; exact .const _
      lifts_needle := by
        refine ((LiftsOn.id.fst.eq (.const 0)).if_then_else (LiftsOn.id.snd.post hi.pad.lifts)
          (.const 0)).congr ?_
        rintro ⟨j, i⟩ _
        by_cases e : j = 0
        · subst j; exact ite_eq_left rfl
        · exact (ite_eq_right e).trans (congrFun (dc_needle h e) i).symm
      strike _ _ ne := by rw [h.strike _ _ ne]; exact ⟨ok, rfl⟩
      pace _ _ ne := by rw [h.pace _ _ ne]; exact ⟨ok, rfl⟩
      reset := hr
      normal := hn
      thru _ _ ne := by rwa [h.thru _ _ ne]
      tine e j := by rw [ht]; exact hz.tine e j
      needle _ ne := by rwa [h.needle _ ne]
      high j := by
        by_cases e : j = 0
        · subst j; exact hi
        · rw [dc_needle h e]
          exact hz.high j }

omit [Request] [Design] [Forecast]

theorem rev_dc (h : a.DC) (ht : a.thru = 0)
    (hs : ∀ i : Atom b, a.strike (-i.1, i.2) 0 = a.strike i 0)
    (hr : revF a.reset = a.reset)
    (hi : revR (a.needle 0) = a.needle 0) :
    a.rev = a := by
  unfold Row.rev
  refine Row.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    hr (funext fun _ => funext fun _ => ?_) (funext fun j => ?_) <;> dsimp only
  · by_cases e : j = 0
    · rw [e, neg_zero, hs]
    · rw [dc_strike h _ (neg_ne_zero.mpr e), dc_strike h _ e]
  · by_cases e : j = 0
    · rw [e, neg_zero]
    · rw [dc_pace h _ (neg_ne_zero.mpr e), dc_pace h _ e]
  · rw [ht]
    exact revF_zero
  · by_cases e : j = 0
    · rw [e, neg_zero, hi]
    · rw [dc_needle h (neg_ne_zero.mpr e), dc_needle h e]
      funext u
      simp [revR]

open scoped ComplexConjugate

theorem real_dc (h : a.DC) (ht : a.thru = 0)
    (hs : ∀ i : Atom b, conj (a.strike (-i.1, i.2) 0) = a.strike i 0)
    (hp : ∀ i, conj (a.pace i 0) = a.pace i 0)
    (hr : bar a.reset = a.reset)
    (hi : conjR (a.needle 0) = a.needle 0) :
    a.Real := by
  unfold Row.Real Row.conjugate
  refine Row.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    hr (funext fun _ => funext fun _ => ?_) (funext fun j => ?_) <;> dsimp only
  · by_cases e : j = 0
    · rw [e, neg_zero, hs]
    · rw [dc_strike h _ (neg_ne_zero.mpr e), dc_strike h _ e, map_zero]
  · by_cases e : j = 0
    · rw [e, neg_zero, hp]
    · rw [dc_pace h _ (neg_ne_zero.mpr e), dc_pace h _ e, map_zero]
  · rw [ht]
    exact funext fun _ => Matrix.ext fun _ _ => map_zero (starRingEnd KC)
  · by_cases e : j = 0
    · rw [e, neg_zero, hi]
    · rw [dc_needle h (neg_ne_zero.mpr e), dc_needle h e]
      exact funext fun _ => map_zero _

end

namespace Boarding

variable (h : Boarding S s G w t p r)
include h

theorem row_valid [ColdTheory] {w'} (hw : Width s w') : (r.row s G).Valid s w' := by
  refine valid_dc h.isValid h.valid.toValid hw (row_dc r) rfl ?_ ?_
    h.reset_field.1 h.reset_field.2 ?_
  · simp only [row_strike]
    exact (LiftsOn.id.snd.post h.lifts_amp).ofK
  · simp only [row_pace]
    exact h.lifts_vel.ofK
  · rw [row_needle]
    exact h.highNote

theorem row_real : (r.row s G).Real := by
  refine real_dc (row_dc r) rfl (fun _ => ?_) (fun _ => ?_) h.reset_real ?_
  · rw [row_strike, row_strike, KC.conj_ofK]
  · rw [row_pace, KC.conj_ofK]
  · rw [row_needle, h.script.reality]

theorem row_rev : (r.row s G).rev = r.row s G := by
  refine rev_dc (row_dc r) rfl (fun _ => ?_) h.reset_rev ?_
  · rw [row_strike, row_strike]
  · rw [row_needle, h.script.reversible]

end Boarding

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin
