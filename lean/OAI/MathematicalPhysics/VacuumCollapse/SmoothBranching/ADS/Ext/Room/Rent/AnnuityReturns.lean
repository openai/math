module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Annual income for the geometry calls

Selection and financing at the calls in the room construction. The
width arithmetic here pays for nominations of *both* years at the
same rate (station salary or world salary). We deduce admissibility
for using the relay geometry: in particular there is room to set up
the regions of use even for the narrow tariffs. See ADS on geometry
and workspace at crossed calls.

We call this "rent" and the funding certificate `Grant`. In it
the nominee for the first year is obtained by patching a nearby
field; and in a second year the nominee is *precisely the patched
pivot*. Thus trials for the bare solves inherit eligibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Rent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Relay Station Silo

private lemma suit [Zoom] {w : ℝ} {f : Radial.Sheet} (wd : UniformZ w f)
    (ok : ∀ x, Healthy (f x)) : Crew.Fit w f where
  width := wd
  symm x := (ok x).symm
  bound x := (ok x).price
  det_neg x := (ok x).det_neg
  det_price x := ⟨by simpa only [mul_zero] using! (ok x).price.detZ, (ok x).det_low⟩

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Nominees of both years are bought at the same rate:
the station width on stationary tank runs after dawn; the (much
smaller) world width on morning and upper runs. -/
def wage (k : Case) (dw : ℝ) (y : Slip) : ℝ :=
  if k.lower then tankWidth y else dw * s 650

abbrev base (dw : ℝ) : ℝ := dw * s 635

structure Yield (dw : ℝ) (y : Slip) : Prop extends y.Tailored where
  nonneg : 0 ≤ dw
  lag : y.x / y.page.v 240.1 < y.old
  rich : dw * s 650 ≤ y.old

variable {dw : ℝ} {y z : Slip}

namespace Yield

open Calendar in
lemma obtainYear [Desk] [Calendar] [Bell] [AlmanacTables] [Desk.Compact] [Forecast.Ready]
    {i} (l : lane = .main) (hi : Run i) : Yield Calendar.dw (slip i) := by
  have g := (patterns l hi).x_base
  have h : (slip i).x / (slip i).page.v 240.1 < (slip i).old :=
    xw_lag (by omega)
  refine ⟨tailored l hi, dw_nonneg, h, ?_⟩
  apply le_trans _ h.le
  apply le_trans _ (le_trans g.le _)
  · eprice [dw_nonneg]
  · eprice [(slip i).pos]

variable (Y : Yield dw y)
include Y

lemma weaker : y.old ≤ y.x := by
  rw [Y.rate]
  eprice [Y.old_pos]

lemma basal : 0 ≤ base dw := mul_nonneg Y.nonneg (Nat.cast_nonneg _)

lemma ground : base dw ≤ dw * s 650 := by eprice [Y.nonneg]

lemma wage_bounds (k : Case) :
    dw * s 650 ≤ wage k dw y ∧ wage k dw y ≤ y.x * c 95 := by
  have range : dw * s 650 ≤ tankWidth y ∧ tankWidth y ≤ y.x * c 95 := by
    refine ⟨Y.rich.trans ?_, ?_⟩
    all_goals unfold tankWidth; split <;> eprice [Y.weaker, Y.old_pos]
  unfold wage
  split
  · exact range
  · exact ⟨le_rfl, range.1.trans range.2⟩

lemma capital (k : Case) : base dw ≤ wage k dw y := Y.ground.trans (Y.wage_bounds k).1

lemma ceiling (k : Case) : wage k dw y ≤ y.x * c 95 := (Y.wage_bounds k).2

/-- Envelope for all the tariffs. -/
private lemma price_list (k : Case) :
    y.old * c 71 ≤ (k.toll y).charge ∧ (k.toll y).charge ≤ y.x * c 99 := by
  let p := (k.toll y).charge
  have list : p = y.x * c 71 ∨ p = y.x * c 85 ∨
      p = (if y.age = 0 then y.x * c 74.5 else y.old * c 77.2) ∨ p = y.x * c 99 := by
    cases k
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inl rfl))
    all_goals exact .inr (.inr (.inr rfl))
  change _ ≤ p ∧ p ≤ _
  rcases list with h | h|h|h
  all_goals rw [h]
  case inr.inr.inl => split <;> constructor <;> eprice [Y.weaker, Y.old_pos]
  all_goals constructor <;> eprice [Y.weaker, Y.old_pos]

lemma flux (k : Case) : c 25 * wage k dw y ≤ (k.toll y).charge := by
  unfold wage
  split
  next h =>
    have cost : (k.toll y).charge =
        (if y.age = 0 then y.x * c 74.5 else y.old * c 77.2) ∨
        (k.toll y).charge = y.x * c 99 := by
      cases k <;> first | exact .inl rfl | exact .inr rfl | contradiction
    rcases cost with e | e <;> rw [e, tankWidth] <;> split <;> eprice [Y.old_pos, Y.weaker]
  · refine (mul_le_mul_of_nonneg_left Y.rich (Nat.cast_nonneg _)).trans
      (le_trans ?_ (Y.price_list k).1)
    eprice [Y.old_pos]

variable (k : Case)

lemma loan : 1000 * wage k dw y ≤ (k.toll y).charge := by
  eprice [Y.flux k, Y.basal.trans (Y.capital k)]

lemma charged : 10 ^ 100 * base dw ≤ (k.toll y).charge := by
  eprice [Y.flux k, Y.basal, Y.capital k]

lemma valid : (k.toll y).Valid y.year (k.u y) := by
  have lo : y.year.uCap ≤ k.charge y := by
    refine (le_trans ?_ (Y.price_list k).1)
    eprice [Y.lag, y.pos]
  have hi : k.charge y ≤ y.year.charge := (Y.price_list k).2
  unfold Case.toll Case.u
  split
  · exact { Toll.zero_valid y.year with
      charge_min := lo
      charge_max := hi
      cap := show 0 ≤ k.charge y from le_trans (by eprice [y.year.pos]) lo }
  · exact { Toll.base_thin y.year with
      charge_min := lo
      charge_max := hi
      cap := lo }

variable {k}
variable {r : Year.Rank}

lemma exchange (h : k.hasRank r) :
    (k.toll y).charge ≤ y.year.charge ∧
    ({ Toll.base y.year with charge := (k.toll y).charge } = k.toll y ∨
     (6 ≤ r ∧ { Toll.zero y.year with charge := (k.toll y).charge } = k.toll y)) := by
  refine ⟨(Y.price_list k).2, ?_⟩
  unfold Case.toll
  split
  · next a =>
      have fact : ∀ j : Year.Rank, k.hasRank j → 6 ≤ j := by
        cases k <;> first | contradiction | decide
      exact .inr ⟨fact r h, rfl⟩
  · exact .inl rfl

omit [Block] Y in
lemma pole_high (h : k.hasRank 9) :
    y.x * c 85 ≤ (k.toll y).charge := by
  have e : (k.toll y).charge = y.x * c 85 ∨ (k.toll y).charge = y.x * c 99 := by
    cases k <;> first | exact .inl rfl | exact .inr rfl | contradiction
  rcases e with e | e
  · exact e.ge
  rw [e]
  eprice [y.pos]

lemma rim_high (h : k.hasRank r) (r4 : r ≤ 4) (up : ¬k.lower) :
    k.morning ∧ y.x * c 71 ≤ (k.toll y).charge := by
  have key : ∀ j : Year.Rank, k.hasRank j → j ≤ 4 → ¬k.lower → k = .dawn ∨ k = .pole := by
    cases k <;> decide
  rcases key _ h r4 up with rfl | rfl
  · exact ⟨rfl, le_rfl⟩
  · exact ⟨rfl, show _ ≤ y.x * c 85 by eprice [Y.weaker, Y.old_pos]⟩

/-- With z either y or the following year. -/
lemma tariff (k : Case) (fee : z.fee.finer * c 200 < y.old)
    (lag : z.x / z.page.v 240.1 < y.old) :
    10 ^ 100 * (dw * s 650 + wage k dw y + z.fee.finer + z.x / z.page.v 243)
 ≤ (k.toll y).charge := by
  have f : z.fee.finer ≤ y.old := by eprice [Y.old_pos, fee]
  have x : z.x / z.page.v 243 ≤ y.old := by eprice [lag, z.pos]
  apply le_trans (b := 10 ^ 100 * (y.old + wage k dw y + y.old + y.old))
  · gcongr; exact Y.rich
  rcases le_total y.old (wage k dw y) with h | h
  · apply le_trans _ (Y.flux k)
    eprice [h, Y.old_pos]
  · apply le_trans _ (Y.price_list k).1
    eprice [h, Y.old_pos]

lemma rimUse (h : k.hasRank r) (r4 : r ≤ 4) (m : k.morning → z = y) :
    10 ^ 100 * rimFee k.survey.crop z ≤ (k.toll y).charge := by
  unfold Case.survey
  split
  · change _ * 0 ≤ _
    rw [mul_zero]
    exact (Y.valid k).charge_pos.le
  next hl =>
    have a := Y.rim_high h r4 hl
    rw [m a.1]
    refine le_trans (show 10 ^ 100 * (y.x * c 25) ≤ _ from ?_) a.2
    eprice [y.pos]

lemma poleUse (h : k.hasRank 9) (Z : Yield dw z) (prev : z.old ≤ y.x) :
    10 ^ 100 * z.fee.pole ≤ (k.toll y).charge := by
  apply le_trans _ (pole_high h)
  eprice [Z.toTailored.pole_upper, prev, Y.weaker, Y.old_pos]

end Yield

section
variable [Desk] [Calendar] [Bell] [AlmanacTables] {k : Case} {r : Year.Rank} {i : ℤ}
open Calendar (slip)

lemma nowRoom (Y : Yield Calendar.dw y) (hy : y = slip i) (h : k.hasRank r) :
    Roomy (k.toll y) i y (wage k Calendar.dw y) k.survey.crop r where
  charge := Y.tariff k Y.finer_old Y.lag
  rim h4 := Y.rimUse h h4 (fun _ => rfl)
  pole h9 := Y.poleUse (h9 ▸ h) Y Y.weaker
  rate := ⟨i, .inr rfl, by rw [← hy]; exact Y.exchange h⟩

lemma nextRoom [Desk.Compact] (Y : Yield Calendar.dw y) (Z : Yield Calendar.dw z)
    (I : y.Interlace z) (hy : y = slip 0) (hz : z = slip 1) (m : ¬k.morning) (h : k.hasRank r) :
    Roomy (k.toll y) 1 z (wage k Calendar.dw y) k.survey.crop r where
  charge := Y.tariff k I.finer_old (by
    rw [hz, hy]
    exact Calendar.xw_lag (by decide))
  rim h4 := Y.rimUse h h4 (fun hm => (m hm).elim)
  pole h9 := Y.poleUse (h9 ▸ h) Z I.old.le
  rate := ⟨0, .inl rfl, by rw [← hy]; exact Y.exchange h⟩

end

lemma rosterValid [Press] [T.Disk.Engine] {p : Packet} (k : Case)
    (Y : Yield dw p.y) (lam : Price 0 p.lam)
    (pair : p.pair → Yield dw p.z ∧ p.y.Interlace p.z) :
    (p.roster k).Valid where
  toll := Y.valid k
  lam := lam
  presence h := by
    simp only [Packet.roster, ite_eq_left (p.pair_of_occupied k h)]
    rfl
  long := by
    by_cases hp : p.pair
    · rintro _
      obtain ⟨Z, hz⟩ := pair hp
      have a := Z.page
      rw [hz.page] at a
      simp only [Packet.roster, ite_eq_left hp]
      exact ⟨a, hz.x⟩
    simp [Packet.roster, hp]

open AxK Terms

structure Quiet (g : K → Cloth K) : Prop where
  const (u v) : g u = g v
  toric (u x) : ToricAt (g u) x
  rev (u x) : ReversibleAt (g u) x

structure Voice (k : Case) (τ : K → K → Prop) (g : K → Cloth K) : Prop where
  quiet : ¬k.upper → Quiet g
  time : k.upper → ∀ u t, τ u t → ∀ v x, g (v + u) (shiftT t x) = g v x

structure Track (p : Province) (k : Case) (τ : K → K → Prop) (w : ℝ) (g : K → Cloth K) :
    Prop extends Source w p.hall p.venue g, Voice k τ g

abbrev still (p : Province) : K → Cloth K := fun _ => repairK p.hall.ann p.venue

abbrev color (p : Province) := paste p.hall p.venue

variable [Desk] [Calendar]
open Calendar (slip)

structure Pool (p : Province) : Prop extends House (base Calendar.dw) p.hall p.venue where
  good (x) : Wholesome 1e-6 (p.venue x)
  coins : p.hall.Coins Calendar.dw
  venue : Calendar.lane = .main

structure Shine [Bell] [AlmanacTables] (p : Province) (k : Case) (τ : K → K → Prop)
    (g : K → Grazing K) : Prop where
  blank : ¬k.upper → ∀ v, g v = .blank
  time : k.upper → ∀ u t, τ u t → ∀ v T R φ,
    (g (v + u)).x (T + t) R φ = (g v).x T R φ ∧
    (g (v + u)).ζ (T + t) R φ = (g v).ζ T R φ ∧
    (g (v + u)).a (T + t) φ = (g v).a T φ
  fair : Grazing.Fair Calendar.dw p.hall.d p.hall.m Calendar.slow g

abbrev shine (b : Brochure) := fun v => (b.ledger v).graze

/-- Level for the price of renominating, sufficient for relay change. -/
abbrev credit (y : Slip) : ℝ := y.x * y.page.v 221

abbrev salary (k : Case) (y : Slip) := wage k Calendar.dw y

section
variable [Aperture] [Vista] [Bell] [AlmanacTables]

structure Folio (p : Province) (i : ℤ) (k : Case) (τ : K → K → Prop) (b : Brochure) :
    Prop where
  issued : Edition i b.toTicket p.venue
  index : i = 0 ∨ i = 1
  hall : b.hall = p.hall
  song : Shine p k τ (shine b)

/-- Today's rate. -/
structure Income (p : Province) (i : ℤ) (k : Case) (τ : K → K → Prop) (b : Brochure)
    (seed : K → Cloth K) : Prop extends Folio p i k τ b where
  pool : Pool p
  seed_ok : Track p k τ (salary k b.slip) seed
  cover : ∃ g, Track p k τ (salary k b.slip) g ∧ b.nom = color p g ∧
    (k.morning → g = still p) ∧ Price (credit b.slip) (g - seed)

/-- If using a second year, its nomination comes precisely from the pivot. -/
structure Bonus (p : Province) (k : Case) (τ : K → K → Prop) (y z : Brochure)
    (seed : K → Cloth K) : Prop extends Folio p 1 k τ z where
  later : ¬k.morning
  blend : y.slip.age ≠ 0 → ∀ v, shine y v = shine z v
  shape : z.nom = color p seed

/-- Funding the call. -/
structure Grant (p : Province) (i : ℤ) (k : Case) (τ : K → K → Prop) (a : Packet) :
    Prop extends Income p i k τ (a.brochure k .now) (a.pivot k) where
  repair : a.wall = still p
  solo : ¬a.pair → a.next = a.now
  both : a.pair → i = 0 ∧ Bonus p k τ (a.brochure k .now) (a.brochure k .ahead) (a.pivot k)

end

variable {p : Province} {k : Case} {τ : K → K → Prop}
variable {g : K → Cloth K} {w : ℝ}

namespace Pool
variable (P : Pool p)
include P

lemma lam : Price 0 p.hall.lam := by
  refine P.coins.lam.price.mono ?_
  exact mul_nonneg (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) (by norm_num)

lemma fixed : Quiet (still p) := ⟨fun _ _ => rfl, fun _ => P.toric, fun _ => P.rev⟩

lemma reserve (h : base Calendar.dw ≤ w) : Track p k τ w (still p) :=
  ⟨P.repair.mono h, fun _ => P.fixed, fun _ _ _ _ _ x => (P.toric x).time _⟩

lemma voice (v : Voice k τ g) : Voice k τ (color p g) where
  quiet h :=
    let q := v.quiet h
    { const := by
        intro a b
        unfold color paste
        rw [q.const a b]
      toric a x := P.toHouse.paste_toric (q.toric a x)
      rev a x := P.toHouse.paste_rev (q.rev a x) }
  time h u t ht a x := P.toHouse.echo (v.time h u t ht a x)

lemma health [Warden.DriftTheory] [Warden.LowTheory] (t : Taut w p.hall p.venue g)
    (v x) : Healthy (g v x) := by
  have a := P.toEntry.power (by decide : Slot.Valid 645)
  have e : p.hall.err ≤ 1e-100 := by
    rw [Hall.err, ite_eq_left P.main]
    have t := (P.tiny.trans (by norm_num) : p.hall.d ≤ 1)
    refine (Entry.ladder (p := 645) P.pos.le t (by decide) (by decide) (by decide)).trans ?_
    refine (pow_le_pow_left₀ a.1.le (a.2.trans P.tiny) _).trans ?_
    norm_num
  have q := (ExactPrice.real (by norm_num : (1e-7 : ℝ) ≠ 0)).low
  rw [show K.real 1e-7 = 1e-7 by norm_num; rw [map_ofNat, one_div]] at q
  exact (t.wholesome e v x (P.good x)).healthy (by norm_num) q

lemma quiet (v : K) (x) (h : |p.hall.level x| ≤ p.hall.d ^ s 630 / 2) :
    color p g v x = p.hall.ann.gCart x :=
  (inkpatch.inner _ _ P.pos.le ((le_abs_self _).trans h)).trans (P.central x
    (h.trans (half_le_self (pow_nonneg P.pos.le _))))

lemma band (Y : Yield Calendar.dw y) :
    10000 * (y.oldX ^ 10)⁻¹ ≤ p.hall.d ^ s 630 / 2 := by
  rw [Y.oldX, le_div_iff₀ (by norm_num)]
  have d := P.coins.d.pow (s 630)
  by_contra! e
  have u := ((Price.ofNat 10000).mul ((ExactPrice.mon (-y.old)).pow 10).inv.price).mul
    (Price.ofNat 2)
  have v := (u.of_le d.pos.le e.le).le d.low
  apply not_le_of_gt _ v
  push_cast
  eprice [Y.rich, Y.nonneg, Y.old_pos]

end Pool
omit [Forecast] [Desk] [Calendar] in
lemma fixed_color : color p (still p) = still p := by
  funext u x
  simp [color, paste, inkpatch, still]

omit [Forecast] [Desk] [Calendar] in
lemma ramp_price (x) : Price 0 (ramp p.hall x) :=
  Price.one.of_le ramp.bounds.1 ramp.bounds.2

omit [Forecast] [Desk] [Calendar] in
lemma color_price {f : K → Cloth K} (c : Price w (f - g)) :
    Price w (color p f - color p g) := by
  intro v x
  simp only [color, paste, inkpatch, Pi.sub_apply, add_sub_add_left_eq_sub,
    ← smul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using! (ramp_price (p := p) x).smul (c v x)

variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable {i : ℤ} {b c' : Brochure} {a : Packet}

structure YearOK (p : Province) (k : Case) (τ : K → K → Prop) (y : Slip)
    (i : ℤ) (b : Brochure) : Prop where
  event : Event p i b (salary k y)
  song : Shine p k τ (shine b)
  voice : Voice k τ b.nom
  roomy (r) : k.hasRank r → Roomy (k.toll y) i b.slip (salary k y) k.survey.crop r

lemma Folio.pass (s : Folio p i k τ b) (P : Pool p)
    (Y : Yield Calendar.dw y) (Z : Yield Calendar.dw b.slip) (le : y.x ≤ b.slip.x)
    (t : Track p k τ (salary k y) g) (eq : b.nom = color p g)
    (room : ∀ r, k.hasRank r → Roomy (k.toll y) i b.slip (salary k y) k.survey.crop r) :
    YearOK p k τ y i b where
  event := {
    edition := s.issued
    hall := s.hall
    index := s.index
    taut := eq.symm ▸ P.toHouse.patch t.toSource (Y.capital k)
    nonneg := Y.basal.trans (Y.capital k)
    width := (Y.ceiling k).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
    near := eq.symm ▸ fun v x h => P.quiet v x (h.trans (P.band Z))
    wide := by
      rw [eq]
      intro _ v x h
      apply P.quiet v x
      exact h.trans (div_le_div_of_nonneg_left (pow_nonneg P.pos.le _) (by norm_num)
        (by norm_num))
    fair := s.song.fair }
  song := s.song
  voice := eq.symm ▸ P.voice t.toVoice
  roomy := room

variable [Desk.Compact] [Forecast.Ready]

lemma Folio.yield (s : Folio p i k τ b) (P : Pool p) : Yield Calendar.dw b.slip :=
  s.issued.slip.symm ▸ Yield.obtainYear P.venue
    (Calendar.run (by rcases s.index with e | e <;> omega))

namespace Income
variable (h : Income p i k τ b g)
include h

lemma rich : Yield Calendar.dw b.slip := h.toFolio.yield h.pool

lemma present : YearOK p k τ b.slip i b := by
  obtain ⟨_, t, eq, _⟩ := h.cover
  exact h.toFolio.pass h.pool h.rich h.rich le_rfl t eq (fun _ => nowRoom h.rich h.issued.slip)

lemma couple (e : i = 0) (d : Bonus p k τ b c' g) :
    Yield Calendar.dw c'.slip ∧ b.slip.Interlace c'.slip := by
  subst i
  refine ⟨d.toFolio.yield h.pool, ?_⟩
  rw [d.issued.slip, h.issued.slip]
  exact Calendar.interlace h.pool.venue Calendar.today

lemma ahead (e : i = 0) (d : Bonus p k τ b c' g) :
    YearOK p k τ b.slip 1 c' := by
  subst i
  obtain ⟨Z, I⟩ := h.couple rfl d
  exact d.toFolio.pass h.pool h.rich Z (I.old ▸ Z.weaker) h.seed_ok d.shape
    (fun _ => nextRoom h.rich Z I h.issued.slip d.issued.slip d.later)

omit [Desk.Compact] [Forecast.Ready] in
lemma tag : Price (credit b.slip) (b.nom - color p g) := by
  obtain ⟨_, _, eq, _, pay⟩ := h.cover
  rw [eq]
  exact color_price pay

lemma change (e : i = 0) (d : Bonus p k τ b c' g) : Change b c' where
  graze := d.blend
  price v x := by rw [d.shape]; exact h.tag v x
  width := (h.ahead e d).event.taut.width.mono' ((h.rich.ceiling k).trans (by eprice [b.slip.pos]))

end Income

namespace Grant
variable (h : Grant p i k τ a)
include h

lemma yield : Yield Calendar.dw a.y := h.toIncome.rich

lemma front : YearOK p k τ a.y i (a.brochure k .now) := h.toIncome.present

omit [Desk.Compact] [Forecast.Ready] in
lemma same (hp : ¬a.pair) : a.brochure k .ahead = a.brochure k .now :=
  congrArg (·.brochure k) (h.solo hp)

lemma rear : YearOK p k τ a.y (if a.pair then 1 else i) (a.brochure k .ahead) := by
  split
  · next hp => exact h.toIncome.ahead (h.both hp).1 (h.both hp).2
  · next hp => rw [h.same hp]; exact h.front

omit [Desk.Compact] [Forecast.Ready] in
lemma wall_width : UniformZ (base Calendar.dw) (Function.uncurry a.wall) := by
  rw [h.repair]
  exact h.pool.repair.width

variable [Press] [T.Disk.Engine]

lemma roster : (a.roster k).Valid := by
  have lam : Price 0 a.hall.lam := (show a.hall = p.hall from h.hall).symm ▸ h.pool.lam
  exact rosterValid k h.yield lam (fun hp => h.toIncome.couple (h.both hp).1 (h.both hp).2)

variable [D.Geo.Widget] [Inset]

omit [Desk.Compact] [Forecast.Ready] in
lemma alpha : UniformZ (base Calendar.dw) (a.docket k).alpha := by
  change UniformZ _ (if k.morning then fun _ => (1 : K) else fun x : K × K4 => ramp a.hall x.2)
  rw [show a.hall = p.hall from h.hall]
  split
  · exact UniformZ.const _
  · exact h.pool.width.pre_snd

omit [Desk.Compact] [Forecast.Ready] in
lemma alpha_price : Price 0 (a.docket k).alpha := by
  change Price _ (if k.morning then fun _ => (1 : K) else fun x : K × K4 => ramp a.hall x.2)
  rw [show a.hall = p.hall from h.hall]
  split
  · exact fun _ => Price.one
  · exact fun x => ramp_price x.2

omit [Desk.Compact] [Forecast.Ready] in
lemma cut (hm : ¬k.morning) (g) :
    (a.docket k).patch (Function.uncurry g) = Function.uncurry (color p g) := by
  funext x
  unfold Marshal.Docket.patch
  rw [a.patchAt_later k (Bool.eq_false_iff.mpr hm), show a.hall = p.hall from h.hall, h.repair]
  rfl

omit [Desk.Compact] [Forecast.Ready] in
lemma matched :
    Price (credit a.y)
      ((a.docket k).nom .now - (a.docket k).patch (a.docket k).pivot) := by
  by_cases m : k.morning
  · rw [a.patch_morning k m]
    obtain ⟨old, _, eq, repair, pr⟩ := h.cover
    obtain rfl := repair m
    rw [fixed_color] at eq
    intro x
    change Price _ ((a.brochure k .now).nom x.1 x.2 - _)
    rw [eq]
    exact pr x.1 x.2
  · have e : (a.docket k).patch (a.docket k).pivot = _ := h.cut m (a.pivot k)
    rw [e]
    exact fun x => h.toIncome.tag x.1 x.2

omit [Desk.Compact] [Forecast.Ready] in
lemma exact_rear (pair : a.pair) :
    (a.docket k).nom .ahead = (a.docket k).patch (a.docket k).pivot := by
  have b := (h.both pair).2
  change Function.uncurry (a.brochure k .ahead).nom = _
  rw [b.shape]
  exact (h.cut b.later (a.pivot k)).symm

lemma anchors {g₀} (pr : Price a.y.year.crewRadius (g₀ - (a.docket k).pivot)) :
    let d := a.docket k
    Price a.y.year.tol (d.patch g₀ - d.nom .now) ∧
      (a.pair → Price a.z.year.tol (d.patch g₀ - d.nom .ahead)) := by
  intro d
  have diff : Price a.y.year.crewRadius (d.patch g₀ - d.patch d.pivot) := by
    intro x
    rw [Pi.sub_apply, d.patch_sub]
    simpa only [zero_add] using! (h.alpha_price x).smul (pr x)
  constructor
  · rw [← sub_sub_sub_cancel_right (d.patch g₀) (d.nom .now) (d.patch d.pivot)]
    exact (diff.mono (by eprice [a.y.year.pos])).sub
      (h.matched.mono (by eprice [a.y.pos]))
  intro pair
  rw [h.exact_rear pair]
  refine diff.mono ?_
  have I : a.y.Interlace a.z := (h.toIncome.couple (h.both pair).1 (h.both pair).2).2
  change a.z.x * _ ≤ _
  rw [I.x]
  eprice [a.y.pos]

variable [Warden.DriftTheory] [Warden.LowTheory]

lemma fit : Crew.Fit a.y.year.crewWidth (a.docket k).pivot :=
  suit (h.seed_ok.width.mono' ((h.yield.ceiling k).trans (by eprice [a.y.pos])))
    (fun x => h.pool.health (h.pool.toHouse.tight h.seed_ok.toSource) x.1 x.2)

lemma bedside : (a.docket k).Bedside := by
  let d := a.docket k
  have cut : base Calendar.dw ≤ a.y.year.B0 :=
    (h.yield.capital k).trans ((h.yield.ceiling k).trans (by eprice [a.y.pos]))
  have r := h.alpha.mono' cut
  have w : UniformZ a.y.year.B0 d.wall := h.wall_width.mono' cut
  refine ⟨h.alpha_price, r, w, ?_⟩
  intro f fit pr
  obtain ⟨front, rear⟩ := h.anchors pr
  have wf : UniformZ a.y.year.B0 f :=
    fit.width.mono' (show a.y.year.crewWidth ≤ _ by eprice [a.y.year.pos])
  have fw : UniformZ a.y.year.B0 (d.patch f) := w.add' (r.ksmul (wf.sub' w))
  refine ⟨suit fw (fun x => ?_), ?_⟩
  · have hf : Healthy (d.nom .now x) := h.pool.health h.front.event.taut x.1 x.2
    apply hf.transfer _ ((front x).high (by eprice [a.y.year.pos]))
    have sym : (d.wall x).IsSymm := by
      change (a.wall _ _).IsSymm
      rw [h.repair]
      exact h.pool.repair.symm 0 _
    exact sym.add (((fit.symm x).sub sym).smul _)
  · rintro (_|_) e
    · have pair := a.pair_of_occupied k e
      rw [show d.year .ahead = a.z.year from a.year_eq k .ahead (fun _ => pair)]
      exact rear pair
    · exact front

end Grant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Rent
