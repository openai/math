module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Settlement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw.Overtone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.PassportLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Evergreen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Sun
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Relight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Variant

/-! # Visibility at beacon spots by simultaneous insurance at two rooms -/

@[expose] public section

noncomputable section

/-! ## Horn: the Glow drive at a ticket -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Sweep UpperHalfPlane

open Mountain Supply PIT Emission Stereo Cache Probe ArithmeticGeometry.Langlands.Slot
open Fanfare

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {U : UFrame ι}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {x : Years K S} {m : S.Records}
    {h : Perch x U t.fx t.fy m} {g : Grant Z x U m} {τ : Mountain.Task Z}
    {p : x.Buttons} {s : ℕ → ℕ}

variable (o h) in
/-- X prices along the ray. Authoritative at positive imaginary part. -/
abbrev rayX (z : ℂ) := h.vX.P.price (z • rc (qr o.X.ray))

lemma dial_rayX (z : ℍ) : (o.dialX h).price z = rayX o h z :=
  congrArg h.vX.P.price (o.X.slice_eq z)

private lemma heights_dialX (b : ℝ) (bp : 1 ≤ b) :
    heights (o.dialX h) b = rayX o h (b * Complex.I) := by
  rw [heights, dial_rayX]
  congr 1
  apply Complex.ext
  · simpa using imag_re b
  · simpa using imag_im (one_pos.trans_le bp)

theorem lit_of_rayX {n : ℕ} {u : Bow h.X.triCat}
    {f : h.X.Obj → ℂ} {w r c : ℝ}
    (lit : Glow.Lit (fun b => rayX o h (b * Complex.I)) n u w f r c) :
    Glow.Lit (heights (o.dialX h)) n u w f r c := by
  intro j jp b bp d
  rw [heights_dialX b bp]
  exact lit j jp b bp d

open Detect.Signal in
private lemma posLit_of_rayX {n : ℕ} {u : Bow h.X.triCat}
    {f : h.X.Obj → ℂ} {w r : ℝ}
    (pos : PosLit (fun b => rayX o h (b * Complex.I)) n u w f r) :
    PosLit (heights (o.dialX h)) n u w f r := by
  obtain ⟨N, c, hn, hc, sun⟩ := pos
  refine ⟨N, c, hn, hc, ?_⟩
  intro j jp b bp d
  rw [heights_dialX b bp]
  exact sun j jp b bp d

variable [MintLaw] [OvertoneLaw] in
/-- Given clearance and the showing, any ticket with adequate motion
has also the Glow drive. The Y side must have positive annual size. -/
theorem drive_rayX {γ : Meter} {n : ℕ}
    (permit : o.Permit p s h g τ) (inc : o.Incandescent h g τ)
    (showing : o.Showing h g τ)
    {y l q} (sat : o.Satellite h τ l) (hi : o.High τ y) (Q : (o.kite h g τ l).y.Tuned q y)
    {a b : ℝ} (bound : γ.g ≤ n) :
    let op := (o.trolley h g τ l).rack.T q
    γ.Clutches (o.dialX h) (o.dialX h) op.tgt.ob a b g.rate →
    Glow.Drive (fun z => rayX o h z) n (cashBow τ.mask op) g.rate := by
  intro op c
  simp_rw [← dial_rayX]
  obtain ⟨r, rp, factor⟩ : ∃ r, 0 < r ∧ ∀ z,
      ((o.dialX h).price z).Factor ((o.dialX h).price z) op.src.ob r := by
    obtain ⟨r, pos, lim⟩ := inc l sat y hi q Q
    obtain ⟨⟨vou⟩, real⟩ := showing.drum sat
    obtain ⟨_, lim', pay⟩ := OvertoneLaw.ring permit.validAt vou
      (permit.ready.hot permit.pos sat hi Q)
    exact ⟨_, pos.trans_eq (tendsto_nhds_unique lim lim'),
      fun z => pay real _ (permit.ready.x.slice z)⟩
  refine Glow.Drive.of_clutches permit.rate (fun z => ?_)
    ⟨_, rp, fun z X => (factor z).charge X⟩ c bound
  constructor
  · intro a X high
    rw [sub_zero]
    exact fun _ h => (factor z).high (high h)
  · intro a X low
    rw [add_zero]
    exact (factor z).low low

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

/-! ## Insurance -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open Lander Author Clearance Latitude Mountain Mandate BoxOffice
open PIT Probe

set_option autoImplicit false

open Supply Cache Cleaver Emission Rees

/-- Positive volume transfer from the Y plate (to be invoked from
`Mountain.Propane`). -/
def Fuel : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {U : UFrame ι}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Stereo.Twin} {o : Thermo t} {x : Years K S} {m : S.Records}
    {h : Perch x U t.fx t.fy m} {g : Grant Z x U m} {τ : Mountain.Task Z}
    {p : x.Buttons} {s : ℕ → ℕ}
    [MintLaw],
    o.Ready s → h.ValidAt p s → Radiant x U m t.fy → 0 < τ.a →
      o.Incandescent h g τ

open Wall in
private lemma yaw_seat
    {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
    {x : Years K s} {U : UFrame ι} {m : s.Records}
    {r : Roster} {S : Wall.Shape r}
    {y : Pod S (x.machine m)}
    [Serre.Available.{0}]
    {F} {h : Perch x U F y.F m}
    {dy : y.F → ℕ} {py : Glass y h.billY.studio dy}
    (good : py.Good) (ag : Aglet ι) (t : ℚ) :
    ((h.kiosk ag).wy y (Office.seat py t)).tag.yaw = 0 := by
  change 0 + 0 + (Office.seat py t).val.tag.yaw = 0
  rw [zero_add, zero_add]
  exact good.deck.yaw _

section
open Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
    [Serre.Available.{0}]
    {h : Perch x U F G m} (D : Collar h p S)

/-- The day indicated by a collar, on X
reading the same unary enrollment, and quoting exactly
the chosen Y job and packet. -/
private abbrev usher (ag : Aglet I) (s : D.right.edict.Packet) : Glow.Day S x :=
  ⟨U, m, F, D.X, D.H, p, D.dx, D.right, s,
    (h.kiosk ag).right, (h.kiosk ag).satellite⟩

open Kiosk in
private lemma paid
    {i j : ℕ} {o : Thermo ⟨i, j, F, G⟩} {d : ℕ} {q : Award D.left D.right}
    {M : Type} {B : Bourse D.left D.right D.dx.paint.bill.studio.heart M}
    {e : D.Receivers} (ok : e.OK)
    {ag : Aglet I} {s : D.right.edict.Packet} {t c a : ℚ}
    {op}
    (receipt : (Office.hall D o d q B e ag t).call.Receipt c a s op) :
    (usher D ag s).Paid (Glow.pass x h.A) B c a op := by
  obtain ⟨wager, bill, read⟩ := receipt
  exact ⟨e.fx, e.θx, wager, ok.1, bill, read⟩

end

namespace Spot

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {a : Persona b y}

variable (z : Spot a)

/-- Reading the X layout as a storage reservation. -/
abbrev pass (k : Knapsack) : Glow.Pass b.run.years :=
  let e := (z.perch k).A
  ⟨fun i => (e i).rolesSeed, fun i => (e i).rolesTest,
    fun i => (e i).regionSeed, fun i => (e i).regionTest⟩

lemma spare {k : Knapsack} {v : Set ℕ} (h : k.Pass v) :
    (z.pass (k.ascend v)).Spare (z.pass (k.sibling v)) U :=
  Glow.spare _ (fun i => (z.r i).place) h (.of_forall fun i =>
    ⟨(z.r i).union, fun _ inf => (z.r i).bank inf.nonempty⟩)

variable [RoofLaw]

namespace Desk

variable {z} {k : Knapsack} (d : z.Desk k)
variable {q : ℚ} (hq : 0 < q)

/-- Root of the path generator we insure; using this desk's Y gear,
so the static packet corresponds to the static seat in the visit below. -/
abbrev root (q t : ℚ) (ag : Aglet I) (r : ℚ) :
    Pomarium.Root K b.run.years U a.twin (Worth.Mask S) :=
  ⟨a.m, z.perch k, z.o.strait q, (z.grant q t).recipe, z.Ω, ag,
    bar d.gear.py r, z.o.X.ray⟩

/-- Visit uses the chosen Y gear. Hence it is shared across
changes to the X room alone: on the Y side both the wheel
and the glass are unchanged (even when justified
by a different enrollment), so this is actually the same
static seat. -/
abbrev visit (t : ℚ) (ag : Aglet I) (r : ℚ) (g : ℕ) :
    Glow.Visit a.van z.j.j where
  job := (z.perch k).jobY
  static := Office.seat (yrs := b.run.years) (h := z.perch k)
    (y := (z.collar k).right) d.gear.py r
  right := ((z.perch k).kiosk ag).right
  sat := ((z.perch k).kiosk ag).satellite
  bar := q
  i := ⟨q, hq, le_rfl⟩
  g := g
  w := (z.grant q t).rate

variable {t r : ℚ} {ag : Aglet I} {g : ℕ}

lemma backed (sat : z.satellite k t ag) (hi : z.o.High (z.task q t) r) :
    (d.visit hq t ag r g).Backed (z.pass k) (z.perch k).jobP := by
  refine ⟨d.skit.wages.valid, ?_, ?_, _, _, d.skit.enrolled sat.1⟩
  · exact Office.admitted (τ := z.task q t) (yrs := b.run.years)
      (y := (z.collar k).right) (h := z.perch k) (py := d.gear.py)
      z.weathered.ready hq rfl sat d.skit.y.healthy d.stock.2.1 hi
  · exact yaw_seat (x := b.run.years)
      (y := (z.collar k).right) (h := z.perch k) (py := d.gear.py) d.stock.2.1 ag r

end Desk

variable [MintLaw] [PricingAPI] [StationLaw] [Fanfare.OvertoneLaw]
variable [CanvasLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] [Price.Brody]
  [Forge.DialLaw] [StoveLaw] [FundingAPI] [Sweep.KiteAPI] [Mountain.CharterLaw] [TakerLaw]

variable {z} in
theorem Desk.insured {k : Knapsack} (d : z.Desk k) {q : ℚ} (hq : 0 < q)
    {t r : ℚ} {ag : Aglet I} {g : ℕ} (fuel : Fuel)
    (sat : z.satellite k t ag) (hi : z.o.High (z.task q t) r)
    (bound : z.meter.g ≤ g) :
    let u := d.root q t ag r
    u.op ∈ (z.gift k q t).T r ∧
    u.Lives b.run.buttons (fun _ => S.clock.totalDim) ∧
    (d.visit hq t ag r g).Invited (z.pass k) (z.perch k).jobP u.op ∧
    z.meter.Clutches (z.o.dialX (z.perch k)) (z.o.dialX (z.perch k)) u.op.tgt.ob
      q ((r : ℝ) - t) (z.grant q t).rate := by
  have s := d.settled hq sat
  obtain ⟨tuned, receipt, c, wind⟩ := s.pays hi
  have charter := z.charter (t := t) hq
  have inc : z.o.Incandescent (z.perch k) (z.grant q t) (z.task q t) :=
    fuel z.weathered.ready d.skit.validAt (charter.listed d.valid).right hq
  have shown := (Mountain.CharterLaw.hostel charter d.valid).showing s.unlocked
  refine ⟨Thermo.mem_T hi sat tuned, ?_, ?_, c⟩
  · obtain ⟨voucher, real⟩ := shown.drum sat
    rw [funext dial_rayX] at wind
    exact ⟨charter.ready.x, charter.listed d.valid, sat.1, voucher,
      charter.ready.hot charter.pos sat hi tuned, real, wind rfl⟩
  · exact ⟨⟨z.weathered.ready.x, _, _, d.skit.x⟩, paid (z.collar k) d.ok receipt,
      drive_rayX (d.permit hq) inc shown sat hi tuned bound c⟩

variable {z} in
open Detect.Signal Pomarium in
/-- Turning positive-block visibility into input visibility
at a high target, label zero. For this, take a whole
family of insured operations on the same width/aperture line: the hypotheses of
`relit` will apply, in particular

* the target operation interchanges with every one in the family, and
* the billed reading on applying a member's target functor has polynomial
  dependence on aperture with a specified value at zero.
-/
theorem Desk.covered [EvergreenLaw]
    {k : Knapsack} (d : z.Desk k) {q₀ : ℚ} (h₀ : 0 < q₀)
    {r : ℚ} {ag : Aglet I} {g : ℕ} (fuel : Fuel)
    (sat : z.satellite k 0 ag) (hi : z.o.High (z.task q₀ 0) r)
    (bound : z.meter.g ≤ g)
    {fx} (season : Seasonal a z.o z.r z.Ω k fx)
    (pos : PosLit (fun b => rayX z.o (z.perch k) (b * Complex.I))
      g (d.root q₀ 0 ag r).path (z.grant q₀ 0).rate fx 0.435) :
    ∃ M, 0 < M ∧ Glow.Lit (heights (z.o.dialX (z.perch k)))
      g (d.root q₀ 0 ag r).path (z.grant q₀ 0).rate fx 0.435 M := by
  obtain ⟨c, rfl⟩ : ∃ c : ℚ, r = c * q₀ := ⟨_, (div_mul_cancel₀ r h₀.ne').symm⟩
  have high {q : ℚ} (hq : 0 < q) : z.o.High (z.task q 0) (c * q) := by
    change 0 + z.o.card.bar * q₀ ≤ c * q₀ at hi
    change 0 + z.o.card.bar * q ≤ _
    rw [zero_add, mul_le_mul_iff_left₀ h₀] at hi
    rwa [zero_add, mul_le_mul_iff_left₀ hq]
  have insure {q} (h : 0 < q) := d.insured h fuel sat (high h) bound
  obtain ⟨_, lives, invite, _⟩ := insure h₀
  have ok : z.meter.OK := gear_ok _ (d.settled h₀ sat).key
  refine relit (a := fun q _ => (d.root q 0 ag (c * q)).path) (w := fun q => (z.grant q 0).rate)
    (c := c) (n := 2 * S.clock.totalDim)
    h₀ (by norm_num) ok bound season.spins season.bounded ?_
    (fun _ h => (z.charter h).rate) ?_ ?_ ?_ (posLit_of_rayX pos)
  · intro q h
    obtain ⟨_, _, _, clutch⟩ := insure h
    rw [Rat.cast_zero, sub_zero, Rat.cast_mul] at clutch
    exact clutch
  · intro u _
    rw [heights, dial_rayX]
    exact Glow.Drive.sends invite.motor _
  · intro q h
    have mix := EvergreenLaw.shuffle lives (insure h).2.1
    exact mix
  · intro v π
    obtain ⟨p, deg, zero, eval⟩ := season.poly v π c
    exact ⟨p, deg, zero, fun q h => eval q h _ (insure h).1⟩

variable [SkitLaw] [Glow.PassportLaw]

/-- Two visits sharing static data. The policy only asks
for this at label zero. -/
theorem glow (fuel : Fuel) (k : Knapsack) (v : Set ℕ)
    (q r : ℚ) (g : ℕ) {w fx}
    (h : k.Pass v) (bound : z.meter.g ≤ g)
    (claim : Glow.Certificate z.H (a.layout z.o) z.Ω z.X w)
    (counts : a.CountsSlip z.H false z.X (z.perch (k.ascend v)).A w fx)
    (hq : 0 < q)
    (hi : z.o.High (z.task q 0) r)
    (_season : Seasonal a z.o z.r z.Ω (k.ascend v) fx) :
    ∃ op ∈ (z.gift (k.ascend v) q 0).T r, ∃ M, 0 < M ∧
      Glow.Lit (heights (z.o.dialX (z.perch (k.ascend v)))) g (cashBow z.Ω op)
        (z.grant q 0).rate fx 0.435 M := by
  obtain ⟨d⟩ := z.staff _ h.ascend
  obtain ⟨d'⟩ := z.staff _ h.sibling
  obtain ⟨ag, sat⟩ := d.satellite 0
  have sat' : z.satellite (k.sibling v) 0 ag := sat
  obtain ⟨ticket, _, left, _⟩ := d.insured hq fuel sat hi bound
  obtain ⟨_, _, right, _⟩ := d'.insured hq fuel sat' hi bound
  obtain ⟨M, pos, lit⟩ := Glow.PassportLaw.detect (d.visit hq 0 ag r g)
    z.performer.active.prelude z.placed.valid claim (z.spare h)
    left right (d'.backed hq sat' hi)
  unfold Persona.CountsSlip at counts
  rw [← counts]
  exact ⟨_, ticket, _, pos, lit_of_rayX lit⟩

theorem policy (fuel : Fuel) :
    Policy a z.D z.o z.r z.H z.Ω z.X z.Y z.px z.py (z.δ * z.w.margin (2 * S.clock.totalDim)) where
  right _ _ := z.right
  prices := z.prices
  glow k v q r g _ _ h _ bound claim counts hq := z.glow fuel k v q r g h bound claim counts hq.1

end Spot

/-- Issues policies assuming the input laws. -/
theorem issueLaw
    [CanvasLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] [Price.Brody] [Forge.DialLaw]
    [StoveLaw] [FundingAPI] [Sweep.KiteAPI] [StationLaw] [Fanfare.OvertoneLaw]
    [Mountain.CharterLaw] [TakerLaw] [SkitLaw] [Glow.PassportLaw]
    (fuel : Fuel) : PolicyLaw where
  issue r _ _ _ _ j _ _ _ _ standing performer coverage pos placed :=
    Spot.policy ⟨_, _, r, _, _, _, _, j, _, _, _, _, _,
      standing, performer, coverage, pos, placed⟩ fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
