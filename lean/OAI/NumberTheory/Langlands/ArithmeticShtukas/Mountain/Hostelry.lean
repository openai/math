module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TravelLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw.Overtone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bandpass

/-!
# Hostelry

Translate Gear load comparisons to gifts. A load at right y
uses the Moon width for -label and one packet tuned to y.
Its total width is therefore the beam width for y-label.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory DG
open Cuisine Cache Sweep Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {o : Thermo t} {τ : Task Z} {m : S.Records} {s : ℕ → ℕ}
variable {h : Perch x U t.fx t.fy m} {p : x.Buttons} {g : Grant Z x U m}

omit [Serre.Available] in
lemma Beam.Positive.brightStencil {F : Face} {b : Beam F} (p : b.Positive) :
    Gear.White F b.stencil := by
  refine ⟨rfl, fun c => ?_⟩
  change 0 < F.extend b.ray c
  simpa using p c

omit [Serre.Available] in
lemma Beam.Positive.bright {F : Face} {b : Beam F} (p : b.Positive)
    {d} (e : F.light s = d) : Gear.Ray F s (b.lot d) :=
  ⟨p.lot e, p.brightStencil.pos⟩

namespace Thermo.Charter
variable (a : o.Charter p s g τ) (v : h.Valid U)
include a v

lemma permit : o.Permit p s h g τ :=
  ⟨a.license, v⟩

lemma manifest [MintLaw]
    {l} (e : o.Satellite h τ l) {y} (hi : o.High τ y) {q : h.tY.Packet}
    (tune : (o.kite h g τ l).y.Tuned q y) :
    Gear.Load (a.listed v) τ.mask l q ∧
    Gear.total h l q = o.Y.width (y - τ.label) := by
  obtain ⟨r, w⟩ := (o.tunedY ..).mp tune
  refine ⟨⟨e.1, a.ready.hot a.pos e hi tune, r⟩, ?_⟩
  rw [Gear.total, Gear.width, w, e.2, add_comm, width_add_moon]

lemma cargo [MintLaw] (u : o.Unlocked h g τ) {y c} (hc : c ∈ (o.gift h g τ).T y) :
    ∃ (l : Aglet I) (q : h.tY.Packet),
      Gear.safe (a.listed v) τ.mask l ∧
      Gear.Load (a.listed v) τ.mask l q ∧
      Gear.total h l q = o.Y.width (y - τ.label) ∧
      c = (Gear.rack (a.listed v) τ.mask l).T q := by
  obtain ⟨hi, l, e, q, tune, rfl⟩ := (mem_T_iff ..).mp hc
  obtain ⟨load, total⟩ := a.manifest v e hi tune
  exact ⟨l, q, u.safe e, load, total, rfl⟩

section
variable [RoofLaw] [Gear.TravelLaw]

lemma park : Gear.Park (a.listed v) τ.mask :=
  Gear.TravelLaw.park _ _

lemma secure {l} (e : o.Satellite h τ l) (safe : (o.trolley h g τ l).Safe) :
    o.Unlocked h g τ := by
  unfold Unlocked
  simpa only [e.2] using (a.park v).secure e.1 safe

lemma neat [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    (u : o.Unlocked h g τ) :
    (o.carousel h g τ).Plain o.d := by
  intro l l' e e'
  obtain ⟨r⟩ := ((a.permit v).kite l).x.rod
  exact ⟨r, r, Nick.square_id.mp ((a.park v).S e.1 e'.1
    (e.2.trans e'.2.symm) (u.safe e') r a.ready.x.brightStencil)⟩

omit a v [RoofLaw] [Gear.TravelLaw] in
lemma sameAperture {τ' : Task Z} (ha : τ.a = τ'.a) (b : o.Charter p s g τ) :
    o.Charter p s g τ' := by
  cases τ; cases τ'
  cases ha
  exact ⟨b.ready, b.pos, b.rate, b.tide, b.live, b.bountyX, b.bountyY⟩

variable [MintLaw]

lemma matched {τ' : Task Z} (ha : τ.a = τ'.a) (hm : τ.mask = τ'.mask)
    (u : o.Unlocked h g τ) (u' : o.Unlocked h g τ') :
    (o.gift h g τ).Unison (o.gift h g τ') τ τ' (Gear.bridge h) := by
  intro y y' c c' he hc hc'
  obtain ⟨l, q, s, j, w, rfl⟩ := a.cargo v u hc
  obtain ⟨l', q', s', j', w', rfl⟩ := (a.sameAperture ha).cargo v u' hc'
  cases τ; cases τ'; cases ha; cases hm
  obtain ⟨k⟩ := (a.park v).T j j' (by rw [w, w', he]) s s'
  exact ⟨k ≪≫ Nick.preId _⟩

lemma liftGrowth {h' : Perch x U t.fx t.fy m} (v' : h'.Valid U)
    (e : h.B = h'.B) (grow : x.Growth U h.A h'.A)
    (u : o.Unlocked h g τ) (u' : o.Unlocked h' g τ) :
    let f := x.enlarge U h.A h'.A .direct t.fx m
    ∀ ⦃y c⦄, c ∈ (o.gift h g τ).T y →
      ∃ b ∈ (o.gift h' g τ).T y, c.Square b f f := by
  obtain ⟨⟨A, B, j, k⟩⟩ := h'
  change h.B = B at e
  subst B
  let cfg : Config x := ⟨A, h.B, j, k⟩
  let h' := Gear.refit h cfg
  intro _ y c hc
  obtain ⟨hi, l, el, q, tune, rfl⟩ := (mem_T_iff ..).mp hc
  have el' : o.Satellite h' τ l := el
  refine ⟨_, mem_T hi el' (q := q) tune, ?_⟩
  exact (a.park v).fitting (c := cfg) (a.listed v') grow
    (a.manifest v el hi tune).1 (u.safe el) (u'.safe el')

end

variable [RoofLaw] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
variable {J : Type} {V : UFrame J} {T : Theme J} {y : Years K T} {n : T.Records}

lemma rail {h' : Perch y V t.fx t.fy n} {p' : y.Buttons} {g' : Grant Z y V n}
    (a' : o.Charter p' s g' τ) (v' : h'.Valid V) {f : Gear.Arrows h h'}
    (j : Gear.Wayfare (a.listed v) (a'.listed v') τ.mask f)
    (u : o.Unlocked h g τ) (u' : o.Unlocked h' g' τ) :
    (o.carousel h g τ).Rail (o.carousel h' g' τ)
      o.d (Gear.bridge h) (Gear.bridge h') f.X f.Y f.Z where
  high := rfl
  S := by
    obtain ⟨l, e⟩ := o.satellite h (a.listed v).valid τ
    obtain ⟨l', e'⟩ := o.satellite h' (a'.listed v').valid τ
    obtain ⟨r, r', q⟩ := j.S e.1 e'.1 (e.2.trans e'.2.symm) (u'.safe e')
      (a.ready.x.bright a.ready.dx)
    exact ⟨_, ⟨l, e, r, rfl⟩, _, ⟨l', e', r', rfl⟩, q⟩
  T hi := by
    obtain ⟨c, hc⟩ := (a.permit v).nonempty_T hi
    obtain ⟨c', hc'⟩ := (a'.permit v').nonempty_T hi
    refine ⟨c, hc, c', hc', (through_cut j.commute.w.symm).mpr ?_⟩

    obtain ⟨_, _, s, b, w, rfl⟩ := a.cargo v u hc
    obtain ⟨_, _, s', b', w', rfl⟩ := a'.cargo v' u' hc'
    exact j.T b b' (w.trans w'.symm) s s'

end Thermo.Charter

/-- Slice needed here of the station opening law. -/
class PassportLaw : Prop where
  opened [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {x : Years K S} {p} {g : Grant Z x U m} {h : Perch x U t.fx t.fy m}
    (a : o.Charter p s g τ) (v : h.Valid U) {l} (e : o.Satellite h τ l) :
    Opened p s (o.strait τ.a) (o.trolley h g τ l)

omit [Serre.Available] in
theorem passportLaw [PlusLaw] : PassportLaw where
  opened a v _ e := PlusLaw.opens (a.listed v) e.1 _

alias Thermo.Charter.opened := PassportLaw.opened

namespace Thermo.Charter

lemma clocked [PassportLaw] [Fanfare.OvertoneLaw] [MintLaw]
    (a : o.Charter p s g τ) (v : h.Valid U) :
    o.Clocked h g τ := by
  intro l y q e hi tune
  have w := (a.opened v e).wrap
  obtain ⟨_, b, f⟩ := Fanfare.OvertoneLaw.ring (a.listed v).valid
    w.day.voucher.some (a.ready.hot a.pos e hi tune)
  exact ⟨_, b, fun u => AtCenter.of_factor <|
    f (w.fire.realizes (u.safe e)) _ (a.ready.x.slice UpperHalfPlane.I)⟩

lemma showing [PassportLaw] [Fanfare.OvertoneLaw] [MintLaw]
    (a : o.Charter p s g τ) (v : h.Valid U) (u : o.Unlocked h g τ) :
    o.Showing h g τ where
  drum e :=
    let w := (a.opened v e).wrap
    ⟨w.day.voucher, w.fire.realizes (u.safe e)⟩
  sync e hi tune :=
    ⟨tune, (a.opened v e).wrap.fire.accord (u.safe e) _
      (Stand.coeff x U m).master.toGood _ (a.ready.hot a.pos e hi tune)⟩
  src := (a.clocked v).src u

end Thermo.Charter

section CharterPart

variable [PassportLaw] [Fanfare.OvertoneLaw] [RoofLaw] [Gear.TravelLaw]
variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]

namespace Thermo.Charter

lemma lodging (a : o.Charter p s g τ) (v : h.Valid U) :
    o.Hostel h g τ where
  unlock := a.secure v
  showing := a.showing v
  plain := a.neat v
  unison := a.matched v

end Thermo.Charter

variable [EnlargeLaw]

variable [BareLaw] {c : Crew K S}

lemma Thermo.Charter.uphill {g : Grant Z c.years U m}
    (a : o.Charter c.p s g τ) : o.Alpine s c U m g τ where
  toLicense := a.license
  base ac k l := by
    have u := ac k l
    have v : (k.perch c U t m).Valid U := l.cfg
    have v' : (k.next.perch c U t m).Valid U := l.next.cfg
    have p := a.lodging (h := k.perch c U t m) v
    refine ⟨p.showing u, p.plain u,
      l.edge.shows a.ready.x a.license.fx,
      p.unison rfl rfl u u rfl, ?_⟩
    intro y b hb
    obtain ⟨z, _, hz⟩ := a.liftGrowth v v' rfl l.edge.growth u
      (ac k.next l.next) hb
    exact ⟨z, hz⟩

section
variable {k : Knapsack} {g : Grant Z c.years U m}

omit [PassportLaw] [Fanfare.OvertoneLaw] [RoofLaw] [Gear.TravelLaw] [EnlargeLaw] [BareLaw]
  [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] in
private lemma Thermo.Charter.chair (a : o.Charter c.p s g τ) (l : k.Sound) :
    (k.perch c U t m).Listed c.p s (o.strait τ.a) g.recipe :=
  a.listed l.cfg

variable {J : Type} {V : UFrame J} {T : Theme J} {d : Crew K T}
    {n : T.Records} {g' : Grant Z d.years V n}

omit [PassportLaw] [Fanfare.OvertoneLaw] [Gear.TravelLaw] [EnlargeLaw] [BareLaw] in
private lemma Thermo.Charter.enters (a : o.Charter c.p s g τ)
    (a' : o.Charter d.p s g' τ) {r : Road c U m d V n}
    (pass : ∀ {k : Knapsack} (l : k.Sound),
      Gear.Wayfare (a.chair l) (a'.chair l) τ.mask
        ⟨r.arr t.fx k.X, r.arr t.fy k.Y, r.arr t.fx k.next.X⟩) :
    o.Enters r g g' τ where
  access ac k l := (pass l).secure (ac k l)
  rails ac ac' k l := a.rail l.cfg a' l.cfg (pass l) (ac k l) (ac' k l)

private lemma Thermo.LiftOff.proceed [PavingLaw] {b : U.Branch V} {σ : Shift c.years b d.years}
    (a : o.LiftOff σ c.p d.p s g g' τ)
    (e : σ.Adjusts c.streets d.streets)
    (x : σ.Air c.p d.p s t.fx m n 1) (y : σ.Air c.p d.p s t.fy m n 1) :
    o.Railway s (.emit σ m n) g g' τ := by
  refine Enters.emit (a.src.enters a.tgt ?_) a.src.uphill a.tgt.uphill a.rate e x y
  intro k l
  have f : Gear.Fly (a.src.chair l) (a.tgt.chair l) σ :=
    ⟨l.x.air e x, l.y.air e y, l.next.x.air e x, a.closed, a.cross⟩
  exact Gear.TravelLaw.fly _ _ f _

end

variable [PavingLaw]
namespace Thermo.Elevate
variable {m' : S.Records} {g : Grant Z c.years U m} {g' : Grant Z c.years U m'}
    (a : o.Elevate c.p s g g' τ)

include a

private lemma up (x : c.years.Incl U c.p s t.fx m m' 1)
    (y : c.years.Incl U c.p s t.fy m m' 1) :
    o.Railway s (.incl c U m m') g g' τ := by
  refine Enters.incl (a.src.enters a.tgt ?_) a.src.uphill a.tgt.uphill a.rate x y
  intro k l
  have b : Gear.Board (a.src.chair l) (a.tgt.chair l) := ⟨x, y, a.cross, a.switching⟩
  exact Gear.TravelLaw.board _ _ b _

private lemma down (x : Fast c U s t.fx m m') (y : Fast c U s t.fy m m') :
    o.Railway s (.back c U m m') g' g τ := by
  refine (a.up x.toIncl y.toIncl).back x y ?_
  intro ac k l
  have b : Gear.Board (a.src.chair l) (a.tgt.chair l) :=
    ⟨x.toIncl, y.toIncl, a.cross, a.switching⟩
  have r := Gear.TravelLaw.back _ _ b τ.mask ⟨x.speed, y.speed⟩
  have := r.isoX
  have := r.isoY
  have := r.isoZ
  exact r.pass.secure (ac k l)

end Thermo.Elevate

omit [Serre.Available] [RoofLaw] in
theorem charterLaw : CharterLaw where
  hostel a := a.lodging
  flex a v := a.liftGrowth v
  alpine a := a.uphill
  incl a := a.up
  back a := a.down
  emit a := a.proceed

end CharterPart

/-! ## Sample: Pay the seawall dues and land -/

variable [PassportLaw] [Fanfare.OvertoneLaw] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
variable [CharterLaw] [WeirAPI] [RoofLaw] [PricingAPI]

variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex U} {a : Gondola h π o τ}

lemma Gondola.Warm.settled {r} (w : a.Warm s r)
    (k : o.Cableway π a.p s a.g a.pay τ)
    (j : Seawall.Ready (π := π) a.trolley a.roll s) :
    a.Settled := by
  refine w.toStops.settled (w.snug ?_) j ((k.src.hostel w.permit.layout).unlock w.satellite)
  apply w.budget (k.src.clocked w.permit.layout)
  exact (k.rows.and w.permits).mono fun _ b => b.1.clocked b.2.layout

variable [PavingLaw] {c : Crew K S} {g : Grant Z c.years U m} {q : RowGrants Z c π m}

lemma Thermo.Cableway.landed (a : o.Cableway π c.p s g q τ)
    (ci : W.CI) (bij : Function.Bijective π)
    (go : ∀ k l {r}, let b := carriage k c π o g q τ l
      b.Warm s r → Seawall.Ready (π := π) b.trolley b.roll s) :
    o.Landing s (.scan c π m) g q τ := by
  refine landing_scan a.src.alpine (a.rows.mono fun _ b => b.alpine) a.rate ?_ ?_ ?_

  · exact ⟨ci, bij, a.src.license.fx, a.rows.mono fun _ b => b.license.fx⟩
  · exact ⟨ci, bij, a.src.license.fy, a.rows.mono fun _ b => b.license.fy⟩
  · intro k _ l _ w
    exact w.settled a (go k l w)

/-! ### The sample authorization -/

omit [PassportLaw] [Fanfare.OvertoneLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [CharterLaw]
  [WeirAPI] [PavingLaw] in
lemma Gondola.Warm.reach {r} (w : a.Warm s r)
    (k : o.Cableway π a.p s a.g a.pay τ)
    (ci : W.CI) (bij : Function.Bijective π)
    (law : Reef.ReefLaw) :
    Seawall.Ready (π := π) a.trolley a.roll s := by
  have b : Reef.Border π h a.p s (o.strait τ.a) a.g.recipe
      (fun i => (a.pay i).recipe) τ.mask := by
    obtain ⟨_, _, g, gs, fee⟩ := k.fees
    exact
      { ci := ci
        bij := bij
        listed := k.src.listed w.permit.layout
        rows := (k.rows.and w.permits).mono fun _ j => j.1.listed j.2.layout
        cross := fun j => k.cross ⟨j.1, j.2.1⟩
        fee := ⟨_, _, g, gs, fun _ _ j => fee _ _ ⟨j.1, j.2.1⟩ j.2.2 _⟩ }
  refine law.ready b a.l a.moon w.satellite.1 ?_
  exact (w.satellites.and w.released).mono fun _ j =>
    ⟨j.1.1, rfl, j.2.unlocked.safe j.1⟩

omit [Serre.Available] [RoofLaw] [PricingAPI] in
theorem cablewayLaw (law : Reef.ReefLaw) : CablewayLaw where
  land a ci bij := a.landed ci bij fun _ _ _ w => w.reach a ci bij law

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
