module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint

/-!
# Year calendars of emissions

Only data at each site. The generic hall uses a single station:
it should give the same emission (on valid inputs) independently
of which flight is used to visit it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply Anchor Emission UV Cuisine Tide PIT Mountain

namespace Preamble
variable (α : Preamble W)

omit [Reamp] [VelocityKit] in
abbrev strait (d) (j : ℚ) : Strait (α.pair d) :=
  ⟨(α.side d).pin.val.2,(α.side (!d)).pin.val.2, (α.card.g : ℝ) * j⟩

omit [Reamp] [VelocityKit] in
lemma strait_sound (d) {j} (pos : 0 < j) : (α.strait d j).Sound :=
  ⟨α.pair_good d,(α.side d).pin.property,(α.side (!d)).pin.property,
   mul_nonneg (by exact_mod_cast α.ready.g.le) (Rat.cast_nonneg.mpr pos.le)⟩

omit [Reamp] [VelocityKit] in
lemma bound (d) (j) :
    (α.strait d j).bound = ((α.dial d).threshold j : ℝ) := (Rat.cast_mul _ _).symm


abbrev RPack (_ : Preamble W) (U : UFrame I) :=
  Pack ((W.Rgov.script).theme I) U

abbrev seat (i : W.Rgov.Pad U) : α.RPack U := (spur i).pack α.b.union

abbrev hallPack := (spur α.hall).pack α.b.union

abbrev patch (x : α.Glow I) :=
  W.Rgov.rPatch x.land (x.pal α.b)

structure Lit (N : ℕ) (x : α.Glow I) (p : α.RPack U) : Prop where
  good : x.Good U α.b
  late : x.Late U N
  ok : p.Ok ⊤ (α.patch x) α.b.union


abbrev Inc (x : α.Glow I) (p p' : α.RPack U) :=
  (plot ⊤ (α.patch x) α.b.union).Inc p.deck p.m p'.deck p'.m

abbrev RU (_ : Preamble W) : Prop := RUp W.Rgov (W.bg.fuel g.setup)

abbrev GU := GUp α.G (W.bg.fuel g.setup) α.s

variable {α} {N : ℕ} {x : α.Glow I} {p p' : α.RPack U}

lemma Lit.mono (h : α.Lit N x p) {n : ℕ} (le : n ≤ N) : α.Lit n x p :=
  ⟨h.good,h.late.mono le,h.ok⟩

lemma Lit.also (h : α.Lit N x p) (ok : p'.Ok ⊤ (α.patch x) α.b.union) : α.Lit N x p' :=
  ⟨h.good,h.late,ok⟩

lemma Lit.ground (h : α.Lit N x p) (up : α.RU)
    {E : Face} (ne : E.Nonempty) (le : E ⊆ α.b.union) :
    (W.Rgov.years I).Ground (⊤ : TempoBand U) (W.Rgov.coupon I)
      g.dimensions (α.patch x) E α.b.union :=
  ⟨(up.dawn h.good.eligible).sunrise _,ne,le⟩

lemma Lit.age (h : α.Lit N x p) (up : α.RU)
    {E : Face} (ne : E.Nonempty) (le : E ⊆ α.b.union) :
    (W.Rgov.years I).Age U (W.Rgov.coupon I) g.dimensions p.deck E p.m :=
  Mountain.age (h.ground up ne le) h.ok

lemma Lit.incl (h : α.Lit N x p) (up : α.RU) (i : α.Inc x p p')
    {E : Face} (ne : E.Nonempty) (le : E ⊆ α.b.union) :

    (W.Rgov.years I).Incl U (W.Rgov.coupon I) g.dimensions E p.m p'.m 1 :=
  Mountain.incl (h.ground up ne le) i

lemma lit {i : W.Rgov.Pad U} (h : Seated α.b N x i) : α.Lit N x (α.seat i) :=
  ⟨h.good,h.late,spur_apt h.apt⟩

/-- Lots of depth to spare; used for translucent receipts here. -/
abbrev Bright (α : Preamble W) (x : α.Glow I) (p : α.RPack U) : Prop :=
  ∀ N, α.Lit N x p

/-- We keep a hop around to activate at the hall. -/
def Sunny (α : Preamble W) : Prop :=
  ∃ (I : Type) (U : UFrame I) (b : Hop α U), b.OK

end Preamble

lemma Hop.OK.sunny {α : Preamble W} {b : Hop α U} (h : b.OK) : α.Sunny :=
  ⟨I,U,b,h⟩

lemma Hop.OK.bright {α : Preamble W} {b : Hop α U} (h : b.OK) :
    α.Bright b.x (α.seat b.pad) := fun N => Preamble.lit (h.seated N)


structure Payload (α : Preamble W) {M : Machine I} (U : UFrame I) (L : Lamps M)
    extends StripPair α.l U L where
  k : Recipe U L (Plaque g.setup)

instance {α : Preamble W} {M : Machine I} {L : Lamps M} : Nonempty (Payload α U L) :=
  ⟨⟨⟨fun _ => ⟨fun _ _ _ => ⊤⟩,fun _ => ⟨fun _ _ _ => ⊤⟩⟩,⟨fun _ _ _ => ⊤⟩⟩⟩


/-- One payload per station at every orientation and aperture j.
Thus walking through layouts does not require emission choices
independent of the deck. Worthlessness is allowed
off the eligible sites. -/
structure Ephemeris (α : Preamble W) where
  plan (d : Bool) (j : ℚ) : Blueprint α.l
  r (d : Bool) (j : ℚ) {I : Type} {U : UFrame I} (x : α.Glow I) (p : α.RPack U) :
    Payload α U ((W.Rgov.years I).lamp p.m)
  hall (d : Bool) (j : ℚ) :
    Payload α mainU ((α.G.years _).lamp α.hall.data)

namespace Ephemeris
variable {α : Preamble W} (e : Ephemeris α)

/-- At a pad. -/
abbrev atSeat (d j) (x : α.Glow I) (i : W.Rgov.Pad U) :=
  e.r d j x (α.seat i)

/-- For use at the first, gap-producing, station. -/
abbrev pilot (x : α.Glow I) (i : W.Rgov.Pad U) :=
  e.atSeat false 1 x i

def Reserves : Prop :=
  ∀ d j, 0 < j → (e.plan d j).Good (α.origin j) (α.strait d j)

end Ephemeris




variable {α : Preamble W} {N : ℕ}

lemma Preamble.Lit.ci {x : α.Glow I} {p : α.RPack U} (h : α.Lit N x p) : U.CI := by
  obtain ⟨a,ha⟩ := h.ok.nonempty
  exact (h.ok.valid.tempo a ha).ci

/-- Slight generality in tempos is convenient e.g. to feed users
with their own pad choices. -/
structure Sweep (α : Preamble W) (U : UFrame I) (V : UFrame J) where
  x : α.Glow (Σ _ : I, J)
  p : α.RPack (U.bind (fun _ => V))
  y : I → α.Glow J
  deck : I → Deck V

namespace Sweep
variable (s : Sweep α U V)

abbrev row (i : I) : α.RPack V :=
  ⟨s.deck i, fun j => s.p.m ⟨i,j⟩⟩

structure OK (N : ℕ) : Prop where
  ci : U.CI
  lit : α.Lit N s.x s.p
  rows : ∀ᶠ i in U.f, α.Lit N (s.y i) (s.row i)
  sync (i) : Deck.Sync ((reel U V).piece i) s.p.deck (s.deck i)
  reads (i) : s.x.Reads (s.y i) (fun j => ⟨i,j⟩)

variable {s}

lemma OK.mono (h : s.OK N) {n} (le : n ≤ N) : s.OK n :=
  ⟨h.ci,h.lit.mono le,h.rows.mono fun _ hi => hi.mono le,h.sync,h.reads⟩

lemma OK.choir (h : s.OK N) (up : α.RU) {E : Face} (ne : E.Nonempty) (le : E ⊆ α.b.union) :

    (W.Rgov.years _).Choir (reel U V) (W.Rgov.coupon _) g.dimensions E s.p.m :=
  ⟨h.ci,Function.bijective_id,(h.lit.age up ne le).grown,
    h.rows.mono fun _ hi => (hi.age up ne le).grown⟩

end Sweep

abbrev Preamble.sweep (α : Preamble W) (t : α.Roll U V) : Sweep α U V :=
  ⟨t.root,α.seat t.pad,t.row,fun i => (α.seat (t.strip i)).deck⟩

lemma Preamble.sweep_ok {t : α.Roll U V} (h : t.Plays N) :
    (α.sweep t).OK N :=
  ⟨h.ci, lit h.seated,h.seats.mono fun _ hi => lit hi,h.sync,h.reads⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

