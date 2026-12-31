module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk

/-!
# Paying the active palette at an actual station

Common year and payer data. Role reservations for a spare test channel:
it can be handed from test to seed. Everything else in the unary
station and at the static satellite stays fixed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Wall PIT Supply Peak Emission

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r}

/-- A variant seed/test reservation. -/
structure Pass (x : Years A T) where
  rolesSeed : I → Set ℕ
  rolesTest : I → Set ℕ
  regionSeed (i : I) : (x i).bench.S.Region
  regionTest (i : I) : (x i).bench.S.Region

namespace Pass

def orig (x : Years A T) : Pass x :=
  ⟨fun i => (x i).rolesSeed, fun i => (x i).rolesTest,
    fun i => (x i).regionSeed, fun i => (x i).regionTest⟩

/-- Years with this reservation. -/
@[instance_reducible]
def years (p : Pass x) : Years A T := fun i =>
  { x i with
    rolesSeed := p.rolesSeed i
    rolesTest := p.rolesTest i
    regionSeed := p.regionSeed i
    regionTest := p.regionTest i }

def Spare (p q : Pass x) (U : UFrame I) :=
  (∀ᶠ i in U.f, p.rolesSeed i ⊆ q.rolesSeed i ∧
      q.rolesTest i ⊆ p.rolesTest i ∧
      p.regionSeed i ≤ q.regionSeed i ∧
      q.regionTest i ≤ p.regionTest i ∧
      (x i).bench.S.Bank (p.regionTest i ⊓ q.regionSeed i)) ∧
    ManyRoles U (fun i => p.rolesTest i ∩ q.rolesSeed i)

end Pass

/-- Active palette, payer and request. All low choices.
Use `Pass.orig x` to leave reservations alone. -/
structure Day (S : Wall.Shape r) (x : Years A T) where
  U : UFrame I
  m : T.Records
  F : Face
  Q : Counter S F
  H : F → ℚ
  lamp : x.Wide
  dep : Teller.Deposit (m.station U F) (x.wide lamp m) Q
  y : Pod S (x.machine m)
  static : y.edict.Packet
  right : Stamp (x.machine m)
  sat : Grain (x.machine m).N

namespace Day

variable (d : Day S x) (p : Pass x)

abbrev M := x.machine d.m

abbrev deposit : Teller.Deposit (d.m.station d.U d.F) (p.years.wide d.lamp d.m) d.Q :=
  d.dep

@[instance_reducible]
def active : Pod S d.M where
  wharf := p.years.wharf d.m d.U d.F
  P := d.Q
  H := d.H
  orders := (d.deposit p).layer.toOrders

variable [Serre.Available.{0}]

@[instance_reducible]
def kiosk : Rees.Kiosk d.M where
  left := p.years.scenery.stamp d.m d.F
  right := d.right
  hedge := (p.years.stage d.U).hedge d.m d.F
  viewer := p.years.viewer d.m
  pred := ((p.years.stage d.U).hedge d.m d.F).Grown
  satellite := d.sat
  mask := fun _ => ()

def Ready :=
  (∀ i, 0 < d.H i) ∧ ∃ (b : p.years.Buttons) (j : ℕ → ℕ),
    (d.deposit p).Fits b j

abbrev bare (c : Seal.Mode) :=
  p.years.venue d.U c d.F d.m

open Rees
variable {d p} {H : Heart} {K : Type}

def rebox (q : Pass x) (a : Bracket (d.active p) d.y) : Bracket (d.active q) d.y :=
  ⟨a.left,a.right,a.box⟩

def reTrack {C : Ac.{0}} (q : Pass x)
    (g : Track (Lots (x := d.active p) (y := d.y)) C) :
    Track (Lots (x := d.active q) (y := d.y)) C where
  obj a := g.obj (rebox p a)
  map {a b} f := g.map (x := rebox p a) (y := rebox p b) f

def rebase (q : Pass x) (b : Bourse (d.active p) d.y H K) :
    Bourse (d.active q) d.y H K where
  base := reTrack q b.base
  delta j := reTrack q (b.delta j)
  beta j k a := b.beta j k (rebox p a)
  pays a z := b.pays (rebox p a) (rebox p z)

variable (d p)
abbrev Seed := (d.kiosk p).Seed
abbrev Pack := (d.active p).edict.Packet

def positive (c : ℚ) (s : d.Seed p) (a : d.Pack p) :=
  (d.kiosk p).cx (d.active p) c s a

def lot (s : d.Seed p) (a : d.Pack p) :=
  (d.kiosk p).lot (d.active p) d.y s a d.static

/-- The right tag of every lot. -/
def satellite :=
  (d.right.sheet d.y.P.Yaw * d.sat.sheet 0 * d.static.val).tag

end Day

open Rees
open scoped Ac

variable {B : Machine I} {u y : Pod S B} {H : Heart} {K : Type}

/-- Fragment of accounting needed for detection.
On a suitable collection of good articles, all beta arrows are
jointly epic. Every tape between articles with the same tags
earns, and induces commutative squares with the beta arrows.
The base maps respect composites on all earnings. -/
structure Account (b : Bourse u y H K) (j : ℚ)
    (ok : Bracket u y → Prop) : Prop where
  perm {a d} : ok a → a.left = d.left → a.right = d.right →
    Rib a.box d.box → ok d
  joint {a Z} {g h : Mor ((b.delta j).obj a) Z} : ok a →
    (∀ k, b.beta j k a ≫ₐ g = b.beta j k a ≫ₐ h) → g = h
  pays {a d} (f : Lots a d) : ok a → ok d → a.left = d.left → a.right = d.right →
    b.pays a d f
  natural {a d} (f : Lots a d) k : ok a → ok d → a.left = d.left → a.right = d.right →
    b.base.map f ≫ₐ b.beta j k d = b.beta j k a ≫ₐ (b.delta j).map f
  id {a} : ok a →
    b.base.map (x := a) (y := a) (Tape.id B _) = aid _
  seq {a d e} (f : Lots a d) (g : Lots d e) : ok a → ok d → ok e →
    b.pays a d f → b.pays d e g →
    b.base.map (x := a) (y := e) (Tape.seq f g) = b.base.map f ≫ₐ b.base.map g

namespace Day

variable [Serre.Available.{0}] (d : Day S x) (q : Pass x) {v : Arena S d.M}

/-- Supply accounts at positive lots in the shifted setting. -/
def Banked (r : Duo (d.active q) d.y v) (b : Bourse (d.active q) d.y H K) (h : ℚ)
    (j : Window h) (c : ℚ) :=
  ∃ ok : Bracket (d.active q) d.y → Prop, Account b j ok ∧
    ∀ s a, d.positive q c s a → ok (d.lot q s a) ∧
      Bracket.Open r h (d.lot q s a)

end Day
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
