module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Labeling

/-!
# Slate for Era price comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply

/-- Relaxed endpoint Match. -/
def Twins {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} {r : S.Record} {T : Tray}
    {P Q : Pattern K} (cap : x.Jacket r T) (p : Ticket x P) (q : Ticket x Q)
    (f : Engraving E T P Q)
    {U V : Pattern x.B.N} (m : Mat (x.gear r) x.B.A U V) :=
  ∃ m', Match cap p q f m' ∧ Carbon m m'

namespace Atlas

open Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}


abbrev ferryO (x : Atlas F B U V) := Ferry x.old
abbrev ferryD (n : x.Fleet) (c) := Ferry (x.ship n c)

/-- A line position before naming its seed aglet. Old and D physical batches
may differ off good years; old and D tickets look to common auxiliary patterns.
Costumes agree on K, so these patterns make sense across the branch.
-/
structure Slate (n : x.Fleet) (c : Cabin) where
  shape : I → Lapel B.N.op
  wo (i) : (shape i).Wear (x.old.actor i)
  wd (j) : (shape (x.b.base j)).Wear (x.actor c j)
  o (a : Aglet I) : Batch x.ferryO.N
  d (a : Aglet I) : Batch (ferryD n c).N
  fitO (a) : ∀ᶠ i in U.f, o a i = ((wo i).atWire (a.grade i)).pkt
  fitD (a) : ∀ᶠ j in V.f, d a j = ((wd j).atOne (a.grade (x.b.base j))).pkt

variable {c : Cabin}
namespace Slate
variable (p q : Slate n c)

abbrev P (a : Aglet I) (i) := (p.shape i).pearls (a.grade i)
abbrev O (a : Aglet I) (i) := (p.wo i).atWire (a.grade i)
abbrev D (a : Aglet I) (j) := (p.wd j).atOne (a.grade (x.b.base j))

abbrev Old (a b) := MX x.ferryO (p.o a) (q.o b)
abbrev New (a b) := MX (ferryD n c) (p.d a) (q.d b)

variable {a b : Aglet I}

/-- A pair of horizontal arrows around the given PG letter. -/
def WritesOld (f : x.Edge a b) (m : p.Old p a b) : Prop :=
  ∀ᶠ i in U.f, Carbon (m.val i ()) ((p.wo i).wrap (f i))

def WritesD (f : DPost n c a b)
    (u : p.New p a a) (g : p.New p a b) : Prop :=
  ∀ᶠ j in V.f,
    Carbon (u.val j ()) ((p.wd j).wrapOne (f.peg j)) ∧
    Carbon (g.val j ()) ((p.wd j).wrapOne (f.num j))

/-- A static arrow (navigation in a quote). -/
def Matches (z : Cache k n T) (m : p.Old q a b) (l : p.New q a b) : Prop :=
  ∃ f : ∀ i, Engraving x.g.costumer (T i) (p.P a i) (q.P b i),
    (∀ᶠ i in U.f, ∀ h, Twins (z.original h).jacket (p.O a i) (q.O b i) (f i) (m.val i ())) ∧
    (∀ᶠ j in V.f, Twins (z.caps c j) (p.D a j) (q.D b j) (f (x.b.base j)) (l.val j ()))

end Slate

/-! ## Physical rooms before and after washing -/

abbrev eyesO (x : Atlas F B U V) := x.old.years.viewer x.old.recs

abbrev cold (x : Atlas F B U V) := ridge U (fun i => (x.eyesO.lamp i).film)
abbrev C (x : Atlas F B U V) := x.cold.plan.cat

abbrev roomO (x : Atlas F B U V) (p) := x.cold.obj (x.eyesO.obj p)
abbrev mapO {p q} (f : MX x.ferryO p q) : Mor (x.roomO p) (x.roomO q) :=
  x.cold.plan.map _ _ (x.eyesO.map f)

abbrev ways (x : Atlas F B U V) (c) := (x.rise c).Reads
abbrev pose (x : Atlas F B U V) (w : x.ways c) :=
  (x.rise c).pose x.valid w
abbrev air (x : Atlas F B U V) (w : x.ways c) := (x.pose w).air .bare V
abbrev R (x : Atlas F B U V) (w : x.ways c) := (x.air w).plan.cat

abbrev eyesD (n : x.Fleet) (c) := (x.ship n c).years.viewer (n c)

namespace Cache
variable (z : Cache k n T) (w : x.ways c)

abbrev reel := (x.pose w).reel .bare V (z.raw c)
abbrev film (j) := (z.reel w).film j
abbrev packet (j) (p : Pattern (x.actor c j).B.N) :=
  (z.rawCam c j).store.packet ((x.actor c j).eye (x.weight j)) p

abbrev well (p : Batch (ferryD n c).N) (j) :=
  (z.film w j).v (z.packet j (p j)).wire

abbrev vault (p : Batch (ferryD n c).N) :=
  (x.air w).obj (z.well w p)

abbrev Stroke (p q) :=
  ∀ j, Mor (z.well w p j) (z.well w q j)

variable {p q : Batch (ferryD n c).N}

abbrev mark (f : z.Stroke w p q) : Mor (z.vault w p) (z.vault w q) :=
  (x.air w).plan.map _ _ f

abbrev rinse (j) :=
  (z.film w j).wash

abbrev high (p : Batch (ferryD n c).N) : Sb (z.vault w p) :=
  (x.air w).plan.sub _ fun j => z.rinse w j _ (z.packet j (p j)).q.hi

abbrev low (p : Batch (ferryD n c).N) : Sb (z.vault w p) :=
  (x.air w).plan.sub _ fun j => z.rinse w j _ (z.packet j (p j)).q.lo

/-- D-side raw ambient reading in post-wash wells. -/
def ReadsD (m : MX (ferryD n c) p q) (t : Mor (z.vault w p) (z.vault w q)) : Prop :=
  ∃ f : z.Stroke w p q, z.mark w f = t ∧
    ∀ᶠ j in V.f, ∃ u,
      (z.rawCam c j).ink.ok u ∧
      (z.film w j).sp u = f j ∧
      (z.packet j (p j)).Fits (z.packet j (q j)) u ((eyesD n c).map m j)

end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
