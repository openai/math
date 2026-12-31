module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Slate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Mess

/-!
# Era raw price statement

The annual inputs (`Cache`) include no enamel or year-motion claims.
Spell out what ambient-wash receipt at Era level is required to yield
the Fee-level comparison in the later work. Here there is no clipping or
even width requirement: these are receipts in the unlimited rooms.

The Old-room to pose-room transition exact functor represents marker
intervals, with nav and PG actions compatible with the raw arrows under
representations. The PG peg becomes invertible even `before` taking
marker quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

namespace Atlas

open PIT Supply Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}


variable {c : Cabin}

abbrev spin (x : Atlas F B U V) (c) := (x.rise c).Orbit
abbrev epi (x : Atlas F B U V) (e : Bool) (s : x.spin c) : x.ways c := .ep e s

namespace Cache
variable (z : Cache k n T)

section EP
variable (e : Bool) (s : x.spin c)

abbrev twin :=
  (x.rise c).twins x.valid (z.raw c) (z.ep c e) ((x.rise c).turns e s)

abbrev fleet (j) := (z.twin e s j).fleet
abbrev table (j) := (z.fleet e s j).table (x.weight j)

abbrev Actual (p q : Batch (ferryD n c).N) :=
  (j : J) → (z.fleet e s j).AMat (p j) (q j)

def ReadsA {p q} (m : z.Actual e s p q)
    (t : Mor (z.vault (x.epi e s) p) (z.vault (x.epi e s) q)) : Prop :=
  ∃ f : z.Stroke (x.epi e s) p q, z.mark (x.epi e s) f = t ∧
    ∀ᶠ j in V.f,
      (z.table e s j (p j)).ReadsA (z.table e s j (q j))
        (fun i => ((z.fleet e s j).A.eye (x.weight j)).map (m j i).eval) (f j)

/-- A-side PG annual evidence. The two wearers must agree as tags (same
grammar: unit, wire, or pair), not just on K auxiliary objects. -/
def WritesA (p : Slate n c) {a b : Aglet I} (f : APost x e a b)
    (u : z.Actual e s (p.d a) (p.d a)) (g : z.Actual e s (p.d a) (p.d b)) : Prop :=
  ∀ᶠ j in V.f, ∃ w : (p.shape (x.b.base j)).Wear ((x.finish e).actor j),
    (p.wd j).Ditto w ∧ ∀ i,
    Carbon (u j i) (w.wrapOne (f.peg j)) ∧ Carbon (g j i) (w.wrapOne (f.num j))

end EP

/-- Unlimited price room representation with PG action property.
In the formulas the `p` argument is the price position before naming
the seed's aglet. -/
structure Receipt (w : x.ways c) where
  α : AF x.C (x.R w)
  exact : α.Exact
  isometry (X) : elen (x.R w) (α X) = elen x.C X
  q (p : Slate n c) (a : Aglet I) :
    Sq (z.vault w (p.d a)) (α (x.roomO (p.o a)))
  hi (p a) : (q p a).hi = z.high w (p.d a)
  lo (p a) : (q p a).lo = z.low w (p.d a)

namespace Receipt
variable {z} {w : x.ways c} (r : z.Receipt w)

/-- Peg-price compatibility. The peg stroke lifts to an ambient room
isomorphism. On factoring it out, the other lifted stroke respects
the raw Old room action. -/
def Compatible (p : Slate n c) {a b} (m : p.Old p a b)
    (P : Mor (z.vault w (p.d a)) (z.vault w (p.d a)) → Prop)
    (G : Mor (z.vault w (p.d a)) (z.vault w (p.d b)) → Prop) :=
  ∃ (i : IsoA (z.vault w (p.d a)) (z.vault w (p.d a))), ∃ h,
    P i.hom ∧ G (i.hom ≫ₐ h) ∧
      (r.q p a).Square (r.q p b) h (r.α.map (mapO m))

variable [Horizon]

structure Pays : Prop where
  nav (p q : Slate n c) {a b} (m : p.Old q a b) (l : p.New q a b) :
    p.Matches q z m l → ∃ h, z.ReadsD w l h ∧
      (r.q p a).Square (r.q q b) h (r.α.map (mapO m))
  pg {a b} (p : Slate n c) (f : x.Edge a b) (m : p.Old p a b)
      (t : DPost n c a b) (u : p.New p a a) (g : p.New p a b) :
    z.WrittenD f t → p.WritesOld f m → p.WritesD t u g →
      r.Compatible p m (z.ReadsD w u) (z.ReadsD w g)

structure Also {e : Bool} {s : x.spin c} (r : z.Receipt (x.epi e s)) : Prop where
  pg {a b} (p : Slate n c) (f : x.Edge a b) (m : p.Old p a b)
      (t : APost x e a b)
      (u : z.Actual e s (p.d a) (p.d a)) (g : z.Actual e s (p.d a) (p.d b)) :
    z.WrittenA f t → p.WritesOld f m → z.WritesA e s p t u g →
      r.Compatible p m (z.ReadsA e s u) (z.ReadsA e s g)

end Receipt
end Cache

abbrev pack (x : Atlas F B U V) (c) := J → Pack (chart x.p) c

abbrev slot (x : Atlas F B U V) (e : Bool) (p : x.pack c) : x.ways c :=
  .slot c (.id _) e p

def Cool (x : Atlas F B U V) (p : x.pack c) :=
  (∀ j i, (p j).spin i = 1) ∧ ∀ᶠ j in V.f, (p j).scale ≤ (x.z j).h₁

structure Welcome (x : Atlas F B U V) : Prop where
  ci : U.CI
  ready (i) : (x.old.actor i).Ready

structure Vault [Horizon] (z : Cache k n T) : Prop where
  ep (c e) (s : x.spin c) :
    ∃ r : z.Receipt (x.epi e s), r.Pays ∧ r.Also
  slot (c e) (p : x.pack c) :
    x.Cool p → ∃ r : z.Receipt (x.slot e p), r.Pays

end Atlas

open Place Display Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
variable [Horizon]

class VaultKit : Prop where
  honors {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T}
      (z : Cache k n T) : x.Welcome → Vault z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
