module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Carrier.Array
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Load

/-!
# Icarus: annual inputs for the bronze comparison

We fix three kinds of station (= actors, views and records over many years):

* B: the old epoch (arbitrary shop story);
* A(e): the two actual endpoint stations;
* D(c): in the D chamber with cabin `c`.

A and D live over the **same stage years**, branching from B. For the epic triangle
A gets repeated over each cabin. We specify here just the annual junctions and
passive comparisons needed between B and the whole family of As and Ds, before
that repeat. Station activation and validity assumptions for the outer theorem
are not included here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Geometry, old station and actual endpoint itineraries' station records. -/
structure Atlas (F : Type) [Field F] [NumberField F] (B : Backdrop) [QLinear B.N]
    (U : UFrame I) (V : UFrame J) where
  S : FieldSetup F
  g : Foundry B S
  s : g.Shop
  p : Nat.Primes
  m : Actual B p
  polished : m.Polished
  t : Timbral m
  valid : t.Valid
  l : S.Scope p
  y : ℕ → S.QuakeShape
  z : J → Island l y
  b : U.Branch V
  story : Theme I
  old : Ketch.Deck g.costumer story U
  pages (e : Bool) : ((m.script S).theme J).Records

namespace Atlas

variable (x : Atlas F B U V)

abbrev rise (c : Cabin) : Alps.Rise x.l x.y J := ⟨x.z, c⟩
abbrev host (c : Cabin) := (x.rise c).host
abbrev weight (j : J) := Cloud.normalize (x.z j).W
abbrev endTheme := (x.m.script x.S).theme J

def finish (e : Bool) : Ketch.Deck x.g.costumer x.endTheme V where
  actor _ := x.m.costume x.polished x.s
  view := x.weight
  recs := x.pages e

abbrev Voyages := (e : Bool) → Ketch.Helix x.old x.b (x.finish e)

abbrev Fleet := (c : Cabin) → (x.rise c).Forms x.t

def ship (n : x.Fleet) (c : Cabin) :
    Ketch.Deck x.g.costumer (x.t.theme (x.host c)) V where
  actor := x.t.castYear x.s (x.host c)
  view := x.weight
  recs := n c

abbrev band (j : J) := (x.z j).v.a
abbrev mark (e : Bool) (j : J) : RX.Mark x.p :=
  ⟨x.band j,(x.z j).z e,x.weight j,(x.z j).h₁⟩
abbrev Arms (c : Cabin) := (j : J) → Arm x.t.slots (x.band j) c.V

abbrev glass (e : Bool) {c : Cabin} (a : x.Arms c) (j : J) :=
  RX.glass x.t (x.mark e j) c (a j)

abbrev passive (c : Cabin) := x.t.reelSys (x.host c)
abbrev tailor (c : Cabin) (j) := (x.t.issuer (x.host c j)).tailor
abbrev actor (c : Cabin) := x.t.castYear x.s (x.host c)
abbrev active (c : Cabin) (j) := tags (x.actor c j) (x.weight j)

abbrev wash (e : Bool) {c : Cabin} (a : x.Arms c) (j) :
    (x.active c j).Spec (x.glass e a j) :=
  RX.wash x.valid (x.mark e j) c (a j)
abbrev steam (e : Bool) {c : Cabin} (a : x.Arms c) (j) :
    ((x.finish e).sys j).Emb (x.glass e a j) :=
  RX.steam x.valid (x.mark e j) c (a j)

/-- Passive Recovery as well as the bank of raw active lifts.
No algebraic laws needed for the latter. -/
structure Store (i : I) where
  W : WireSys B.N
  r : (B.script x.S W).Record
  sticker : W.op.Spec (x.old.sys i)
  κ (c : Cabin) : W.Junction (x.passive c)
  lift {X} (u : (x.old.sys i).pred X) (c : Cabin) (j : J) : (x.active c j).pred X

variable {x} {i : I}

def green (x : Atlas F B U V) (i : I) (e : Bool) {c : Cabin} (a : x.Arms c) : Prop :=
  ∀ᶠ j in (x.b.over i).f, (x.mark e j).Allows (a j)

abbrev Wake (x : Atlas F B U V) (i : I) (e : Bool) {c : Cabin} (a : x.Arms c) :=
  (x.old.sys i).Junction (x.glass e a)

structure Tracks (k : x.Voyages) (s : x.Store i) {e : Bool} {c : Cabin} {a : x.Arms c}
    (θ : x.Wake i e a) : Prop where
  valid : θ.Valid (x.b.over i)
  lifted {X} (u : (x.old.sys i).pred X) :
    θ.rel u (fun j => (x.wash e a j).sp (s.lift u c j))
  milk {X} {u : s.W.op.pred X} {v} :
    (s.κ c).op.rel u v →
    θ.rel (s.sticker.sp u) (fun j =>
      (x.wash e a j).sp (((x.tailor c j).special (x.weight j)).sp (v j)))
  follow {X} {u : (x.old.sys i).pred X} {v} :
    (∀ j, RX.Endpoint (a j)) → ((k e).twist i).rel u v →
    θ.rel u (fun j => (x.steam e a j).spec.sp (v j))

structure Open (k : x.Voyages) (n : x.Fleet) (s : x.Store i) : Prop where
  tray : s.r.tray = x.old.tray i
  imprint : Imprint (x := x.old.actor i) (x.old.view i) (x.old.recs i) s.r s.sticker
  valid (c : Cabin) : (s.κ c).Valid (x.b.over i)
  plays (c : Cabin) :
    (Tender.reel x.S (s.κ c)).On s.r.tray.sigils s.r.plan (n c).plan
  safe {X} (u : (x.old.sys i).pred X) :
    Carrier.safe (x.old.actor i) (x.old.view i) u → ∀ c j,
    Carrier.safe (x.actor c j) (x.weight j) (s.lift u c j)
  rebase {X : B.N} (u : (x.old.sys i).pred X.op) {c d : Cabin}
      (r : d.V.Reindex c.V) (j) :
    ((x.t.slide (x.band j)).incl r).sub (X := x.t.Demb (x.band j) c X)
      (RX.unwind (x.t.here (x.host c j)) (x.weight j) (s.lift u c j)) =
      RX.unwind (x.t.here (x.host d j)) (x.weight j) (s.lift u d j)
  tracks (e) {c : Cabin} (a : x.Arms c) :
    x.green i e a → ∃ θ : x.Wake i e a, Tracks k s θ

/-- The low incoming-readiness condition. -/
def Cargo (k : x.Voyages) (n : x.Fleet) : Prop :=
  ∀ᶠ i in U.f, ∃ s : x.Store i, Open k n s

end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
