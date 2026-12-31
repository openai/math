module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainAPI

/-!
# Native earnings on source and epic repeat

A maze's financed epic years earn also with the chief's native sales.
When sourced from a steady Actual year, they therefore earn using
the repetition of that same year's sales (the radiation can still differ).
This gives the inputs to a wage refrain invocation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Mitten Lander Custodian Epic Mirror Teller Wall Cabinet

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {z : Island l y}


namespace Alps.Maze
open Rise

variable {ma : Maze t w z L Q}

namespace Floor

variable (k : Floor z U) (w : m.Warranty s l Flt)

abbrev pre (e : Bool) (n : k.x.Disk m) (flap : I → Option Tray) :
    Shooting w.tape U y where
  d := k.deck
  m := n
  T _ := z.T e
  W := z.W
  e := k.H
  flap := flap

end Floor

/-- A fixed Actual episode source including arbitrary flap and radiation. -/
structure Carol (ma : Maze t w z L Q) (k : Floor z U) where
  e : Bool
  n : k.x.Disk m
  flap : I → Option Tray
  lit : (k.pre w e n flap).run.Lit
  rad : Radiation (k.pre w e n flap).run n

namespace Carol

variable {k : Floor z U} (c : Carol ma k)

abbrev pre := k.pre w c.e c.n c.flap


abbrev period := c.pre.period Flt f L (z.T c.e) c.lit
abbrev till := cashier c.period ma.price c.rad
abbrev leaf := k.x.leafPage c.n
abbrev visit := k.visit w c.e c.leaf

abbrev preEarnings := ma.chief.NativeEarnings c.e c.pre f
abbrev visitEarnings := ma.chief.NativeEarnings c.e c.visit f

abbrev leafPeriod (u : c.visit.run.Lit) := c.visit.period Flt f L (z.T c.e) u
abbrev leafTill (u : c.visit.run.Lit) := ma.epTill k c.e c.leaf u

structure Loud : Prop where
  rad : c.pre.run.Ground → Radiant c.rad
  back (i) : (c.pre.back i).tray = k.deck.tray i
  tight : (k.x.side m c.e).Tight k.deck c.n

variable {c : Carol ma k} {v : t.Valid}

namespace Loud

variable (h : Loud c)
variable (fin : ma.Finance v) (a : k.x.Snow f k.deck) (b : High k)

include h a in
lemma page : k.x.PageOK m c.e k.deck c.leaf := a.leaf h.tight

include h fin a b

lemma earned : c.preEarnings := by
  have pos : 0 < z.W := zero_lt_one.trans_le fin.span
  refine fin.agrees.localYear rfl ?_ fin.span a.covers fin.slots h.tight.tray
  refine ⟨a.under,h.tight.ok,?_,pos,
    fun i => (congrArg (·.val) (Cloud.normalize_pos pos)).ge.trans (b.tall i),b.deep,h.back⟩
  exact (a.permit.atCard _ (a.valid.first_mem a.nonempty)).mono fun _ j => j.season c.e

lemma visit : c.visitEarnings := by
  have d := a.burst
  have w' := h.page a
  have pos : 0 < z.W := zero_lt_one.trans_le fin.span
  refine fin.agrees.localYear rfl ?_ fin.span d.covers fin.slots w'.tray
  refine ⟨d.under,w'.ok,?_,pos,
    fun i => (congrArg (·.val) (Cloud.normalize_pos pos)).ge.trans (b.tall i.1),
    b.deep.comp (k.cabin.fstBurst U).tendsto,fun i => rfl⟩
  exact (d.permit.atCard _ (d.valid.first_mem d.nonempty)).mono fun _ j => j.season c.e

end Loud

namespace Earns

variable (h : Loud c)
variable (hk : ma.Key) (e₀ : c.preEarnings) (e : c.visitEarnings)

include h hk e₀ in
lemma native : c.pre.run.Registered c.till (fun _ => S.clock.totalDim) :=
  e₀.operating.registered hk.healthy hk.tiler (hk.ends c.e) (h.rad e₀.operating.ground)

include hk e in
lemma visit : c.visit.run.Registered (c.leafTill e.lit) (fun _ => S.clock.totalDim) :=
  e.operating.registered hk.healthy hk.tiler (hk.ends c.e) (k.epRadiant w _)

end Earns


/-- Each native-source passbook repeats into the visit's, via Refrain. -/
def Echoes (c : Carol ma k) : Prop :=
  c.Loud → ma.Key → c.preEarnings →
    ∀ e : c.visitEarnings, 0 < z.W →
      c.till.deposit.Refrain (k.cabin.fstBurst U) (c.leafTill e.lit).deposit

end Carol

/-- Echo criterion needed for this maze. -/
def Follows (ma : Maze t w z L Q) : Prop :=
  ∀ {I : Type} {U : UFrame I} {k : Floor z U} (c : Carol ma k), c.Echoes

end Alps.Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open Alps LatticeModifications Place Supply Cabin Mitten Lander Custodian Epic Mirror Teller Wall Cabinet

/-- Refrain invocation kit on all mazes. -/
class EchoLaw : Prop where
  follows [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {B : Backdrop} [QLinear B.N] {g : Foundry B S}
    {m : Actual B p} {t : Timbral m} {s : g.Shop}
    {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}
    {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
    {R : Roster} {K : Wall.Shape R} {f : Face} {Q : Counter K f}
    {z : Island l y} (ma : Maze t w z L Q) :
    ma.Follows

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
