module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Tight

/-!
# Era stage for wedge comparison

Unpaid "D year" era stage syntax. Records on a Rise have a bare
station for each policy; all have one common graph of generators.
We have recore arrows for slot change-of-cabin. And at each EP we
have an arrow to actual years on the burst frame.

This describes the low-level seam with the chronology leading *into*
the D incarnation. See `Winter`. Movements *within* the incarnation
will need more data as well as compatibility with the two arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps

/-- Station uniform in readings. -/
structure Pod {I : Type} (x : Rise l y I) (f : Face) where
  G : Graph
  v (α : x.Reads) : Lab.Venue (orth f)
  gen (α) : G.Rep (v α).C.Obj

abbrev Pod.pic {x : Rise l y I} {f} (d : Pod x f) (α : x.Reads) : Wedge.Picture d.G where
  C := (d.v α).C
  gen := d.gen α

abbrev film (hp : m.Polished) (s : g.Shop) (l : S.Scope p) :=
  (m.plate hp s l).film

abbrev depot (B : Backdrop) :=
  bareDepot B.N.op .direct

end Tyrol

namespace Alps.Rise

variable (x : Rise l y I)

/-- Actual window is used at raw widths. -/
abbrev raw (i : I) : ℝ := (x.isle i).W

abbrev years (hp : m.Polished) (s : g.Shop) :=
  (Tyrol.film hp s l).years x.raw

abbrev burstYears (hp : m.Polished) (s : g.Shop) :=
  (x.years hp s).pull (Sigma.fst : x.Rows → I)

abbrev theater (hp : m.Polished) (s : g.Shop)
    (U : UFrame I) (f : Face) (n : x.Pages m) :=
  (x.burstYears hp s).venue (x.burst U) .direct f n

abbrev echo (hp : m.Polished) (s : g.Shop) (U : UFrame I) (f : Face)
    (n : ((m.script S).theme I).Records) :
    ((x.years hp s).venue U .direct f n).C ⟶
      (x.theater hp s U f (n.pull Sigma.fst)).C :=
  (Tyrol.depot B).echo (x.years hp s) (x.cabin.fstBurst U) f n

end Alps.Rise

namespace Tyrol

open Alps

structure Model (t : Timbral m) (hp : m.Polished) (s : g.Shop)
    (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  pod {I : Type} (U : UFrame I) (x : Rise l y I) (f : Face) (r : x.Forms t) : Pod x f
  /-- EP specialization arrow. -/
  epic {I : Type} (U : UFrame I) (x : Rise l y I) (f) (r : x.Forms t)
    (e : Bool) (σ : x.Orbit) (n : x.Pages m) :
    ((pod U x f r).v (x.ep e σ)).C ⟶ (x.theater hp s U f n).C
  /-- Change of cabin on individual records. -/
  pigment (z : Island l y) {k c : Cabin} (ρ : k.Reindex c)
    (r : (t.script (z.v,c)).Record) : (t.script (z.v,k)).Record
  recore {I : Type} (U : UFrame I) (x : Rise l y I) (f)
    {k : Cabin} (ρ : k.Reindex x.cabin)
    (r : x.Forms t) (r' : (x.recore k).Forms t)
    (α : x.Reads) (β : (x.recore k).Reads) :
    ((pod U x f r).v α).C ⟶ ((pod U (x.recore k) f r').v β).C

abbrev Model.paint (M : Model t hp s l y) (x : Rise l y I) {k : Cabin}
    (ρ : k.Reindex x.cabin) (r : x.Forms t) : (x.recore k).Forms t :=
  fun i => M.pigment (x.isle i) ρ (r i)

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
