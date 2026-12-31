module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Gentle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-!
# The D studio

Arithmetic header for D Era mechanics. Given years with their
annuli and a constant cabin, we have D records and Actual EP records
after bursting. Require a unary palette, sound records with canonical trays exactly (not
ae), and island legitimacy through frozen epochs.

Records are purely the era-geometry story. They neither determine
nor depend on which horizontal meter (EP or padded slot) is used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

namespace Rise

variable (x : Rise l y I) (m : Actual B p)

/-- Actual EP records on burst era. -/
abbrev Pages := ((m.script S).theme x.Rows).Records

abbrev book (e : Bool) : ((m.script S).theme x.Rows).Patch :=
  fun i => m.ask (x.yaw e i)

structure PageOK (e : Bool) (d : Deck U) (n : x.Pages m) : Prop where
  ok : (x.book m e).OK (x.deck d) n
  tray (i) : n.tray i = (x.deck d).tray i
  sound (i) : (n i).Sound

variable {m} (t : Timbral m)

/-- D records. -/
abbrev Forms := (t.theme x.host).Records

abbrev patch := t.patch x.host

/-- Arithmetic credentials. -/
structure Status (f : Face) (d : Deck U) (r : x.Forms t) : Prop extends x.Area f d where
  ok : (x.patch t).OK d r
  tray (i) : r.tray i = d.tray i
  sound (i) : (r i).Sound

variable {x t} {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}

lemma Status.tray_ep (h : x.Status t f d r) (k : x.PageOK m e d n)
    (i : x.Rows) : n.tray i = r.tray i.1 := by
  rw [k.tray,h.tray,h.toArea.tray i]


end Rise

variable {m : Actual B p}

/-- Year mist policy. Abstracting over it lets us use EP mechanics in a
larger maneuver without knowing the precise error terms in the comparison. -/
structure Mist (l : S.Scope p) (y : ℕ → S.QuakeShape) (t : Timbral m) where
  spray (f : Face) (z : Island l y) (c : Cabin) (e : Bool) :
    (t.script (z.v,c)).Record →
    (c.J → (m.script S).Record) → Spray

namespace Rise
variable (x : Rise l y I) {t : Timbral m}

def mist (μ : Mist l y t) (f : Face) (r : x.Forms t) (e : Bool) (n : x.Pages m)
    (i : I) : Spray :=
  μ.spray f (x.isle i) x.cabin e (r i) (fun j => n ⟨i,j⟩)

/-- Paid EP, additionally relying on wage epoch eligibility (not part of this header). -/
structure Clear (μ : Mist l y t) (f : Face) (d : Deck U)
    (r : x.Forms t) (H : I → ℝ) (e : Bool) (n : x.Pages m)
    : Prop extends x.PageOK m e d n where
  gentle : Gentle U (x.mist μ f r e n) H

/-- Wide pose addendum. -/
structure Tall (μ : Mist l y t) (f : Face) (d : Deck U)
    (r : x.Forms t) (H : I → ℝ) : Prop where
  high : x.base.High U d H
  pages (e : Bool) : ∃ n, x.Clear μ f d r H e n

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
