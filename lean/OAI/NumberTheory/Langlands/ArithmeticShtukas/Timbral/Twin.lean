module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-!
# Twin year

D and Actual side share an EP lens. This file sets up the common wires;
also names the two ways of clipping the ambient room.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}

variable (t : Timbral m) (s : g.Shop) (x : Host l y)

structure Twin where
  valid : t.Valid
  polished : m.Polished
  T : Supply.Tray
  d : (t.script x).Record
  n : x.2.J → (m.script S).Record
  z : x.1.a.Ends x.2.J
  JD : (t.costume s x).Jacket d T
  JA (j) : (m.costume polished s).Jacket (n j) T

abbrev Lens.armor (L : Lens) := L.A.armor

namespace Twin

variable {t s x}

abbrev D (_ : t.Twin s x) := (t.here x).armor
abbrev A (_ : t.Twin s x) := m.toPodium.armor
abbrev E (_ : t.Twin s x) := (epLens m x.2).armor

variable (r : t.Twin s x)

abbrev N := r.D.B.N
abbrev each (X : r.N) (j : x.2.J) : r.A.B.N :=
  (x.2.V.pass (fun _ => m.A) j).op X

abbrev gearD := (t.costume s x).gear r.d
abbrev gearA (j) := (m.costume r.polished s).gear (r.n j)

abbrev CD : Coat r.gearD := r.JD.coat
abbrev CA (j) : Coat (r.gearA j) := (r.JA j).coat

def spine : TFun B.N.op r.E.B.N :=
  letI := cabin_minusQ m x.2
  (t.Demb x.1.a x.2).op.seq ((epLens m x.2).A.armorInner.incl)

def R := (g.costumer.ambient r.T).moveAlong r.spine

variable (w : Height)

abbrev ink := t.ink r.valid s x w r.JD
abbrev adder := t.adder r.valid s x w r.JD
abbrev film := t.epFilm r.valid x.1.a x.2 r.z w

abbrev H := (r.E.socket w).H
abbrev eye : r.E.B.Eye (r.H w) := r.E.eye w

/-- Common ambient cell. Also the ambient object of the D clip after
specializing by `film`. -/
def Room (X : r.N) (h : PIT.Grade) : (r.H w).C :=
  (r.eye w).eval ((X : r.E.B.N) ⊗ₒ r.R.v h)

abbrev plateD (X : r.N) (h) := r.CD.plate (r.D.eye w) X h

abbrev plateA (X : r.N) (h) (j) := (r.CA j).plate (r.A.eye w) (r.each X j) h

def loD (X : r.N) (h) : Sb (r.Room w X h) :=
  (r.film w).wash _ (r.plateD w X h).q.lo

def hiD (X : r.N) (h) : Sb (r.Room w X h) :=
  (r.film w).wash _ (r.plateD w X h).q.hi

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
