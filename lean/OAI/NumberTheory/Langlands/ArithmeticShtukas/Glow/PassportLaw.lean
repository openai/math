module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Liberty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Van
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus

/-!
# Year-station passport

From a sparking test with masked surcharge insurance.
Inputs at a *single* firm year placement, including

* certificate (doesn't see actual staff or Jubilee);
* moon, static strip, Y job;
* two X jobs (via actual layouts), with driven placements
  paid on the same static strip;
* second placement enrolled, at static margin.

The bourse has a prescribed formula from Jubilee data.
Everything is settled at one aperture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Mandate Peak PIT Supply Emission Rees

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}
  {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {U : UFrame I} {m : T.Records} {lamp : x.Wide}

variable [Serre.Available.{0}]

structure Visit (r : Van (x := x) U m lamp P) (j : Jubilee P) where
  job : Job (x.machine m)
  static : (r.cab.pod j.H true j.Y job j.L.hy).edict.Packet
  right : Stamp (x.machine m)
  sat : Grain (x.machine m).N
  bar : ℚ
  i : Window bar
  g : ℕ
  w : ℝ

namespace Visit
variable {r : Van (x := x) U m lamp P} {j : Jubilee P}
variable (v : Visit r j) (b : Pass x) (z : Job (x.machine m))

@[instance_reducible]
def d : Day j.H.table.forecourt.form x where
  U := U
  m := m
  F := P.X
  Q := j.H.counter false j.X
  H := j.L.hx
  lamp := lamp
  dep := (r.cab.till j.H false j.X).deposit
  y := r.cab.pod j.H true j.Y v.job j.L.hy
  static := v.static
  right := v.right
  sat := v.sat

abbrev staff : Staff (x.machine m) := ⟨.year b.years m,v.job,z⟩

abbrev arrow := v.d.arrow b (Worth.Mask S)

abbrev margin := (j.L.C + 1) * v.bar

structure Invited (u : v.arrow b) : Prop where
  ready : v.d.Ready b
  paid : v.d.Paid b (j.bourse r.cab (v.staff b z)) v.margin v.i u
  motor : v.d.ignition b j.Ω v.g v.w u

structure Backed : Prop where
  valid : (v.staff b z).Valid U
  wide : Margin v.d.y v.margin v.d.satellite
  yaw : v.d.satellite.yaw = 0
  enrolled : ∃ n m, (v.d.kiosk b).Enrolled (j.duo r.cab (v.staff b z)) n m
    (j.bourse r.cab (v.staff b z))

abbrev detects (u : v.arrow b) := v.d.detects b j.Ω v.g v.w u

end Visit

class PassportLaw : Prop where
  detect
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
    {U : UFrame I} {m : T.Records} {lamp : x.Wide}
    [Serre.Available.{0}]
    {r : Van (x := x) U m lamp P} {j : Jubilee P}
    (v : Visit r j)
    {c g} (pay : r.cab.Prelude c g) (valid : j.Valid c g)
    {s} (claim : Certificate j.H j.L j.Ω j.X s)
    {b b' : Pass x} (spare : b.Spare b' U) {z z' u u'}
    (left : v.Invited b z u) (right : v.Invited b' z' u')
    (bank : v.Backed b' z') :
    v.detects b u s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
