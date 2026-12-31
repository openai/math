module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.StampFolio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Zip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.DayPair

/-!
# Permanent pencil of a Seat

This is used when handing off from years to slots at pins.
The profile lives even as parties to the joint dock change, so
we guard this with a `Paso` on an `Arch`: a pair of loops, zipped,
and valid even for larger faces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission Galley Probe

variable {K : Ac.{0}} [Tensor K] {S : Store} {r : S.Routes}
    [Serre.Available.{0}]
    {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
    {u : Arc e g} {s : ℕ → ℕ} {d : ℕ} {x : Panel}

/-- First the probe ray through the station slot, then the
remaining grid. -/
abbrev Panel.day (x : Panel) (s : ℕ → ℕ) (d : ℕ) :=
  (x.solo d).pair x.F s

abbrev Panel.deg (x : Panel) (s : ℕ → ℕ) (d : ℕ) := (x.day s d).degree

namespace Arc

structure Arch (u : Arc e g) (s : ℕ → ℕ) (d : ℕ) (x : Panel) where
  left : Looper a.port a.recd (x.day s d)
  right : Looper o.port o.recd (x.day s d)
  stamp : u.Post x.F
  zip : left.Zip right u.flight.helm

namespace Arch
variable (ax : u.Arch s d x)

abbrev leftCup := ax.left.cup x.F
abbrev rightCup := ax.right.cup x.F
abbrev leftA := ax.leftCup.aperture
abbrev rightA := ax.rightCup.aperture

/-- The era antenna assembled from this arch; zipped reels
can also be used on other docks independently (`ax.zip.antenna`). -/
abbrev antenna : Antenna u.flight ax.leftA ax.rightA :=
  ax.zip.antenna x.F ax.stamp

/-- The standard lamp leg: the large dock and the squeeze. -/
abbrev leg [DG.Db.Law] (w : u.Crew x.F) :=
  ax.antenna.leg w.top (squeeze r)

structure Paso : Prop where
  seat : e.Seat s d x
  left : ax.left.Spans x.F
  right : ax.right.Spans x.F
  echo : ax.left.Echo ax.right u.flight.helm.scope
  left_big {F : Face} : x.F ⊆ F → a.Good s F → ax.left.Spans F
  right_big {F : Face} : x.F ⊆ F → o.Good s F → ax.right.Spans F

end Arch
end Arc
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
