module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Pages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Path
public import OAI.NumberTheory.Langlands.Staging
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Vertical readings as bonuses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Vice Rush
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {x y : s.Packet} {Ω : UFrame Ang} {Q : Service g.setup L P}


namespace Service

/-- Closing shift from a vertical station. -/
abbrev Reader.close (R : Q.Reader v s Ang) (B : Book s Ang P J)
    (b : U.Branch V) (d : I → Multiplier) (W : J → Multiplier) :
    Shift (v.years d) (staged b) (Q.film.finalYears (wide W)) :=
  R.move (B.pull Sigma.fst) (staged b) d (W ∘ Sigma.fst)

/-- Closing shift using the canonical trajectory. -/
abbrev Reader.finalMove (R : Q.Reader v s Ang) (x : s.Packet)
    (U : UFrame I) (Ω : UFrame Ang) (d ν : I → Multiplier) :=
  R.close (logbook ν) (path P x U Ω ν) d (width d ν)

abbrev logPages (Q : Service g.setup L P) (Ang : Type) (y : s.Packet)
    (p : Spark g) (ν : I → Multiplier) :=
  Q.pages y p (logbook (Ang := Ang) ν)

/-- Vertical bonus by collecting at the end of a canonical trajectory. -/
def Reader.bonus (R : Q.Reader v s Ang) (x y : s.Packet) (Ω : UFrame Ang)
    (a : Q.film.Tariff D) : Bonus D v where
  read d ν p A i :=
    a.collect p.face A (Q.logPages Ang y p ν) (wide (width d ν))
      (R.finalMove x _ Ω d ν) i

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
