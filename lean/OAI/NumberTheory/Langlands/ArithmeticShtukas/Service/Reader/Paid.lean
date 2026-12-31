module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Open
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Recorded
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.CoastLodge

/-!
# Paid vertical readings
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


namespace Service.Reader

structure Hired (R : Q.Reader v s Ang) (x y : s.Packet)
    (Ω : UFrame Ang) (a : Q.film.Tariff D) : Prop extends R.Open x y Ω where
  coast : CoastLodge g Q a

/-- Regularity including angular replay when the reader records it. -/
structure Paid (R : Q.Reader v s Ang) (x y : s.Packet)
    (Ω : UFrame Ang) (a : Q.film.Tariff D) : Prop extends R.Hired x y Ω a where
  pays : (R.bonus x y Ω a).Pays
  replays {r : v.Replay Ang} : R.Recorded x Ω r → (R.bonus x y Ω a).Replays Ω r

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
