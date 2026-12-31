module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reader
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast

/-!
# Terrains of a vertical reading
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


abbrev Service.pages (Q : Service g.setup L P) (y : s.Packet) (p : Spark g)
    (B : Book s Ang P J) :=
  fun j => g.coast Q.scope y (B.k j) (B.z j) p.colors

end OAI.NumberTheory.Langlands.ArithmeticShtukas
