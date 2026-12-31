module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
# Terminal reading shift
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


abbrev Vice.wide (W : J → Multiplier) : J → ℝ := fun j => (W j).val

namespace Service

/-- Reading shift from any vertical station. -/
structure Reader (Q : Service g.setup L P) (v : EraStock G)
    (s : Stage g.d.N) (Ang : Type) where
  move {I J : Type} {U : UFrame I} {V : UFrame J}
    (B : Book s Ang P J) (b : U.Branch V)
    (d : I → Multiplier) (W : J → Multiplier) :
    Shift (v.years d) b (Q.film.years (wide W))

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
