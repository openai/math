module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Live

/-!
# Recording an angular replay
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


def Service.Reader.Recorded (R : Q.Reader v s Ang) (x : s.Packet)
    (Ω : UFrame Ang) (r : v.Replay Ang) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {ζ},
    Projection Ω b ζ → ∀ d, R.Loops x Ω ζ (r.move b d (d ∘ b.base) ζ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
