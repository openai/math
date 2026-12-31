module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.VariableStock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aligned

/-!
# Width-aligned moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}

variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}

open Vice

def Service.Reader.InStep (Q : WideService g.setup L P)
    (v : Variable L G.script Multiplier)
    (R : Q.service.Reader (v.stock G) s Ang) (x : s.Packet) (Ω : UFrame Ang) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {B : Book s Ang P J} {b : U.Branch V} {d e w W},
    B.Time x Ω b d w → B.Time x Ω b e W → d ≤ e →
    (v.pair d e).Aligned (Q.reel.pair (wide w) (wide W))
      (R.move B b d w) (R.move B b e W)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
