module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Admission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.DeepOver.Spring
import all OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Deep coasts qualify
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

omit [Serre.Available] in
theorem deep_harbor : Harbor g Q := by
  intro s p A hp _ I J U V b y k z h
  exact h.goodStage Q.scope (X := fun _ => p.colors)
    (fun a _ => ⟨_, tendsto_const_nhds,
      (hp.short a).range.mono (Lists.half_le_log P.prop.one_lt)⟩) _

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
