module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition

/-!
# Angular replay shifts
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

variable {Ang : Type}

/-- Condition for an angular replay. -/
def Vice.CanReplay (Ω : UFrame Ang) (b : U.Branch V)
    (d : I → Multiplier) (d' : J → Multiplier) (ζ : J → Ang) : Prop :=
  (∀ i, Filter.Tendsto ζ (b.over i).f Ω.f) ∧ (∀ j, d' j = d (b.base j))

namespace EraStock

structure Replay (v : EraStock G) (Ang : Type) where
  move {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V)
    (d : I → Multiplier) (d' : J → Multiplier) (ζ : J → Ang) :
    Shift (v.years d) b (v.years d')

variable {v : EraStock G}

def Replay.Live (r : Replay v Ang) (Ω : UFrame Ang) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {d d' ζ},
    Vice.CanReplay Ω b d d' ζ →
    (r.move b d d' ζ).Ignited (v.coupon d) (v.coupon d') ∧
    ∀ {p : Spark g} {A}, p.Short → p.face ⊆ A →
      (r.move b d d' ζ).Goes (G.workPatch p A) (G.workPatch p A) A (fun _ => 1)

end EraStock

end OAI.NumberTheory.Langlands.ArithmeticShtukas
