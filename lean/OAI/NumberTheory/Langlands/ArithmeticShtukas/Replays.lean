module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Bonus angular replay compatibility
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

open Vice
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {Ang : Type} {Ω : UFrame Ang}

omit [Serre.Available] in
lemma Vice.Projection.canReplay {b : U.Branch V} {ζ} (p : Projection Ω b ζ)
    (d : I → Multiplier) :
    CanReplay Ω b d (d ∘ b.base) ζ :=
  ⟨p.tendsto, fun _ => rfl⟩

def Bonus.Replays (B : Bonus D v) (Ω : UFrame Ang) (r : v.Replay Ang) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {ζ},
    Projection Ω b ζ →
    ∀ (d ν : I → Multiplier) {p : Spark g} {A} {i : G.Pad U} {n},
    p.Short → G.Works p A i → G.Works p A (i.roll b n) →
    (r.move b d (d ∘ b.base) ζ).Air (v.coupon d) (v.coupon (d ∘ b.base))
      g.dimensions p.face i.data n 1 →
    (D.emit (r.move b d (d ∘ b.base) ζ) p.face i.data n).pull
      (B.read (d ∘ b.base) (ν ∘ b.base) p A (i.roll b n)) = B.read d ν p A i

end OAI.NumberTheory.Langlands.ArithmeticShtukas
