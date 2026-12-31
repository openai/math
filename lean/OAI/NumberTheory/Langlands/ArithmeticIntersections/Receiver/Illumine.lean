module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver.Pulse
public import OAI.NumberTheory.Langlands.Prism.Adjusts

/-!
# Transporting locally adjusted slopes
-/

@[expose] public section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver

variable {I : Type} {S : I → Type} {L : Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice L] [Ranked L] [CutOK L]
    {X : Type} {G : I → Type}
    [Lattice X] [Ranked X] [BT X]
    [∀ i, Lattice (G i)] [∀ i, Ranked (G i)] [∀ i, BT (G i)]
    {o : X} {w : ∀ i, G i}

/-- Local-adjustment transfer in addition to generic-testing. -/
def Illumine (U : UFrame I) (H : ∀ i, Score L → Score (S i))
    (D : Degree L) (E : ∀ i, Degree (S i))
    (P : Prism L o) (V : ∀ i, Prism (S i) (w i)) (n : ℝ) : Prop :=
  ∀ z : Score L, z.Bounded →
    ∃ D', P.Adjusts D n (P.send z) D' ∧
      ∀ᶠ i in U.f, ∃ E', (V i).Adjusts (E i) n ((V i).send (H i z)) E' ∧ Beats (H i) D' E'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
