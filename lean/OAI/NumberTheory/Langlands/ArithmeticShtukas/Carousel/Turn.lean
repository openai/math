module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track

/-!
# The diagonal return criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

class TurnLaw : Prop where
  turn {B : SealBase} {o p : Seal B} {d : Enh o.S p.S} :
    o.Spec .direct → p.Spec .full →
    (∀ i, (o.price i).Display (p.price i) d.h) →
    Nonempty (d.comp o.gen ≅ p.gen) →
    Nonempty B.I →
    (∀ i j, ∃ k, (p.price i).Close (p.price j) k) → Return o p d

theorem upgrade [TurnLaw] {B : SealBase} {o p : Seal B} {d : Enh o.S p.S}
    (pin : Track p .full) (spec : o.Spec .direct)
    (display : ∀ i, (o.price i).Display (p.price i) d.h)
    (compare : Nonempty (d.comp o.gen ≅ p.gen))
    (inh : Nonempty B.I)
    (close : ∀ i j, ∃ k, (p.price i).Close (p.price j) k) :
    Upgrade o p d :=
  ⟨pin,spec,display,compare,TurnLaw.turn spec pin.spec display compare inh close⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
