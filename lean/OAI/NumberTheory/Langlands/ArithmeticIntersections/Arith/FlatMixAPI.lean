module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class FlatMixAPI : Prop where
  passage {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)} [U.CI]
      {R : ∀ i, J i → Arith} {T Tw : I → Arith} {S : Arith}
      {t : ∀ i, Map (T i) (Tw i)}
      (l : ∀ i, ALim (V i) (R i) (t i))
      (q : Passage U T S) [IsDense q.T] [Trimmed q.T]
      [∀ i j, Compatible (R i j)] :
    ∃ w, Nonempty (FlatMixing (fun i => (l i).pass) q w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
