module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.DewSampling
public import OAI.NumberTheory.Langlands.AbelArray

/-! Transfer interface from copies in neutrals to wire arrays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Separation
open scoped Ac NNRat

variable {I : Type} {c : Clock I} (s : Snow c)
  {R : Arith} [Full R] [LengthComplete R.N]
  (J : Ribbon R.B)

abbrev port (H : R.Spectator) (a : ℚ≥0) :=
  H.obj.tensor (glass c s.i J a)

structure Cable (E : R.N) where
  H : R.Spectator
  feed {a n} : s.Slot a n →
    RankHom (Sb (copies (Words s.L n) E)) (port s J H a).Cut
  mass a : (port s J H a).rank = 1
  lit {a n} (t : s.Slot a n) x : (port s J H a).Clear (feed t x)
  works {q : Nozzle c} {n k} (w : s.Socket q n k) :
    ∃ e : IsoA ((glass c s.i J q.a).gen ⊗ₒ (glass c s.i J q.b).gen)
        (glass c s.i J (q.a+q.b)).gen,
      e.hom = tap s.i J q ∧
      (∀ x, (H.obj.gen ◁ₐ e.hom).push (R.wireSys.rkCyl12 _ (feed w.left x)) =
        feed w.result (w.target.onCut
          (x.tile ((wordsAdd s.L n k).trans (Equiv.prodComm ..))))) ∧
      ∀ y, (H.obj.gen ◁ₐ e.hom).push (R.wireSys.rkCyl13 _ (feed w.right y)) =
        feed w.result (w.target.onCut (y.tile (wordsAdd s.L n k)))

def HasCable : Prop :=
  ∀ {I : Type} {c : Clock I} (s : Snow c)
    {R : Arith} [Full R] [LengthComplete R.N] {J : Ribbon R.B}, J.Valid →
    ∀ E : R.N, 0 < len R.N E → Nonempty (Cable s J E)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
