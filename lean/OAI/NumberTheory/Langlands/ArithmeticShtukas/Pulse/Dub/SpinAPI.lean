module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum

/-!
# Deck family with all static conclusions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


@[instance_reducible]
def record (B : Base) (s : Mixed.Spindle B.R) (E : GField) (w : ℝ) : Deck B E :=
  ⟨w,s.X w,s.slot w E⟩

structure Spun (B : Base) (s : Mixed.Spindle B.R) (E : GField) : Prop where
  spectrum : IsSpectrum (ramPrimes E) (frobLaw E)
  deck (w : ℝ) (ok : 1 ≤ w) : (record B s E w).Sound
  shift_fee (f : Profile E.G) (a : TimeGroup E.G) :
    fee (f.left a) = exp a.1.toAdd * fee f

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
