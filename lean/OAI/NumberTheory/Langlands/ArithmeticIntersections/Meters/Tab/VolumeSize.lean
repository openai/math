module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Volume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tab.RadioSize

/-!
# Size of clip names
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

namespace Tab

variable (p : ℕ) [Fact p.Prime]

lemma station (k) : Tab 1 (Station p k) :=
  real.next.sum (((radio p _).onBits (hopper p)).prod (real.next.onBits plane))

lemma pen (L : Type) [Finite L] : Tab 1 (Pen p L) :=
  countable.sigma fun _ => countable.prod (station ..)

lemma scroll (L : Type) [Finite L] : Tab 2 (Scroll p L) :=
  (pen p L).set

lemma volume (X : ℕ → Type) [∀ s, Finite (X s)] : Tab 2 (Volume p X) :=
  many fun _ => scroll p _

lemma catalog (S : ChainShelf) : Tab 2 (Catalog S) :=
  many fun _ => many fun _ => ((volume ..).onBits real.next).onBits real.next

end Tab
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
