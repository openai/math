module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KernelPart

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

universe u

class SpectralSwitch : Prop where
  switch {W : Coh} [W.Coords] {ι : Type u} [Finite ι]
    {A Y : W.C.Ob} (bundle : W.Bundle A) (hd : 0 ≤ W.d A)
    (neutral : W.Neutral Y)
    {k : ι → W.G.Cut} (hp : KernelPart ⊥ (W.η.ob A).full k) {c : ℝ}
    (cost : ∀ S, W.Reg A (kerSet (W.η.ob A).full k S) ∧
      W.qdeg A (kerSet (W.η.ob A).full k S) ≤ c)
    {n : ℕ} {d : ι → Y.End}
    (comm : ∀ i j, Commute (d i) (d j)) (pow : ∀ i, d i ^ (2^n : ℕ) = 1) :
    ∃ f, W.Rational (A * Y) (A * Y) f ∧ W.pole (A * Y) (A * Y) f ≤ 2 * n * c * W.r Y ∧
      ∀ i ⦃x : W.G.Cut⦄, k i * (W.η.ob Y).full ≤ x →
        f.comap x = ((W.η.ob A).id * W.η.arr (d i).arr).comap x

end OAI.NumberTheory.BSD.RADCOM
