module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Tubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Sheet

/-!
# Compact specialization of a Sky

For a split central equation, we can specialize to middle
cohomology of one sheet:

* compatible in dyadic cohomology with Galois;
* invariant by inertia;
* limiting flag goes into the Hodge filtration;
* computed by restriction to the sheet at nearby fibers.

The Tate shift is already part of both representations:
weight d = 2n on the anti part of a nearby fiber becomes weight 0.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open BSD.Common.TruncPath BSD.Plate BSD.Plate.Sing BSD.Ad.Door

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one} (S : Sky F t a)
    {b : BaseLeaf (2*n) L.K} {h : F.Splits b} {R : ℝ}
    (f : h.Flask R)

/-- Tube restriction criterion for a compact specialization. -/
@[expose]
def Sky.ValidSpec (j : Spill S.seed (U.center (b.bc L.K.val.toRingHom).g)) : Prop :=
  ∀ {τ : ℂ}, t.floor < τ.im →
  ∀ {z : L.U} {p : Arc t.base z}, t.mark τ = ⟨z, p⟩ →
  ∀ v,
    bRes (f.tube.domain z) ℂ
      (Sing.inflateN ((U b.g).pt L.σ) ℂ _ (spill j.sp v)).val =
    bPull (f.u z).continuous ℂ ((S.basis ℂ p).eval v)

/-- Existence of a compact specialization map, satisfying the arithmetic
and filtration conditions of `Spill`, with tube restriction. -/
theorem Sky.bubble : ∃ j, S.ValidSpec f j := by
  exact Bubble.Chord.if_upper S f (Bubble.Chord.upper S f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
