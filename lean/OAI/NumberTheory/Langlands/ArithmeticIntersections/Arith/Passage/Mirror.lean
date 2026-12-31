module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

variable {I : Type} {U : UFrame I} {R R' : I → Arith} {S S' : Arith}

/-- Compatibility of two passages through reversal.

Direction convention: `r` reverses from primed to unprimed sources; `s` reverses
from unprimed to primed target.

For each bridge of `p`, and identification of its inputs with the reversals
of given inputs, we specify a bridge of `q` carrying these inputs to the
reversed output. This respects (on the nose, via the canonical isomorphisms)
transport of arrows, tensor operations, and the partial operation passing cuts.

This describes *both* directions up to isomorphism. Indeed UI is invariant
under reversal; so to match with any given `q`-bridge on given inputs, take
a `p`-bridge on their reversals; apply `mate`, then compare (`Bridge.comp`),
uniquely identifying the reversal of its output with the given output. -/
structure Mirror (p : Passage U R S) (q : Passage U R' S')
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S S') where
  mate {A B} (b : Bridge p A B)
    (A' : ∀ i, (R' i).Bundle) (e : ∀ i, IsoA (A i).obj ((r i).bundle (A' i)).obj) :
    Bridge q A' (s.bundle B)
  mor {A B C D} (b : Bridge p A B) (c : Bridge p C D)
      {A' C'} (e) (f) (u : ∀ i, Mor (A' i).obj (C' i).obj) :
    (mate b A' e).mor (mate c C' f) u =
      s.map D B (c.mor b fun i =>
        (f i).hom ≫ₐ (r i).map (A' i) (C' i) (u i) ≫ₐ (e i).inv)
  unit : mate p.unit (fun i => (R' i).unit) (fun i => (r i).unitBundle) =
    q.unit.via s.unitBundle
  tensor {A B C D} (b : Bridge p A B) (c : Bridge p C D)
      {A' C'} (e) (f) :
    ((mate b A' e).tensor (mate c C' f)).via (s.mulBundle B D) =
      mate (b.tensor c) (fun i => (A' i).tensor (C' i)) (fun i =>
        ((e i).tensor (f i)).trans ((r i).mulBundle (A' i) (C' i)))
  cut {A B} (b : Bridge p A B) {A'} (e) (X : ∀ i, (A' i).Cut) (Y : B.Cut) :
    (mate b A' e).Cut X (s.cut Y) ↔
      b.Cut (fun i =>
        ((A i).map ((r i).bundle (A' i)) (e i).hom).pull ((r i).cut (X i))) Y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage
