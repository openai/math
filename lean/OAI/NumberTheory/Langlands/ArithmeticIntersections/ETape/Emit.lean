module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Transporting emitter tapes (data)

Amplify on the left, extend along a strong map, take direct sums.
Matches the primal-side conventions (`TapeMap.{Tensor,Map}`).
Doesn't prescribe tape-source data at negative widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
open scoped Ac

variable {R U : Arith} {P : PrimePlaces R} {L : ℝ}
variable (t s : ETape P L) (A : R.Bundle) (m : Arith.Map R U) (Q : PrimePlaces U)

/-- Amplify by a neutral bundle factor of positive rank. -/
@[implicit_reducible]
def amplify : ETape P L where
  mult := A.rank * t.mult
  T w := A.tensor (t.T w)
  S B w := A.tensor (t.S B w)
  ev B w := A.obj ◁ₐ t.ev B w
  res B C w := A.obj ◁ₐ t.res B C w
  radT p u w := A.obj ◁ₐ t.radT p u w
  radS p B u w := A.obj ◁ₐ t.radS p B u w
  cross p B C w a b :=
    (tAssoc ..).hom ≫ₐ A.obj ◁ₐ t.cross p B C w a b ≫ₐ (tAssoc ..).inv

/-- Extend, assuming matched places. -/
@[implicit_reducible]
def map : ETape Q L where
  mult := t.mult
  T w := m.bundle (t.T w)
  S B w := m.bundle (t.S B w)
  ev B w := m.c.map (t.ev B w)
  res B C w := m.c.map (t.res B C w)
  radT p u w := m.c.map (t.radT p u w)
  radS p B u w := m.c.map (t.radS p B u w)
  cross p B C w a b :=
    m.reduceInv (P.place p) (Q.place p) a b _ ≫ₐ
    m.c.map (t.cross p B C w a b) ≫ₐ
    m.reduceHom (P.place p) (Q.place p) a b _

/-- Direct sum. -/
@[implicit_reducible]
def bip : ETape P L where
  mult := t.mult + s.mult
  T w := (t.T w).bip (s.T w)
  S B w := (t.S B w).bip (s.S B w)
  ev B w := bip.map (t.ev B w) (s.ev B w)
  res B C w := bip.map (t.res B C w) (s.res B C w)
  radT p u w := bip.map (t.radT p u w) (s.radT p u w)
  radS p B u w := bip.map (t.radS p B u w) (s.radS p B u w)
  cross p B C w a b :=
    ((P.reduce p a b).bipIso ..).hom ≫ₐ
    bip.map (t.cross p B C w a b) (s.cross p B C w a b) ≫ₐ
    ((P.reduce p a b).bipIso ..).inv

private lemma amp_map (X Y : R.Bundle) (f : Mor X.obj Y.obj) :
    (A.tensor X).map (A.tensor Y) (A.obj ◁ₐ f) = A.gen ◁ₐ X.map Y f := by
  rw [Arith.Bundle.map_tensor, Arith.Bundle.map_aid]

variable (p : Nat.Primes) (B C : Box L) (u w : ℝ)

lemma evG_amplify :
    (t.amplify A).evG B w = A.gen ◁ₐ t.evG B w :=
  amp_map A (t.S B w) (t.T w) (t.ev B w)

lemma evG_map :
    (t.map m Q).evG B w = m.g.map (t.evG B w) :=
  m.bundle_map (t.S B w) (t.T w) (t.ev B w)

lemma evG_bip :
    (t.bip s).evG B w = bip.map (t.evG B w) (s.evG B w) :=
  Arith.Bundle.map_bip_map (t.S B w) (s.S B w) (t.T w) (s.T w)
    (t.ev B w) (s.ev B w)

lemma resG_amplify :
    (t.amplify A).resG B C w = A.gen ◁ₐ t.resG B C w :=
  amp_map A (t.S C w) (t.S B w) (t.res B C w)

lemma resG_map :
    (t.map m Q).resG B C w = m.g.map (t.resG B C w) :=
  m.bundle_map (t.S C w) (t.S B w) (t.res B C w)

lemma resG_bip :
    (t.bip s).resG B C w = bip.map (t.resG B C w) (s.resG B C w) :=
  Arith.Bundle.map_bip_map (t.S C w) (s.S C w) (t.S B w) (s.S B w)
    (t.res B C w) (s.res B C w)

lemma radTG_amplify :
    (t.amplify A).radTG p u w = A.gen ◁ₐ t.radTG p u w :=
  amp_map A (t.T w) (t.T u) (t.radT p u w)

lemma radTG_map :
    (t.map m Q).radTG p u w = m.g.map (t.radTG p u w) :=
  m.bundle_map (t.T w) (t.T u) (t.radT p u w)

lemma radTG_bip :
    (t.bip s).radTG p u w = bip.map (t.radTG p u w) (s.radTG p u w) :=
  Arith.Bundle.map_bip_map (t.T w) (s.T w) (t.T u) (s.T u)
    (t.radT p u w) (s.radT p u w)

lemma radSG_amplify :
    (t.amplify A).radSG p B u w = A.gen ◁ₐ t.radSG p B u w :=
  amp_map A (t.S B w) (t.S B u) (t.radS p B u w)

lemma radSG_map :
    (t.map m Q).radSG p B u w = m.g.map (t.radSG p B u w) :=
  m.bundle_map (t.S B w) (t.S B u) (t.radS p B u w)

lemma radSG_bip :
    (t.bip s).radSG p B u w = bip.map (t.radSG p B u w) (s.radSG p B u w) :=
  Arith.Bundle.map_bip_map (t.S B w) (s.S B w) (t.S B u) (s.S B u)
    (t.radS p B u w) (s.radS p B u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
