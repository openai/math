module

public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs

/-!
# Emitter tape laws

As in `Tape.Laws` but in the opposite orientation, at **all** primes, with two
strengthenings:

* saturated inclusions;
* saturated evaluation above the mass of an individual box, implying primal fullness.

Further properties of `toric:tape` (maximal generic rank, upper depth, affineness,
compatibilities) are to be proved using primal tape theory.

For validity of the prime places themselves see `ETape.Valid`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Price bound with a specified constant (`toric:scalarbound`). -/
def Cheap (t : ETape P L) (C : ℝ) : Prop :=
  ∀ B w,
    -(t.S B w).deg ≤ t.mult * B.moment * (w + C * B.age * Real.log (2 / B.band.len))

structure Laws (t : ETape P L) : Prop extends TapeSource.Valid t.toTapeSource where
  pos : 0 < L
  short : L ≤ 0.54
  rankS (B w) : (t.S B w).rank = t.mult * B.mass

  res_self (B w) : t.res B B w = aid _
  res_res {B C D} (w) : C ≤ B → D ≤ C →
    t.res C D w ≫ₐ t.res B C w = t.res B D w
  res_ev {B C w} : C ≤ B → 0 ≤ w →
    t.res B C w ≫ₐ t.ev B w = t.ev C w

  radT_self (p) {u} : 0 ≤ u → t.radT p u u = aid _
  radT_trans (p) {u v w} : 0 ≤ u → u ≤ v → v ≤ w →
    t.radT p v w ≫ₐ t.radT p u v = t.radT p u w
  radT_comm (p q) {u v v' w} :
    0 ≤ u → u ≤ v → u ≤ v' → v - u = w - v' →
    t.radT q v w ≫ₐ t.radT p u v = t.radT p v' w ≫ₐ t.radT q u v'

  radS_self (p B u) : t.radS p B u u = aid _
  radS_trans (p B) {u v w} : u ≤ v → v ≤ w →
    t.radS p B v w ≫ₐ t.radS p B u v = t.radS p B u w
  radS_comm (p q B) {u v v' w} :
    u ≤ v → u ≤ v' → v - u = w - v' →
    t.radS q B v w ≫ₐ t.radS p B u v = t.radS p B v' w ≫ₐ t.radS q B u v'

  res_radS (p) {B C u w} : C ≤ B → u ≤ w →
    t.res B C w ≫ₐ t.radS p B u w = t.radS p C u w ≫ₐ t.res B C u

  ev_radT (p B) {u w} : 0 ≤ u → u ≤ w →
    t.ev B w ≫ₐ t.radT p u w = t.radS p B u w ≫ₐ t.ev B u

  twoPrime {p q u v w} :
    p ≠ q → 0 ≤ u → 0 ≤ v → u + v = w →
    (bip.lift (t.radT p u w) (t.radT q v w)).IsIso

  sharp (p B) {u w} : u ≤ w → (P.place p).Sharp (t.radS p B u w)
  lower (p B) {u w} : u ≤ w →
    (P.place p).VanishesTo (t.radS p B u w) (B.lowerDepth p (w - u))

  price : ∃ C, t.Cheap C

  period {p s x y h} (hh : 0 < h) {w a b} :
    FBand.Partition s x y → y - x = logPrime p → w = h * logPrime p →
    a ≤ b → s.sup (fun I ↦ ((P.reduce p a b).map (t.ev ⟨I,h,hh⟩ w)).range) = ⊤

  cross_ev {p j B C w a b} : Cross p j B C a b → 0 ≤ w →
    t.cross p B C w a b ≫ₐ (P.reduce p a b).map (t.ev B w) =
      (P.reduce p a b).map (t.ev C w)
  cross_radS {p} (q) {j B C u w a b} :
    Cross p j B C a b → u ≤ w →
    t.cross p B C w a b ≫ₐ (P.reduce p a b).map (t.radS q B u w) =
      (P.reduce p a b).map (t.radS q C u w) ≫ₐ t.cross p B C u a b

  res_sat {B C} (w) : C ≤ B → (t.res B C w).SatMono
  ev_sat {B : Box L} {w} : B.mass < w → (t.ev B w).SatMono

end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
