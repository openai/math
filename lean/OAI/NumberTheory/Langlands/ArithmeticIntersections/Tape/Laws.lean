module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs

/-!
# Tape axioms

Paper 1, `transfer:tape`, in the primal orientation.

`Tape.Valid` gives the axioms, except:
* Fullness is stated separately (`Tape.Full`), as not all the arguments need it.
* Maximal generic rank is a theorem rather than an assumption.
* Sharpness is stated in the sense that the entire loss is accounted for at the
  indicated place, but without specifying any upper bound on duration.
  Sharpness at the claimed upper depth is a theorem.
* Only compatibility of crossings with evaluation and radices is assumed;
  the remaining compatibilities are theorems.

This file has `Laws`, the part of `Valid` excluding validity of the prime places on `t.uses`.

The period rule is formulated in terms of kernels. Since the two sides
have the same length, this gives the isomorphism of the manuscript.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Fullness: as width tends to infinity, the loss in evaluating on any single
slot tends to zero. Here the kernel is rational, so `.toReal` of its degree
doesn't lose information. -/
def Full (t : Tape P L) : Prop :=
  ∀ B, Tendsto (fun w ↦
    (t.S B w).deg + ((t.T w).d (t.evG B w).ker).toReal) atTop (𝓝 0)

structure Laws (t : Tape P L) : Prop extends TapeSource.Valid t.toTapeSource where
  pos : 0 < L
  short : L ≤ 0.54
  sparse : IsSparse t.usesᶜ
  rankS (B w) : (t.S B w).rank = t.mult * B.mass

  res_self (B w) : t.res B B w = aid _
  res_res {B C D} (w) : C ≤ B → D ≤ C →
    t.res B C w ≫ₐ t.res C D w = t.res B D w
  ev_res {B C w} : C ≤ B → 0 ≤ w →
    t.ev B w ≫ₐ t.res B C w = t.ev C w

  radT_self {p u} : p ∈ t.uses → 0 ≤ u → t.radT p u u = aid _
  radT_trans {p u v w} : p ∈ t.uses → 0 ≤ u → u ≤ v → v ≤ w →
    t.radT p u v ≫ₐ t.radT p v w = t.radT p u w
  radT_comm {p q u v v' w} :
    p ∈ t.uses → q ∈ t.uses → 0 ≤ u → u ≤ v → u ≤ v' → v - u = w - v' →
    t.radT p u v ≫ₐ t.radT q v w = t.radT q u v' ≫ₐ t.radT p v' w

  radS_self {p} (B u) : p ∈ t.uses → t.radS p B u u = aid _
  radS_trans {p} (B) {u v w} : p ∈ t.uses → u ≤ v → v ≤ w →
    t.radS p B u v ≫ₐ t.radS p B v w = t.radS p B u w
  radS_comm {p q} (B) {u v v' w} :
    p ∈ t.uses → q ∈ t.uses → u ≤ v → u ≤ v' → v - u = w - v' →
    t.radS p B u v ≫ₐ t.radS q B v w = t.radS q B u v' ≫ₐ t.radS p B v' w

  radS_res {p B C u w} : p ∈ t.uses → C ≤ B → u ≤ w →
    t.radS p B u w ≫ₐ t.res B C w = t.res B C u ≫ₐ t.radS p C u w

  radT_ev {p} (B) {u w} : p ∈ t.uses → 0 ≤ u → u ≤ w →
    t.radT p u w ≫ₐ t.ev B w = t.ev B u ≫ₐ t.radS p B u w

  twoPrime {p q u v w} :
    p ∈ t.uses → q ∈ t.uses → p ≠ q → 0 ≤ u → 0 ≤ v → u + v = w →
    (bip.desc (t.radT p u w) (t.radT q v w)).IsIso

  sharp {p} (B) {u w} : p ∈ t.uses → u ≤ w → (P.place p).Sharp (t.radS p B u w)
  lower {p} (B) {u w} : p ∈ t.uses → u ≤ w →
    (P.place p).VanishesTo (t.radS p B u w) (B.lowerDepth p (w - u))

  price : ∃ C : ℝ, ∀ B w,
    (t.S B w).deg ≤ t.mult * B.moment * (w + C * B.age * Real.log (2 / B.band.len))

  period {p s x y h} (hh : 0 < h) {w a b} :
    p ∈ t.uses → FBand.Partition s x y → y - x = logPrime p → w = h * logPrime p →
    a ≤ b → s.inf (fun I ↦ ((P.reduce p a b).map (t.ev ⟨I,h,hh⟩ w)).ker) = ⊥

  ev_cross {p j B C w a b} : p ∈ t.uses → Cross p j B C a b → 0 ≤ w →
    (P.reduce p a b).map (t.ev B w) ≫ₐ t.cross p B C w a b =
      (P.reduce p a b).map (t.ev C w)
  radS_cross {p q j B C u w a b} :
    p ∈ t.uses → q ∈ t.uses → Cross p j B C a b → u ≤ w →
    (P.reduce p a b).map (t.radS q B u w) ≫ₐ t.cross p B C w a b =
      t.cross p B C u a b ≫ₐ (P.reduce p a b).map (t.radS q C u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
