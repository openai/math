module

public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.ObsDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Measured window interface

Windows are observations bundled with their destination. Usually rank/length is real,
and a window measures through some finite depth at some place, the scale then typically
being the depth.

* Gap of the two specializations
* Bonus
* Depth addition axiom
* Payment of height including window bonuses

These latter two conditions can be used without intertwining the destination systems /
exposing any detailed geometry of the place.
Compare especially P1 stabilization:windows.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.Langlands

open scoped ENNReal

variable {C : Ac.{u}} {R : Type} [AddCommGroup R] [Mul R] [PartialOrder R]

namespace RankPP

/-- Destination bundle (one field). -/
structure WithDst (S : RankPP C R) where
  dst : RankPP C R

/-- Observation with bundled target. -/
structure Window (S : RankPP C R) extends WithDst S, Obs S dst

namespace Window

variable {S : RankPP C R} (U V W : Window S) {X : C}

/-- Directed gap on specializations. -/
def gap (p q : S.pred X) : R := W.dst.len.gap (W.sp p) (W.sp q)

/-- Specialization bonus: intersection excess. -/
def bonus (p q : S.pred X) : R :=
  W.dst.len (W.sp p ⊓ W.sp q) - W.dst.len (W.sp (p ⊓ q))

/--
Quantitative depth addition axiom, for a concatenation of an upper part U and a lower
part V into a single longer window W. Typically derived by grading at the intermediate
depth. Sticks to inequalities of lengths; behaves well under limits.
-/
def Depth : Prop :=
  ∀ {X} (p q r : S.pred X), W.gap p (q ⊔ r) ≤ U.gap p q + V.gap (p ⊔ q) r

end Window
end RankPP


variable {S : RankPP C ℝ}

/-- Height pays the weighted bonuses of a finite collection of windows. -/
def RawPP.Height.Pays (h : S.Height) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ι → S.Window) : Prop :=
  ∀ {X} (p q : S.pred X), h (p ⊔ q) + h (p ⊓ q) +
    ENNReal.ofReal (∑ i, w i * (W i).bonus p q) ≤ h p + h q

end OAI.NumberTheory.Langlands
