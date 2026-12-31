module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# API: evaluation calls of local bounded arrows

P1 measurements:D:singular. Gate `[LocalSingAPI R]`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Probability.Langlands

open MeasureTheory
open scoped Ac

abbrev Place.singCall {R : Arith} (v : R.Place) [v.Central] (e : v.Eval)
    {X Y : v.L} (f : Mor X Y) : ℝ → ℝ :=
  callPayoff (v.singLaw e f)

class LocalSingAPI (R : Arith) : Prop where
  singLaw_ceiling (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} {f : Mor X Y}
      {b} (h : v.HasBound f b) :
    v.singLaw e f (Set.Ioi b) = 0
  singCall_win (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} {f : Mor X Y}
      {b} (h : v.HasBound f b) (t) :
    v.singCall e f t = e.length.rk ((win (b-t)).map (BF.Bound.lift h))
  singCall_win_eq (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} (f : Mor X Y) (b : ℝ)
      (g : Mor (v.formalF (v.ofL X)) (v.formalF (v.ofL Y)))
      (h : (bd v.Tors).map g = v.bounded.map (f ≫ₐ (tauIso b _).hom)) (t) :
    v.singCall e f t = e.length.rk ((win (b-t)).map g)
  singCall_atL (v : R.Place) [v.Central] (e : v.Eval) {X Y : R.B} (f : Mor X Y) (t) :
    v.singCall e (v.atL.map f) t =
      e.len (((v.reduce t 0).map (R.obj.map f)).range.obj)
  continuous_singCall (v : R.Place) [v.Central] {X Y : v.L} (f : Mor X Y) (t) :
    Continuous fun e => v.singCall e f t
  singCall_eq_zero_iff (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} (f : Mor X Y) (t) :
    v.singCall e f t = 0 ↔ v.singLaw e f (Set.Ioi t) = 0
  hasBound_iff_singCall (v : R.Place) [v.Central] {X Y : v.L} (f : Mor X Y) (t) :
    v.HasBound f t ↔ ∀ e, v.singCall e f t = 0

  singCall_add (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} (f g : Mor X Y) (t) :
    v.singCall e (f+g) t ≤ v.singCall e f t + v.singCall e g t
  singCall_seq (v : R.Place) [v.Central] (e : v.Eval) {X Y Z : v.L}
      (f : Mor X Y) (g : Mor Y Z) (s t) :
    v.singCall e (f ≫ₐ g) (s+t) ≤ v.singCall e f s + v.singCall e g t
  singCall_shift (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} (f : Mor X Y) (s t) :
    v.singCall e (f ≫ₐ (tauIso s _).hom) t = v.singCall e f (t+s)
  singCall_iso (v : R.Place) [v.Central] (e : v.Eval) {X Y Z : v.L} (f : Mor X Y)
      (i : IsoA Y Z) {s} (hi : v.HasBound i.hom s) (hj : v.HasBound i.inv (-s)) (t) :
    v.singCall e (f ≫ₐ i.hom) t = v.singCall e f (t-s)
  singCall_iso_left (v : R.Place) [v.Central] (e : v.Eval) {X Y Z : v.L} (f : Mor Y Z)
      (i : IsoA X Y) {s} (hi : v.HasBound i.hom s) (hj : v.HasBound i.inv (-s)) (t) :
    v.singCall e (i.hom ≫ₐ f) t = v.singCall e f (t-s)

  singLaw_mass_le (v : R.Place) [v.Central] (e : v.Eval) {X Y Z : v.L} (f : Mor X Y)
      (g : Mor Y Z) :
    (v.singLaw e (f ≫ₐ g)).real Set.univ ≤ Bundle.rank (v.ofL Y)
  singLaw_zero (v : R.Place) [v.Central] (e : v.Eval) (X Y : v.L) :
    v.singLaw e (0 : Mor X Y) = 0
  singLaw_aid (v : R.Place) [v.Central] (e : v.Eval) (X : v.L) :
    v.singLaw e (aid X) = ENNReal.ofReal (Bundle.rank (v.ofL X)) • Measure.dirac 0
  singLaw_neg (v : R.Place) [v.Central] (e : v.Eval) {X Y : v.L} (f : Mor X Y) :
    v.singLaw e (-f) = v.singLaw e f
  singLaw_strict (v : R.Place) [v.Central] (e : v.Eval) {X Y Z : R.B}
      (p : Mor X Y) (i : Mor Y Z) (hp : (R.obj.map p).Epic) (hi : (R.obj.map i).SatMono) :
    v.singLaw e (v.atL.map (p ≫ₐ i)) = ENNReal.ofReal (Bundle.rank Y) • Measure.dirac 0
  singLaw_neutral (v : R.Place) [v.Central] (e : v.Eval) {X Y : R.B}
      (hX : Bundle.Neutral X) (hY : Bundle.Neutral Y) (f : Mor X Y) :
    v.singLaw e (v.atL.map f) = ENNReal.ofReal (R.rank (R.gen.map f).range.obj) • Measure.dirac 0
  singLaw_tensor [SlopeTensor R] (v : R.Place) [v.Central] (e : v.Eval)
      {X Y Z W : v.L} (f : Mor X Y) (g : Mor Z W) :
    v.singLaw e (f ⊗ₐ g) = v.singLaw e f ∗ v.singLaw e g

namespace Place

export LocalSingAPI
  (singLaw_ceiling singCall_win singCall_win_eq singCall_atL continuous_singCall
    singCall_eq_zero_iff hasBound_iff_singCall
    singCall_add singCall_seq singCall_shift singCall_iso singCall_iso_left
    singLaw_mass_le singLaw_zero singLaw_aid singLaw_neg singLaw_strict
    singLaw_neutral singLaw_tensor)

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
