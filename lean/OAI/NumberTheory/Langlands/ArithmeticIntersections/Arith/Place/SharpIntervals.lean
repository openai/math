module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
## Joint depth bounds on transported intervals
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle} {X U : A.Cut} {Y V : B.Cut}

lemma rat (x : A.Rational X) (u : A.Rational U) :
    x.subbundle.Rational (X.incl.pull U) :=
  x.map_subIncl ▸ u.pull x.subbundle x.subIncl

lemma d (x : A.Rational X) (h : U ≤ X) :
    x.subbundle.d (X.incl.pull U) = A.d U := by
  rw [← x.d_incl_push, Mor.push_pull, X.range_incl]
  simp [h]

lemma rank (h : U ≤ X) :
    R.rank (X.incl.pull U).obj = R.rank U.obj :=
  ((Langlands.len R.G).sb_push_monic X.incl_monic _).symm.trans (by
    rw [Mor.push_pull, X.range_incl, inf_eq_left.mpr h]; rfl)

/-- Lower and upper depth bounds descend to loss on rational subquotients. -/
public lemma interval_bounds (x : A.Rational X) (y : B.Rational Y)
    (u : A.Rational U) (z : B.Rational V) (h : U ≤ X)
    {f : Mor A.obj B.obj} (hf : (R.η.map f).IsIso)
    (e : (A.map B f).pull Y = X) (k : (A.map B f).pull V = U)
    {a b} (hl : v.VanishesTo f a) (hu : v.CapturesLoss f b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (B.d Y).toReal - (B.d V).toReal - ((A.d X).toReal - (A.d U).toReal) ∈
      Set.Icc (v.weight * a * (R.rank X.obj - R.rank U.obj))
        (v.weight * b * (R.rank X.obj - R.rank U.obj)) := by
  have epi := ((Bundle.map_genIso_iff A B f).mpr hf).epic
  have h' : V ≤ Y := by
    rw [← epi.push_pull V, Mor.push_le_iff, e, k]; exact h
  have eq : (x.subLiftG y f).pull (Y.incl.pull V) = X.incl.pull U := by
    rw [← Mor.seq_pull, x.subLiftG_incl y e.ge, Mor.seq_pull, k]
  have t := x.tailLE_sub y v hf e
  rw [← rank h, ← x.rank_sub, ← d x h, ← d y h', ← x.deg_sub, ← y.deg_sub]
  exact ⟨(x.vanishesTo_sub y e.ge hl).quot_lower (rat x u) (rat y z) t.left eq ha,
    (t.capturesLoss hu hb).quot_upper (rat x u) (rat y z) t.left eq hb⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
