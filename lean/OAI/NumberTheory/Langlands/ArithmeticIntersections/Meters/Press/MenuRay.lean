module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Playbill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
public import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Bounds for the specializations used in the menu
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node
variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

variable (d : Press B)

variable [VerticalSystem] [HaveSun] (S : Story.Schedule)

lemma hn_bound (A : Row B.R.Bs) : IsScalarBound 0 ((d.menu S E).hn A) := by
  have bound := Bundle.boundedSlopes_iff_bounded.mp A.boundedSlopes_asB
  have e := A.asB.bdl.degree.hn2_eq bound.l2
  obtain ⟨a,b,hlo,hhi⟩ := bound
  refine IsScalarBound.of_le (s := a) (t := b) ?_ ?_
  · change (0 : Score A.asB.bdl.Cut).addConst a ≤ A.asB.bdl.degree.hn2.toScore
    rwa [e, Score.addConst_eq_add, zero_add]
  · change A.asB.bdl.degree.hn2.toScore ≤ (0 : Score A.asB.bdl.Cut).addConst b
    rwa [e, Score.addConst_eq_add, zero_add]

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [VerticalSystem] in
lemma lattice {A : Row B.R.Bs}
    (x : Generic B A) (hx : IsScalarBound 0 x) (p : Nat.Primes) :
    ∃ a : (B.prime p).Lat A.asB.bdl, a.pt = (B.prime p).canSun x := by
  obtain ⟨_,lo,hi⟩ := hx
  have vlo := (B.prime p).canSun.monotone A.asB lo
  have vhi := (B.prime p).canSun.monotone A.asB hi
  rw [LMS.Solar.map_shift, LMS.Solar.map_zero] at vlo vhi
  exact (Place.exists_pt_iff _).mpr ⟨_,vlo,vhi⟩

variable [EvalRank]


omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [VerticalSystem] in
lemma sun_eval {A : Row B.R.Bs} (x : Generic B A) (a : (B.prime p).Lat A.asB.bdl)
    (hx : a.pt = (B.prime p).canSun x) (e : (B.prime p).Eval) :
    e.pt a = e.canSun x :=
  a.rep_pt e |>.symm.trans (by
    rw [hx]
    exact (B.prime p).canSpec.rep_app e x)

variable {d}

namespace Ready

lemma ray_dist (h : d.Ready) (p : E) (n) (i : d.c.Sky p) {A}
    (x y : Generic B A) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    dist ((d.menu S E).castRay p n i x) ((d.menu S E).castRay p n i y) ≤ dist x y := by
  obtain ⟨a,ha⟩ := lattice x hx p
  obtain ⟨b,hb⟩ := lattice y hy p
  have l := (h.voice n i).sample_dist a b
  rw [ha,hb,sun_eval x a ha,sun_eval y b hb] at l
  exact l.le.trans ((d.c.harp i).pitch.canSun.dist_le x y)

lemma ray_dist_zero (h : d.Ready) (p : E) (n) (i : d.c.Sky p) {A}
    (x : Generic B A) (hx : IsScalarBound 0 x) :
    dist ((d.menu S E).castRay p n i x) 0 = dist x 0 := by
  obtain ⟨a,ha⟩ := lattice x hx p
  have l := (h.voice n i).sample_dist a 0
  rw [Place.Lat.pt_zero, Place.Eval.pt_zero, (h.voice n i).zero, ha, sun_eval x a ha] at l
  exact l.trans ((d.c.harp i).pitch.canSun.dist_zero x)

end Ready
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
