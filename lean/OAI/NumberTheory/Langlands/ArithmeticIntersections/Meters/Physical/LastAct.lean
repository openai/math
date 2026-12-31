module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dawn
public import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.Tits.Tail

/-!
# Catalytic recovery is a tail in a canonical direction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Physical

open Digit _root_.Filter
open scoped NNReal

variable {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C}
variable {H : PlaceTower} {F : SGFun finiteKit.groupoid (Row.core C)}
variable (P : Casting (script H) p T F) (r : Reading)
    (h : ℝ≥0) (D : ALab finiteKit) [PPower p D]

/-- `Z` in the catalyst test. -/
def cork (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D) :
    T (F.row (r.lab.prod D.lab)) :=
  P.play.push (back r.lab D z) (P.play.tens 0 (digit P D (catalyst r.a r.b h d)))

def sled (x : T (F.row r.lab)) (t : ℝ) : T (F.row (r.lab.prod D.lab)) :=
  P.play.tens x (P.anchor D.lab t)

variable {P} {k : ℝ}

omit [PPower p D] in
lemma sled_dist (g : Daylight P rate k) (x : T (F.row r.lab)) (t u : ℝ) :
    dist (sled P r D x t) (sled P r D x u) = |t-u| * dist (P.anchor D.lab 1) 0 := by
  unfold sled
  simp only [Casting.play,T.dist_act,T.dist_mul_right]
  rw [g.rail.line D.lab t u,g.rail.zero]

omit [PPower p D] in
lemma sled_line (g : Daylight P rate k) (x : T (F.row r.lab)) :
    IsGeoLine (sled P r D x) :=
  IsGeoLine.of_dist _ (sled_dist r D g x)


lemma uncork (g : Daylight P rate k) (hh : 0 < h)
    (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D) {n} (s : r.F ≤ H.K n)
    (v : AbovePrime (H.K n) p)
    (matchup : r.Match (branchEmb H s v) h d z)
    (sector : P.GoodAt rate k (.sector _ v.1))
    (t : ℝ) (ht : h ≤ t) :
    let Z := cork P r h D d z
    let Y := sled P r D (P.shot r h)
    dist Z (Y t) ^ 2 = t^2 * (k * rate D.lab) ∧
      (titsEnd (sled P r D 0)).ray Z t = Y t := by
  intro Z Y
  have tt : 0 ≤ t := le_trans h.2 ht
  have a (u : ℝ) (hu : h ≤ u) : dist Z (Y u)^2 = u^2 * (k * rate D.lab) := by
    have e := sector (.test (Test.cat r h D d z s v u hh matchup hu))
    simp only [Play.eval] at e
    have hz : P.play.anchor _ 0 = _ := g.rail.zero r.lab
    rw [hz] at e
    exact e.trans (by ring)
  refine ⟨a t ht, ?_⟩
  have b (u : ℝ) (hu : h ≤ u) : dist Z (Y u) = u * dist (P.anchor D.lab 1) 0 := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (le_trans h.2 hu) dist_nonneg)).mp
    rw [a u hu,mul_pow,g.speed]
  refine Tits.at_tail _ tt (b t ht).le (o := sled P r D 0 0) (C := dist (P.shot r h) 0) ?_

  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  refine ⟨Y u, (b u (ht.trans hu)).ge, ?_, ?_⟩
  · rw [dist_comm, sled_dist _ _ g, abs_of_nonneg (sub_nonneg.mpr hu)]
  · rw [(sled_line r D g 0).end_ray 0 (tt.trans hu),zero_add]
    simp only [Y,sled,Casting.play,T.dist_act,T.dist_mul_left,le_refl]

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

