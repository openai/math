module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Miss
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Station geometry for recurrence

Notation modeled on §46:

* j: station
* N: reference ceiling
* E (here Station.debt): deficit
* m: midpoint of z and z₊

For the local argument we use three stations (at the radius
in question, plus station at radius +2, and at an earlier
level). The minus neighbor is needed only for a proximal
estimate at p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
variable {D : Deck}

namespace Station
variable (j : Station D) (N : ℝ)

def debt := N - j.h
def new := N - D.d.h.M j.a j.q
def recent := halfDist j.q j.z
def saved := j.a * j.b * j.S + j.vgap

lemma saved_nonneg : 0 ≤ j.saved :=
  add_nonneg (mul_nonneg j.ab_pos.le j.S_nonneg) j.vgap_nonneg

lemma recent_nonneg : 0 ≤ j.recent := halfDist_nonneg ..

lemma old_bill :
    j.a * j.debt N = j.a * (N - D.d.h j.z) + j.saved + j.recent := by
  unfold saved debt recent
  linear_combination j.horiz_eq

lemma new_bill :
    j.a * j.new N ≤ j.a * (N - D.d.h j.z) + j.recent := by
  unfold recent new
  linear_combination half_test D.d.h j.ha j.q j.z_mem.1

structure Ceiling : Prop where
  p : D.d.h j.p ≤ N
  z : D.d.h j.z ≤ N

namespace Ceiling
variable {j : Station D} {N : ℝ} (h : j.Ceiling N)
include h

lemma bill : j.saved + j.recent ≤ j.a * j.debt N := by
  rw [j.old_bill]
  linarith [mul_nonneg j.ha.le (sub_nonneg.mpr h.z)]

lemma recent : j.recent ≤ j.a * j.debt N :=
  (le_add_of_nonneg_left j.saved_nonneg).trans h.bill

lemma surplus : j.b * j.S ≤ j.debt N := by
  apply le_of_mul_le_mul_left _ j.ha
  refine le_trans ?_ h.bill
  unfold saved
  linarith [j.recent_nonneg, j.vgap_nonneg]

lemma flank (y : D.X) :
    halfDist y j.p ≤ halfDist j.x y + j.a * (N - D.d.h.M j.a y) := by
  change halfDist y (D.d.h.prox j.a j.x) ≤ _
  have hp : D.d.h (D.d.h.prox j.a j.x) ≤ N := h.p
  have := j.ha
  linear_combination half_support D.d.h j.ha j.x y + half_prox_eq D.d.h j.ha j.x + j.a * hp

end Ceiling
end Station

/-- Local hypotheses; j, k, i current, plus, savings.
B is debt cap. -/
structure Roller (j k i : Station D) (left : D.X) (N M B : ℝ) : Prop where
  ca : k.a = j.a
  cb : k.b = j.b
  sa : j.a ≤ i.a
  sb : i.b = j.b
  sq : i.q = j.q
  plus : halfDist j.x k.x = 2*M
  minus : halfDist j.x left = 2*M
  after : halfDist j.q k.q = 2*M
  cap : j.Ceiling N
  capPlus : k.Ceiling N
  capSave : i.Ceiling N
  nn : 0 ≤ B
  debt : j.debt N ≤ B
  debtPlus : k.debt N ≤ B
  debtSave : i.debt N ≤ B
  debtLeft : N - D.d.h.M j.a left ≤ B

namespace Roller
variable (j k : Station D)

def m := interp j.z k.z (1/2)
def nose := interp j.q k.q (1/2)
def dv := D.d.v k.z - D.d.v j.z
def bar := (j.recent + k.recent)/2

lemma bar_nonneg : 0 ≤ bar j k := by
  unfold bar
  exact div_nonneg (add_nonneg j.recent_nonneg k.recent_nonneg) (by norm_num)

lemma midpoint (y) : halfDist (m j k) y ≤
    (halfDist j.z y + halfDist k.z y)/2 - halfDist j.z k.z / 4 := by
  unfold m
  linear_combination half_interp j.z k.z y (t := 1/2) (by norm_num) (by norm_num) le_rfl

lemma m_mem : m j k ∈ D.d.dom :=
  (D.d.mix 1 1).concave.1 j.z_mem k.z_mem (by norm_num) (by norm_num)

lemma nose_cost : halfDist (nose j k) (m j k) ≤ bar j k := by
  have h := dist_interp_interp_le j.q k.q j.z k.z (t := 1/2) (by norm_num) (by norm_num)
  unfold nose m bar Station.recent halfDist
  linear_combination pow_le_pow_left₀ dist_nonneg h 2 / 2 +
    sq_nonneg (dist j.q j.z - dist k.q k.z) / 8

variable {j k i : Station D} {left : D.X} {N M B : ℝ}
variable (h : Roller j k i left N M B)
include h

lemma nonneg : 0 ≤ M := by
  linarith [h.plus, halfDist_nonneg j.x k.x]

lemma nose_eq :
    halfDist j.q (nose j k) + halfDist k.q (nose j k) = M := by
  rw [halfDist_comm j.q, halfDist_comm k.q]
  unfold halfDist nose
  rw [dist_interp_left _ _ (by norm_num) (by norm_num),
    dist_interp_right _ _ (by norm_num) (by norm_num)]
  have hh := h.after
  unfold halfDist at hh
  linear_combination hh / 2

lemma recent : j.recent ≤ j.a * B :=
  h.cap.recent.trans (mul_le_mul_of_nonneg_left h.debt j.ha.le)

lemma billPlus : k.saved + k.recent ≤ j.a * B :=
  h.capPlus.bill.trans (by rw [h.ca]; exact mul_le_mul_of_nonneg_left h.debtPlus j.ha.le)

lemma recentPlus : k.recent ≤ j.a * B :=
  (le_add_of_nonneg_left k.saved_nonneg).trans h.billPlus

lemma recentSave : halfDist j.q i.z ≤ i.a * B := by
  rw [← h.sq]
  exact h.capSave.recent.trans (mul_le_mul_of_nonneg_left h.debtSave i.ha.le)

lemma bar_le : bar j k ≤ j.a * B := by
  unfold bar
  linarith [h.recent, h.recentPlus]

lemma minus_cost : Real.sqrt M * dist left j.p ≤ 2*M + j.a*B/2 := by
  have hd : halfDist left j.p ≤ 2*M + j.a*B :=
    (h.cap.flank left).trans (by
      rw [h.minus]
      gcongr
      · exact j.ha.le
      · exact h.debtLeft)
  unfold halfDist at hd
  linear_combination hd/2 + sq_nonneg (dist left j.p - 2 * Real.sqrt M)/4 +
    Real.sq_sqrt h.nonneg

lemma plus_cost : halfDist k.x j.p ≤ 2*M + j.a*B :=
  (h.cap.flank k.x).trans (by
    rw [h.plus, ← h.ca]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h.debtPlus k.ha.le))

lemma qcost :
    halfDist (m j k) j.q + halfDist (m j k) k.q ≤ M + 2*bar j k := by
  have g := halfDist_diag j.z k.z k.q j.q
  rw [halfDist_comm j.z j.q, halfDist_comm k.z k.q, h.after] at g
  have jq := midpoint j k j.q
  have kq := midpoint j k k.q
  rw [halfDist_comm j.z j.q] at jq
  rw [halfDist_comm k.z k.q] at kq
  unfold bar Station.recent
  linear_combination jq + kq + g/2

lemma pcost :
    halfDist (m j k) j.p + halfDist (m j k) k.q ≤
      halfDist j.p j.z + M + j.b * dv j k/2 + 3/2*(j.a*B) := by
  have one : halfDist j.z k.q ≤ k.b * (k.v - D.d.v j.z) + halfDist j.z k.x := by
    rw [halfDist_comm j.z, halfDist_comm j.z]
    exact half_gap _ k.hb k.x j.z_mem.2
  have two : k.b * (k.v - D.d.v k.z) + halfDist k.z k.x ≤ j.a * B := by
    have hk := h.billPlus
    unfold Station.saved Station.recent Station.vgap at hk
    rw [halfDist_comm k.z]
    linear_combination hk + mul_nonneg k.ab_pos.le k.S_nonneg
  have g := halfDist_diag k.z j.z j.p k.x
  rw [halfDist_comm k.z j.z, halfDist_comm j.z j.p] at g
  have r : halfDist k.z k.q ≤ j.a * B := by rw [halfDist_comm]; exact h.recentPlus
  unfold dv
  rw [← h.cb]
  have jp := midpoint j k j.p
  rw [halfDist_comm j.z j.p] at jp
  linear_combination jp + midpoint j k k.q + g/2 + h.plus_cost/2 + one/2 + two/2 + r/2

end Roller
end OAI.NumberTheory.Langlands.BlochKato.SR
