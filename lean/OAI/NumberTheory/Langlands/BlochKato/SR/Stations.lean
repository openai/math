module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRPorts
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination

/-!
# Geometry of a joint proximal station

Paper 9 SR. Surplus and the two pure proximal gaps ('excesses')
together cost no more than the cosine-form pairing of the two pure
proximal displacements. In particular large pure displacements
must be coordinated.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {X : Type*} [PseudoMetricSpace X]

section
variable [CAT0 X] [CompleteSpace X] (f : Concave X) {t : ℝ}

theorem half_prox_eq (ht : 0 < t) (x : X) :
    t * f.M t x = t * f (f.prox t x) - halfDist x (f.prox t x) := by
  rw [f.M_eq ht]
  unfold halfDist
  field_simp

theorem half_gap (ht : 0 < t) (x : X) {y} (hy : y ∈ f.dom) :
    halfDist (f.prox t x) y ≤ t * (f.M t x - f y) + halfDist x y := by
  rw [mul_sub, half_prox_eq f ht]
  unfold halfDist
  linear_combination f.gap' ht x hy / 2

theorem half_test (ht : 0 < t) (x : X) {y} (hy : y ∈ f.dom) :
    t * f y - halfDist x y ≤ t * f.M t x := by
  linear_combination half_gap f ht x hy + halfDist_nonneg (f.prox t x) y
end

variable {D : Deck} {a b : ℝ}

theorem Deck.S_eq (ha : 0 < a) (hb : 0 < b) (x : D.X) :
    (D.d.mix a b).M 1 x = a * D.d.h.M a x + b * D.d.v.M b x + a * b * D.S a b x := by
  unfold Deck.S DegreePair.surplus
  rw [mul_div_cancel₀ _ (mul_pos ha hb).ne']
  ring

theorem Deck.S_nonneg (ha : 0 < a) (hb : 0 < b) (x : D.X) : 0 ≤ D.S a b x :=
  div_nonneg (by simpa only [mul_zero] using D.reserve ha hb x) (mul_pos ha hb).le

theorem Deck.continuous_S (ha : 0 < a) (hb : 0 < b) :
    Continuous (D.S a b) :=
  ((((D.d.mix a b).continuous_M one_pos).sub
    ((D.d.h.continuous_M ha).const_mul _)).sub
    ((D.d.v.continuous_M hb).const_mul _)).div_const _

namespace Station
variable (j : Station D)

/-- Horizontal pure excess. -/
def hgap : ℝ :=
  j.a * (j.h - D.d.h j.z) + halfDist j.x j.z - halfDist j.p j.z

theorem S_nonneg : 0 ≤ j.S := Deck.S_nonneg j.ha j.hb _

theorem ab_pos : 0 < j.a * j.b := mul_pos j.ha j.hb

theorem z_mem : j.z ∈ D.d.dom := (D.d.mix j.a j.b).prox_mem one_pos _

theorem p_mem : j.p ∈ D.d.h.dom := D.d.h.prox_mem j.ha _

theorem q_mem : j.q ∈ D.d.v.dom := D.d.v.prox_mem j.hb _

theorem hgap_nonneg : 0 ≤ j.hgap := sub_nonneg.mpr (half_gap _ j.ha _ j.z_mem.1)

theorem vgap_nonneg : 0 ≤ j.vgap := sub_nonneg.mpr (half_gap _ j.hb _ j.z_mem.2)

theorem mix_M :
    (D.d.mix j.a j.b).M 1 j.x = j.a * j.h + j.b * j.v + j.a * j.b * j.S :=
  Deck.S_eq j.ha j.hb _

theorem joint_eq :
    j.a * D.d.h j.z + j.b * D.d.v j.z =
      j.a * j.h + j.b * j.v + j.a * j.b * j.S + halfDist j.x j.z := by
  rw [← j.mix_M, ← D.d.mix_apply j.ha j.hb, Concave.M_eq _ one_pos, mul_one]
  exact (sub_add_cancel _ _).symm

theorem horiz_eq :
    j.a * (D.d.h j.z - j.h) =
      j.a * j.b * j.S + j.vgap + halfDist j.q j.z := by
  unfold vgap
  linear_combination j.joint_eq

theorem vert_eq :
    j.b * (D.d.v j.z - j.v) =
      j.a * j.b * j.S + j.hgap + halfDist j.p j.z := by
  unfold hgap
  linear_combination j.joint_eq

/-- Joint payment. -/
def due : ℝ := j.a * j.b * j.S + j.vgap + j.hgap

theorem S_le_due : j.a * j.b * j.S ≤ j.due :=
  (le_add_of_nonneg_right j.vgap_nonneg).trans (le_add_of_nonneg_right j.hgap_nonneg)

theorem due_nonneg : 0 ≤ j.due := (mul_nonneg j.ab_pos.le j.S_nonneg).trans j.S_le_due

theorem due_eq : j.due = halfDist j.x j.z - halfDist j.p j.z - halfDist j.q j.z := by
  unfold due hgap
  linear_combination -j.horiz_eq

theorem due_le : j.due ≤ halfDist j.x j.p + halfDist j.x j.q - halfDist j.p j.q := by
  rw [j.due_eq]
  linear_combination halfDist_diag j.x j.p j.z j.q

theorem due_le_mul : j.due ≤ dist j.x j.p * dist j.x j.q := by
  have h := halfDist_quad j.x j.p j.x j.q
  rw [halfDist_self, halfDist_comm j.p j.x] at h
  linear_combination j.due_le + h

theorem dist_z :
    dist j.x j.z ≤ 2 * (dist j.x j.p + dist j.x j.q) := by
  rcases lt_or_ge 0 (dist j.x j.z) with h | h
  swap
  · exact h.trans (by positivity)
  apply le_of_mul_le_mul_left _ h
  have hp := halfDist_quad j.x j.p j.x j.z
  have hq := halfDist_quad j.x j.q j.x j.z
  have hd := j.due_nonneg
  rw [j.due_eq] at hd
  rw [halfDist_self] at hp hq
  rw [← show 2 * halfDist j.x j.z = _ from
    (mul_div_cancel₀ _ two_ne_zero).trans (sq (dist j.x j.z))]
  linear_combination
    2 * (hp + hq + hd + halfDist_nonneg j.p j.x + halfDist_nonneg j.q j.x)

theorem p_z : halfDist j.p j.z ≤ dist j.x j.q * dist j.x j.z := by
  have h := halfDist_quad j.x j.q j.x j.z
  rw [halfDist_self] at h
  linear_combination h + j.due_nonneg + j.due_eq + halfDist_nonneg j.q j.x

theorem q_z : halfDist j.q j.z ≤ dist j.x j.p * dist j.x j.z := by
  have h := halfDist_quad j.x j.p j.x j.z
  rw [halfDist_self] at h
  linear_combination h + j.due_nonneg + j.due_eq + halfDist_nonneg j.p j.x

end Station

section
variable [CAT0 X]

theorem half_interp (x y z : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {w : X} (hw : dist w z ≤ dist (interp x y t) z) :
    halfDist w z ≤
      (1-t) * halfDist x z + t * halfDist y z - t * (1-t) * halfDist x y := by
  have h := (pow_le_pow_left₀ dist_nonneg hw 2).trans (dist_interp_sq_le x y z ht ht')
  unfold halfDist
  linear_combination h / 2

variable [CompleteSpace X] (f : Concave X) {t : ℝ}

theorem half_lower (ht : 0 < t) (x y : X) :
    halfDist x (f.prox t x) - halfDist y (f.prox t x) ≤ t * (f.M t y - f.M t x) := by
  linear_combination half_test f ht y (f.prox_mem ht x) + half_prox_eq f ht x

theorem half_support (ht : 0 < t) (x y : X) :
    t * (f.M t y - f.M t x) ≤
      halfDist x (f.prox t x) + halfDist x y - halfDist y (f.prox t x) := by
  have h := f.M_support ht ht x y
  rw [sub_self, zero_mul, zero_div, add_zero, ← div_div] at h
  unfold halfDist
  linear_combination (le_div_iff₀' ht).mp h

theorem half_double (ht : 0 < t) (x : X) :
    halfDist x (f.prox t x) ≤ 2 * t * (f.M (2*t) x - f.M t x) := by
  linear_combination
    half_test f (mul_pos two_pos ht) x (f.prox_mem ht x) + 2 * half_prox_eq f ht x

/-- One cost estimate for a step towards a prox, optionally projected;
`x` is the prox input and `y` can be anywhere. -/
theorem half_step (ht : 0 < t) (x y : X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {w : X} (hw : dist w y ≤ dist (interp x (f.prox t x) r) y) :
    halfDist y w - halfDist y x ≤
      r * (t * (f.M t x - f.M t y)) + r^2 * halfDist x (f.prox t x) := by
  rw [halfDist_comm y, halfDist_comm y]
  have h := half_interp _ _ _ hr hr' hw
  rw [halfDist_comm (f.prox t x)] at h
  linear_combination h + r * half_support f ht x y
end

/-- Horizontal gain in a step towards the vertical prox, optionally projected. -/
theorem Station.step (j : Station D) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {w : D.X} (hw : dist w j.p ≤ dist (interp j.x j.q r) j.p) :
    r * (j.b * j.S) - r^2 * halfDist j.x j.q / j.a ≤ D.d.h.M j.a w - j.h := by
  have g : halfDist j.x j.p - halfDist w j.p ≤ j.a * (D.d.h.M j.a w - j.h) :=
    half_lower _ j.ha _ _
  have h := half_interp _ _ _ hr hr' hw
  rw [halfDist_comm j.q] at h
  apply le_of_mul_le_mul_left _ j.ha
  rw [mul_sub, mul_div_cancel₀ _ j.ha.ne']
  linear_combination h + g + r * (j.S_le_due.trans j.due_le)

end OAI.NumberTheory.Langlands.BlochKato.SR
