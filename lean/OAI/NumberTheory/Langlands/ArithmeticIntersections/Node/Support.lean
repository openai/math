module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Measured
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds

/-!
# Support score to pairing

Use raw CAT(0) squared diagonals and cone sector geometry to replace
the support score by a bound in terms of pairing (with respect to the
moving origin) and a term coming from HN pairing. This is an exact
inequality, even at finite scaling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory _root_.Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

def bracket {X : Type} [Dist X] (o u v : X) : ℝ :=
  (dist u o ^ 2 + dist v o ^ 2 - dist u v ^ 2) / 2

theorem bracket_lower {X : Type} [MetricSpace X] [CAT0 X] (o u u' v : X) {p : ℝ}
    (h : 2*p ≤ dist u' o ^ 2 - dist u o ^ 2 - dist u' u ^ 2) :
    2 * (p - bracket o u v) ≤ dist u' v ^ 2 - dist u o ^ 2 := by
  have d := CAT0.squared_diagonals u' u o v
  rw [dist_comm o v, dist_comm v u'] at d
  unfold bracket
  linarith only [h, d]

namespace Test
variable [Fintype I] {S : Station P L} {q : P.Menu} {A : Row C} {s : P.stack}
variable (T : Test S q A s)

theorem tilt {a b : q.gen A} (ha : IsScalarBound 0 a) (hb : IsScalarBound 0 b)
    {n} (ω : P.Ω i n) (M t : ℝ) (hx : rk (T.x i n ω M t) = 0) :
    2 * pairing a b ≤
      dist (T.u (coneAdd b a) t ω M) (T.o ω M) ^ 2 -
      dist (T.u a t ω M) (T.o ω M) ^ 2 -
      dist (T.u (coneAdd b a) t ω M) (T.u a t ω M) ^ 2 := by
  rw [T.dist_u_o (bound_add hb ha) _ _ _ hx, T.dist_u_o ha _ _ _ hx,
    add_sub_add_right_eq_sub, u, u, LMS.dist_mul_left]
  have d := T.valid.ray_dist i n ω _ _ (bound_add hb ha) ha
  refine le_trans ?_ (sub_le_sub_left (pow_le_pow_left₀ dist_nonneg d 2) _)
  have h := pairing_coneAdd_ge b a a
  rw [pairing_self] at h
  unfold pairing at *
  rw [dist_comm a b]
  linarith only [h]

def support (l z : ℝ) (j : P.Ix i) : ℝ :=
  T.N / (z^2 * l) * bracket (T.o j.ω j.m) (T.w (z*l) j.ω j.m)
    (T.v (dilate (z/T.N) T.H) j.ω j.m)

variable [Nonempty I]

theorem support_le {l z : ℝ} (hl : 0 < l) (hz : 0 < z)
    (j : P.Ix i) (hx : rk (T.x i j.n j.ω j.m (z*l)) = 0) :
    T.cost - T.support l z j ≤
      T.N / (2 * z^2 * l) * q.score T.x T.G
        (dilate (z/T.N) (coneAdd (q.hn A) (dilate (T.N*l) T.f)))
        (dilate (z/T.N) T.H)
        (dilate (z*l) T.f) j.m (z*l) i j.n j.ω := by
  have hN := T.pos
  have hzN := (div_pos hz hN).le
  rw [dilate_coneAdd _ _ hzN, dilate_dilate _ hzN (mul_pos hN hl).le,
    show z/T.N * (T.N*l) = z*l by field_simp]
  have h := bracket_lower _ _ _ (T.v (dilate (z/T.N) T.H) j.ω j.m)
    (T.tilt (bound_dilate T.bf (z*l)) (bound_dilate (T.valid.hn_bound A) (z/T.N))
      j.ω _ _ hx)
  rw [pairing_dilate _ _ (mul_pos hz hl).le, pairing_dilate_right _ _ hzN] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  apply le_of_eq
  unfold support cost w
  field_simp

theorem compare_support (i) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ l, 0 < l ∧ ∀ z, 0 < z →
      ∀ᵐ e ∂P.ν i, ∀ᶠ r in P.V.f,
        T.cost - T.support l z (seed e r) + T.fee t z r ≤ T.c + ε := by
  obtain ⟨l, hl, he⟩ :=
    T.valid.comparison T.x T.c T.cap T.f T.y T.sf T.rf T.sy T.ry T.G i t ε ht hε
  refine ⟨l, hl, fun z hz => ?_⟩
  apply seed_ae (p := fun j =>
    T.cost - T.support l z j + T.fee t z (j.m, j.n) ≤ T.c + ε)
  have rk := eventually_big.mp (T.path.slices (mul_pos hz hl).le i).2
  refine rk.mp ?_
  apply P.outer.filter.eventually_prod.mpr
  filter_upwards [(omega_div P hz).eventually (he z hz)] with m hm
  filter_upwards [hm] with n hn
  intro hr
  filter_upwards [hn] with ω h
  rw [show z * ((m : ℝ) / z) = m by field_simp] at h
  exact (add_le_add (T.support_le hl hz (ticket (m,n) ω) (hr ω).2) le_rfl).trans h

end Test
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
