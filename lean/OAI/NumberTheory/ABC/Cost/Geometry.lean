module

public import OAI.NumberTheory.ABC.Cost.Scene
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Price widths (ABC §§11–12)

We get exact width increment when adding L to A,M,T. We will pay this
full increment for copying from A,M to L, so the available bonus after
paying is exactly the triangle width of A,M,T.

The manuscript (§11) takes horizontal LM length `1/100`, bounds how
far L is from AM using a detour-length inequality, and pays twice this
increment (the detour length itself). Here the sharpened copying
argument (see `Copy`) lets us use length 1.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Scene

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace

variable (s : Scene)

/-- Denote by h_S the support function of S. We have
`h_LAMT + h_AM = h_TAM + h_LAM`: in directions with nonnegative
horizontal coordinate, L is dominated by M; for nonpositive
horizontal coordinate, T is dominated by A. -/
private lemma support_identity (v : Plane) :
    Cap.support s.sites v + Cap.support {s.A, s.M} v =
    Cap.support {s.A, s.M, s.T} v + Cap.support {s.A, s.M, s.L} v := by
  rw [show s.sites = {s.L, s.T, s.A, s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A, s.M, s.T} : Finset Plane) = {s.T, s.A, s.M} by ext; simp; tauto]
  rw [show ({s.A, s.M, s.L} : Finset Plane) = {s.L, s.A, s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv|hv
  · have hl : ⟪s.L, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [L, M, pt, PiLp.inner_apply, Fin.sum_univ_two, hv]
    rw [max_eq_right (hl.trans (le_max_right ..)), max_eq_right hl]
  · have ht : ⟪s.T, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [T, A, pt, PiLp.inner_apply, Fin.sum_univ_two]
      linarith only [hv, mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
    rw [max_eq_right ht, add_comm]

private lemma width_identity :
    width s.sites + dist s.A s.M =
    width {s.A, s.M, s.T} + width {s.A, s.M, s.L} := by
  rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))

/-- Adding L to A,M,T gains the semiperimeter increment
along AM. -/
public lemma width_increment :
    width s.sites = width {s.A, s.M, s.T} +
      (dist s.A s.L + dist s.M s.L - dist s.A s.M) / 2 := by
  linarith only [s.width_identity, dist_comm s.L s.A,
    show width {s.A, s.M, s.L} = (dist s.A s.M + dist s.M s.L + dist s.L s.A) / 2
      from width_triangle ..]

public lemma width_eq_perimeter :
    width s.sites = (dist s.A s.L + 1 + dist s.M s.T + dist s.A s.T) / 2 := by
  rw [width_increment, width_triangle, perim3, dist_comm s.M s.L,
      dist_comm s.T s.A, dist_LM]
  ring

/-- Full width upper bound, sufficient for coarse sum losses. -/
public lemma width_upper : width s.sites ≤ dist s.A s.T + s.t ^ 2 := by
  rw [width_eq_perimeter, dist_AT]
  linarith only [s.al.2, s.mt', sq_nonneg s.t,
    mul_le_mul_of_nonneg_left s.gone s.mt.1]

/-- Partial bonus coefficient lower bound; the excess over AT
is crucial. -/
public lemma width_lower :
    dist s.A s.T + s.t ^ 2 / 10 ≤ width {s.A, s.M, s.T} := by
  rw [width_triangle, perim3, dist_comm s.T s.A, dist_AT]
  linarith only [s.mt.1, s.am]

end OAI.NumberTheory.ABC.Cost.Scene
