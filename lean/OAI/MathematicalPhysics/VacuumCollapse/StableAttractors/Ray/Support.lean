module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Support function of a section of the velocity cone

At a fixed temporal metric, the spatial parts of slice-normalized
future velocities form a convex body with support function given by the
massless Hamiltonian. Here we bound and attain; these statements are
useful e.g. for the eikonal inequality and barrier arguments.
See also `Ray.Convex` for a converse and strict convexity.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

variable {n : ℕ} {g : Mat (n+1)} {μ : ℝ} {p : X n} {q v : X (n+1)}

variable (hg : Temporal g)
include hg

lemma clock_mul (hr : 0 < radicand g μ p) :
    clock g μ p * vel g μ p 0 = 1 := /-impl-/ by
  rw [clock_eq hg, inv_mul_cancel₀ (vel_pos hg hr).ne']

lemma bil_test (μ : ℝ) (p : X n) (v : X (n+1)) :
    g.bil (vel g μ p) v = p ⬝ᵥ v.tail - ham g μ p * v 0 := /-impl-/ by
  rw [vel, hg.isMetric.bil_inv_mv_left, X.dot_tail, cov, X.cons_zero, X.tail_cons,
    neg_mul, add_comm, ← sub_eq_add_neg]

lemma tail_support (p : X n) (hv : Future g dtCov v) :
    p ⬝ᵥ v.tail ≤ ham g 0 p * v 0 := /-impl-/ by
  rw [← sub_nonpos, ← bil_test hg]
  exact hg.bil_nonpos (future_vel hg le_rfl p) hv

lemma tail_attain (hr : 0 < radicand g μ p) :
    p ⬝ᵥ (clock g μ p • vel g μ p).tail = ham g μ p - clock g μ p * μ := /-impl-/ by
  have h := (bil_test hg μ p (clock g μ p • vel g μ p)).symm
  rw [Mat.bil_smul_right, bil_vel hg hr.le, Pi.smul_apply, smul_eq_mul, clock_mul hg hr,
    mul_one, smul_eq_mul, mul_neg] at h
  exact sub_eq_iff_eq_add'.mp h

lemma ham_bound (q : X (n+1)) (hv : Future g dtCov v) :
    q ⬝ᵥ v ≤ (q 0 + ham g 0 q.tail) * v 0 := /-impl-/ by
  rw [X.dot_tail, add_mul]
  exact add_le_add le_rfl (tail_support hg _ hv)

lemma ham_max (hn : q.tail ≠ 0) :
    let u := clock g 0 q.tail • vel g 0 q.tail
    u 0 = 1 ∧ Lightlike g dtCov u ∧ q ⬝ᵥ u = q 0 + ham g 0 q.tail := /-impl-/ by
  intro u
  have hr := (radicand_zero_pos hg).mpr hn
  have e : u 0 = 1 := clock_mul hg hr
  refine ⟨e, (lightlike_vel hg hn).smul (clock_pos hg hr), ?_⟩
  rw [X.dot_tail, e, mul_one]
  unfold u
  rw [tail_attain hg hr, mul_zero, sub_zero]

lemma ham_zero (h : Lightlike g dtCov (g.inv.mv q)) :
    q.tail ≠ 0 ∧ q 0 + ham g 0 q.tail = 0 := /-impl-/ by
  obtain ⟨b, e⟩ := h
  rw [hg.isMetric.bil_inv_mv, ← neg_zero] at b
  rw [dtCov_dot] at e
  refine ⟨(radicand_zero_pos hg).mp (radicand_tail_pos hg b e.ne'), ?_⟩
  have a := congrFun (cov_tail hg b e.le) 0
  rw [cov, X.cons_zero] at a
  exact eq_neg_iff_add_eq_zero.mp a.symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
