module

public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.ArithmeticGeometry.Langlands.FF.B.LogTeich
import OAI.RingTheory.Langlands.LogBasic

/-!
# The logarithm and the period t
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology

open B

variable {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {I J : Region}

lemma near_one_of_sharp {x : Tilt p A} (hx : ‖x.sharp - 1‖ < 1) : ‖x - 1‖ < 1 := by
  have h1 : ‖x‖ ≤ 1 := by
    rw [← Tilt.norm_sharp, ← sub_add_cancel x.sharp 1]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.le (le_of_eq norm_one))
  have h2 : ‖x - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h1 (by simp))
  have h := Tilt.norm_sharp_add_sub_le (x - 1) 1
  rw [sub_add_cancel, map_one, norm_one, max_eq_right h2, mul_one, add_comm,
    ← sub_sub, norm_sub_rev] at h
  have h' := h.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h' hx)
  rwa [sub_add_cancel, Tilt.norm_sharp] at this

lemma theta_logTeich [Theory] [Theta] [Perfectoid p A] {x : Tilt p A} (hx : ‖x - 1‖ < 1) :
    theta p A (logTeich p .unit x) = pLog x.sharp := by
  rw [logTeich, map_pLog_of_summable _ continuous_theta (isUnit_natCast_of_algebra ℚ_[p])
    (summable_logTeich hx), theta_teich]

variable [NormedAlgebra (Cp p) A]

@[simp] lemma sharp_eps : (eps p A).sharp = 1 := by simp [eps]

@[simp] lemma norm_eps : ‖eps p A‖ = 1 := by rw [← Tilt.norm_sharp, sharp_eps, norm_one]

lemma eps_near : ‖eps p A - 1‖ < 1 := near_one_of_sharp (by simp)

lemma eps_cp : eps p (Cp p) = (Tilt.eps p).val := by
  ext; rfl

variable [Theory]

@[simp] lemma logTeich_eps : logTeich p I (eps p A) = t p A I := rfl

lemma gauss_mu_lt_one {s : ℝ} (hs : s ∈ I) : gauss s (mu p A I) < 1 :=
  gauss_teich_sub_one_lt eps_near hs

lemma norm_mu_lt_one [I.IsBounded] : ‖mu p A I‖ < 1 :=
  norm_teich_sub_one_lt eps_near

lemma summable_t' : Summable (pLogTerm (teich p I (eps p A))) :=
  summable_logTeich eps_near

lemma res_t' (h : J ≤ I) : res p _ h (t p A I) = t p A J :=
  res_logTeich eps_near

lemma phi_t' (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    phi p _ n h (t p A I) = ((p : ℚ_[p]) ^ n) • t p A J :=
  phi_logTeich eps_near

lemma theta_t' [Theta] [Perfectoid p A] : theta p A (t p A .unit) = 0 := by
  rw [← logTeich_eps, theta_logTeich eps_near, sharp_eps, pLog_one]

end OAI.ArithmeticGeometry.Langlands.FF
