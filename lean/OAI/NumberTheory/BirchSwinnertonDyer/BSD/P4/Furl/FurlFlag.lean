module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlShear

/-! # Assembly of letter flags -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
open P3

variable (a : Letter) (p : Nat.Primes) (c : ℝ) (h : Change a p)

private lemma bound_upper (m : Margins p) (i j) :
    Sound ((cutoff p c ^ m.upper a).val * (basis a p c h).val i j) := by
  rw [basis, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Sound.sum
  intro k _
  rw [← mul_assoc]
  exact (phase_sound a p c m i k).mul (Sound.incl _)

private lemma bound_lower (m : Margins p) (i j) :
    Sound ((cutoff p c ^ (-m.lower a)).val * ((basis a p c h)⁻¹).val i j) := by
  rw [basis, mul_inv_rev, ← map_inv, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Sound.sum
  intro k _
  rw [mul_left_comm]
  exact (Sound.incl _).mul (phase_sound_inv a p c m k j)

private lemma degree_basis (hh : h.val.det = 1) :
    degree p (basis a p c h).val.det =
      -(Fintype.card a.ι * (a.mean p * Real.exp c)) := by
  rw [basis, Units.val_mul, Matrix.det_mul, ← degree_phase]
  congr 1
  refine Eq.trans ?_ (mul_one _)
  congr 1
  exact (((phasePeriod p 1).incl.map_det h.val).symm).trans (by rw [hh, map_one])

lemma Impl.exists_flag [LinearOrder a.ι] :
    ∃ h, Flag a p c (· < ·) h := by
  let : DecidableEq a.ι := a.ι.instDecidableEq
  obtain ⟨g,det,hg⟩ := shear_laurent (a.phaseEt p 1 c).val
  let B := basis a p c g
  change B.val.BlockTriangular id at hg
  have both := upper_mul_inverse B hg
  have unit (i) : IsUnit (B.val i i) := isUnit_iff_exists_inv.mpr ⟨_,both i⟩
  refine ⟨g,fun _ _ h => hg h,fun _ _ h => upper_inverse B hg h,?_,?_,?_⟩
  · intro m i
    have inv : IsUnit ((B⁻¹).val i i) :=
      isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans (both i)⟩
    have d := (bound_lower a p c g m i i).nonneg
    rw [degree_mul (Units.isUnit _) inv, degree_zpow, degree_cutoff,
      Int.cast_neg, neg_mul, add_comm, ← sub_eq_add_neg, sub_nonneg] at d
    refine d.trans_eq (eq_neg_of_add_eq_zero_right ?_)
    rw [← degree_mul (unit i) inv, both, degree_one]
  · intro m i
    have d := (bound_upper a p c g m i i).nonneg
    rw [degree_mul (Units.isUnit _) (unit i), degree_zpow, degree_cutoff] at d
    exact neg_le_iff_add_nonneg.mpr d
  · have d : degree p B.val.det = _ := degree_basis a p c g det
    rw [upper_det _ hg, degree_prod _ unit] at d
    rw [Finset.sum_neg_distrib, d, neg_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
