module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.Mix.Incidence
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# Energy at a post ray minus pure width
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open scoped RealInnerProductSpace

variable {a : ℕ} {m j : ℚ}

namespace Post

variable (p : Post a)

private lemma expand_ray (m c : ℚ) :
    m • p.ray c = (m • p.sq - (m*c) • ((QMat.unitRow p.z).cross (QMat.unitRow p.u))) +
      (m*c^2) • (QMat.unitRow p.u).sq := by
  rw [ray, sq, QMat.sq_sub, QMat.sq_rat_smul]
  simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_mul, QMat.cross_smul, smul_sub,
    smul_add, smul_smul]
  abel

lemma ray_sub (c : ℚ) (h : m ≠ j) :
    m • p.ray c - j • p.sq =
    (m-j) • p.ray (m*c/(m-j)) + (-m*j/(m-j)*c^2) • (QMat.unitRow p.u).sq := by
  have h' := sub_ne_zero.mpr h
  have e : (m-j)*(m*c/(m-j))^2 + -m*j/(m-j)*c^2 = m*c^2 := by
    field_simp
    ring
  rw [expand_ray, expand_ray, mul_div_cancel₀ _ h']
  symm
  rw [add_assoc, ← add_smul, e, sub_smul]
  abel

private lemma width_u : (QMat.unitRow p.u).sq.Width p.fr.aux := by
  rw [QMat.sq_unitRow]
  exact (HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr p.u_mem)

lemma ok_ray_sub (c : ℚ) (h : j < m) : p.OK (m • p.ray c - j • p.sq) (m - j) := by
  rw [p.ray_sub c h.ne']
  exact (p.ok_ray _ (sub_pos.mpr h)).add_aux (p.width_u.rat_smul _)

lemma energy_ray_sub (c : ℚ) (h : j < m) :
    p.fr.energy (m • p.ray c - j • p.sq) = -(m:ℝ)*j/(m-j)*(c:ℝ)^2 := by
  rw [p.ray_sub c h.ne', (p.ok_ray _ (sub_pos.mpr h)).ok.energy_add_aux
    (p.width_u.rat_smul _).on, p.energy_ray _ (sub_pos.mpr h), zero_add,
    ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left, Frame.inner_sq_gram, u,
    Frame.unitRow_mul_incidence _ (show p.lane ∈ p.fr.slots from Finset.mem_singleton_self _),
    QMat.norm_unitRow, one_pow, mul_one]
  push_cast
  rfl

end Post

lemma semi_ray_sub {T : Tower} {W : Coh} (M : Mix T W a) [M.Energy]
    (p : Post a) (c : ℚ) (h : j < m) :
    W.Semi (M.obj p.fr (m • p.ray c - j • p.sq)) (-(m:ℝ)*j/(m-j)*(c:ℝ)^2) := by
  rw [← p.energy_ray_sub c h]
  exact M.semi (p.ok_ray_sub c h).ok

end OAI.NumberTheory.BSD.RADCOM.Mix
