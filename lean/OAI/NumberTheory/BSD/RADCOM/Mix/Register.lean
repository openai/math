module
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.ElimOrder
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic

/-!
# Neutral mixed objects

At zero energy, mixed bundles are registers. Examples: pure markers and
positive rational multiples of a post ray.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

lemma HMat.PosDefOn.elimOn_eq_zero_of_mul {ι : Type} {s : Finset ι} {A : HMat ι}
    (ha : A.PosDefOn s) (L : QMat ι s)
    (h : L * QMat.pick s * A.mat = A.mat) :
    A.elimOn s = 0 := by
  have e : L * QMat.pick s * (A.elimOn s).mat = (A.elimOn s).mat := by
    rw [elimOn_eq_schur, mat_schur]
    qmat [h]
  exact HMat.ext (by rw [← e, QMat.mul_assoc, ha.pick_mul_elimOn, QMat.mul_zero]; rfl)

namespace Mix

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ}

lemma Frame.OK.energy_eq_zero (h : b.OK Q) (hq : Q.On b.mark) :
    b.energy Q = 0 := by rw [Frame.energy, h.pd.elimOn_eq_zero hq, inner_zero_left]

lemma Post.elimOn_ray (p : Post a) (c : ℚ) {w : ℚ} (h : 0 < w) :
    (w • p.ray c).elimOn p.fr.mark = 0 := by
  let v := QMat.unitRow p.z - c • QMat.unitRow p.u
  let u := QMat.unitRow (⟨p.z,p.z_mem⟩ : p.fr.mark)
  have hu : u * QMat.pick p.fr.mark * v.adj = 1 := by
    rw [QMat.mul_assoc]
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    unfold u
    rw [QMat.unitRow_mul_apply, QMat.pick_mul_apply, QMat.adj_apply]
    simp [v, QMat.unitRow_apply, QMat.one_apply]
  apply (p.ok_ray c h).ok.pd.elimOn_eq_zero_of_mul (v.adj * u)
  rw [show p.ray c = v.sq from rfl, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_smul,
    HMat.mat_sq, QMat.mul_smul]
  qmat [hu]

lemma Post.energy_ray (p : Post a) (c : ℚ) {w : ℚ} (h : 0 < w) :
    p.fr.energy (w • p.ray c) = 0 := by
  rw [Frame.energy, p.elimOn_ray c h, inner_zero_left]

variable {T : Tower} {W : Coh} (M : Mix T W a) [M.Energy]

lemma rank_pos (h : b.OK Q) : 0 < W.r (M.obj b Q) := by
  rw [M.rank h]
  exact h.pd.restr.det_pos

lemma register (h : b.OK Q) (he : b.energy Q = 0) :
    W.Register (M.obj b Q) := by
  refine ⟨?_, M.rank_pos h⟩
  rw [Coh.Neutral, ← he]
  exact M.semi h

lemma register_marker (h : b.OK Q) (hq : Q.On b.mark) :
    W.Register (M.obj b Q) :=
  M.register h (h.energy_eq_zero hq)

lemma register_ray (p : Post a) (c : ℚ) {w : ℚ} (h : 0 < w) :
    W.Register (M.obj p.fr (w • p.ray c)) :=
  M.register (p.ok_ray c h).ok (p.energy_ray c h)

lemma register_sq (p : Post a) {w : ℚ} (h : 0 < w) :
    W.Register (M.obj p.fr (w • p.sq)) := by
  simpa only [p.ray_zero] using M.register_ray p 0 h

end Mix
end OAI.NumberTheory.BSD.RADCOM
