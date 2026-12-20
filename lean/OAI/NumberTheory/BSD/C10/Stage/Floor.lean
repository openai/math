module

public import OAI.NumberTheory.BSD.C10.DSL.PConfig
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open scoped Quaternion Matrix Topology

private theorem intertwine_inv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : QHerm I} {B : QHerm J}
    (ha : A.PD) (hb : B.PD) {M : Matrix J I ℍ}
    (h : B.m * M = M * A.m) :
    (B⁻¹).m * M = M * (A⁻¹).m := by
  have h' := congrArg (fun N => (B⁻¹).m * N * (A⁻¹).m) h.symm
  rwa [← Matrix.mul_assoc _ B.m, hb.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ha.mul_inv, Matrix.mul_one] at h'

private theorem submatrix_of_intertwine {I J : Type*} [Fintype I] [Fintype J]
    {A : QHerm I} {B : QHerm J} {f : I ↪ J}
    (h : B.m * qpush f = qpush f * A.m) :
    B.submatrix f = A := by
  classical
  apply QHerm.ext
  rw [QHerm.submatrix_m, submatrix_eq_qpush, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, qpushH_mul_qpush f.injective, Matrix.one_mul]

theorem Pack.D_pd (p : Pack palette) : p.D.PD :=
  QHerm.pd_diagonal p.auxDiag_pos

theorem Pack.inv_D (p : Pack palette) :
    p.D⁻¹ = QHerm.diagonal p.auxDiag⁻¹ := by
  have h : p.auxDiag * p.auxDiag⁻¹ = 1 :=
    funext fun i => mul_inv_cancel₀ (p.auxDiag_pos i).ne'
  have h' : p.D.m * (QHerm.diagonal p.auxDiag⁻¹).m = 1 := by
    rw [Pack.D, ← QHerm.diagonal_mul, h, QHerm.diagonal_one, QHerm.one_m]
  apply QHerm.ext
  calc
    _ = (p.D⁻¹).m * 1 := (mul_one _).symm
    _ = _ := by rw [← h', ← mul_assoc, p.D_pd.inv_mul, one_mul]

namespace Pack.Hom
variable {p q : Pack palette}

theorem D_mul_qpush (f : p.Hom q) :
    q.D.m * qpush f.aux.emb = qpush f.aux.emb * p.D.m := by
  apply Matrix.ext
  intro i j
  rw [Pack.D, Pack.D, QHerm.diagonal_m, QHerm.diagonal_m,
    Matrix.diagonal_mul, Matrix.mul_diagonal, qpush_apply]
  split
  · subst i; rw [mul_one, one_mul, f.auxDiag_aux]
  · rw [mul_zero, zero_mul]

theorem inv_D_mul_qpush (f : p.Hom q) :
    (q.D⁻¹).m * qpush f.aux.emb = qpush f.aux.emb * (p.D⁻¹).m :=
  intertwine_inv p.D_pd q.D_pd f.D_mul_qpush

end Pack.Hom

namespace Config.Hom.Separated
variable {C D : Cfg} {f : C.Hom D}

theorem RH_mul_qpush (h : f.Separated) :
    D.Rᴴ * qpush f.anc = qpush f.aux.emb * C.Rᴴ := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    using congrArg Matrix.conjTranspose h.qpushH_mul_R

theorem precision_mul_qpush (h : f.Separated) :
    D.precision.m * qpush f.anc = qpush f.anc * C.precision.m := by
  unfold Config.precision
  simp only [QHerm.sub_m, QHerm.one_m, QHerm.cong_m, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [h.RH_mul_qpush, ← Matrix.mul_assoc (D.D⁻¹).m, f.pack.inv_D_mul_qpush,
    Matrix.mul_assoc, ← Matrix.mul_assoc D.R, f.R_mul_qpush]
  simp only [Matrix.mul_assoc]

theorem precision_submatrix (h : f.Separated) :
    D.precision.submatrix f.anc = C.precision :=
  submatrix_of_intertwine h.precision_mul_qpush

theorem precision_PD (h : f.Separated) (hD : D.precision.PD) :
    C.precision.PD :=
  h.precision_submatrix ▸ hD.submatrix f.anc.injective

end Config.Hom.Separated

namespace PConfig
variable {p q : PConfig}

theorem floor_pd (p : PConfig) : p.floor.PD :=
  p.good.inv

theorem isOpen_ok (p : PConfig) : IsOpen {X | p.OK X} :=
  QHerm.isOpen_pd.preimage (continuous_id'.sub continuous_const)

theorem OK.eventually {X} (h : p.OK X) : ∀ᶠ Y in 𝓝 X, p.OK Y :=
  p.isOpen_ok.mem_nhds h

theorem OK.mono {X Y} (h : p.OK X) (hxy : X ≤ Y) : p.OK Y :=
  QHerm.PD.mono h (sub_le_sub_right hxy _)

theorem OK.pd {X} (h : p.OK X) : X.PD := by
  simpa using QHerm.PD.add h p.floor_pd

namespace Emb

theorem floor_mul_qpush (f : p.Emb q) :
    q.floor.m * qpush f.anc = qpush f.anc * p.floor.m :=
  intertwine_inv p.good q.good f.sep.precision_mul_qpush

theorem floor_submatrix (f : p.Emb q) :
    q.floor.submatrix f.anc = p.floor :=
  submatrix_of_intertwine f.floor_mul_qpush

@[simp] theorem view_cov (f : p.Emb q) :
    f.view.cov = p.floor :=
  f.floor_submatrix

theorem ok_submatrix (f : p.Emb q) {X} (h : q.OK X) :
    p.OK (X.submatrix f.anc) := by
  rw [OK, ← f.floor_submatrix, ← QHerm.submatrix_sub]
  exact QHerm.PD.submatrix h f.anc.injective

end Emb
end PConfig

end OAI.NumberTheory.BSD.C10
