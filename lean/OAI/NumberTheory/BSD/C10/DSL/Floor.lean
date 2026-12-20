module
public import OAI.NumberTheory.BSD.C10.Stage.Floor
public import OAI.NumberTheory.BSD.C10.DSL.Residual
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Function
open scoped Quaternion Matrix

variable {c d : Cfg} {r : Pack palette}

namespace Pack.Partitioned
variable {p q : Pack palette} {i : p.Hom r} {j : q.Hom r}

theorem inv_D (s : Pack.Partitioned i j) :
    r.D⁻¹ = p.D⁻¹.cong (qpush i.aux.emb) + q.D⁻¹.cong (qpush j.aux.emb) := by
  apply QHerm.ext
  rw [QHerm.add_m, QHerm.cong_m, QHerm.cong_m,
    ← i.inv_D_mul_qpush, ← j.inv_D_mul_qpush,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
    s.aux.qpush_complete, Matrix.mul_one]

end Pack.Partitioned

namespace Face
variable (f : Face c d r)

theorem precision_submatrix :
    d.precision.submatrix f.anc =
      c.precision - f.auxList.D⁻¹.cong f.auxList.R := by
  unfold Config.precision
  rw [QHerm.submatrix_sub, QHerm.submatrix_one _ f.anc.injective, sub_sub,
    f.partitioned.inv_D, QHerm.cong_add, QHerm.cong_cong, QHerm.cong_cong,
    f.toHom.R_mul_qpush, f.R_mul_qpush_rest,
    ← QHerm.cong_cong, ← QHerm.cong_cong, ← QHerm.cong_add]
  apply congrArg (1 - ·)
  apply QHerm.ext
  rw [QHerm.submatrix_m, QHerm.cong_m, submatrix_eq_qpush,
    Matrix.mul_assoc, Matrix.mul_assoc _ (qpush _)ᴴ,
    f.qpush_isometry, Matrix.mul_one, ← Matrix.mul_assoc, f.qpush_isometry,
    Matrix.one_mul]
  rfl

theorem precision_submatrix_bound :
    d.precision.submatrix f.anc ≤ c.precision := by
  rw [f.precision_submatrix]
  exact sub_le_self _ (QHerm.cong_nonneg r.D_pd.inv.nonneg _)

end Face

namespace Config

theorem precision_addAux (c : Cfg) (s : AuxList c.A) :
    (c.addAux s.aux s.emb).precision = c.precision - s.D⁻¹.cong s.R := by
  have h := (c.addAuxFace s.aux s.emb).precision_submatrix
  rw [addAuxFace_R] at h
  exact h

theorem precision_le_one (c : Cfg) : c.precision ≤ 1 :=
  sub_le_self _ (QHerm.cong_nonneg c.D_pd.inv.nonneg _)

namespace Hom

@[implicit_reducible] def extras (f : c.Hom d) :
    Face (c.push d.A f.anc) d f.pack.compl where
  pack := f.pack
  anc := Embedding.refl d.A
  auxEmb := f.auxEmb
  ordEmb := f.ordEmb
  surj x := ⟨x,rfl⟩
  rest := f.pack.incl
  auxPartition := f.aux.partition
  ordPartition := f.ord.partition

theorem trans_extras (f : c.Hom d) :
    (c.pushHom d.A f.anc).trans f.extras.toHom = f := rfl

theorem precision_le (f : c.Hom d) : d.precision ≤ (c.push d.A f.anc).precision :=
  f.extras.precision_submatrix_bound

theorem precision_submatrix_le (f : c.Hom d) :
    d.precision.submatrix f.anc ≤ c.precision :=
  (QHerm.submatrix_le f.precision_le f.anc).trans_eq
    (c.pushHom_separated d.A f.anc).precision_submatrix

theorem pd_precision (f : c.Hom d) (hd : d.precision.PD) :
    c.precision.PD :=
  (hd.submatrix f.anc.injective).mono f.precision_submatrix_le

end Hom
end Config

namespace PConfig

@[implicit_reducible] def ofHom (q : PConfig) (f : c.Hom q.cfg) : PConfig :=
  ⟨c, f.pure q.pure, f.pd_precision q.good⟩

variable (p q : PConfig)

theorem one_le_floor : 1 ≤ p.floor := by
  have h : (1 : QHerm p.A)⁻¹ = 1 := by apply QHerm.ext; simp [QHerm.inv_m]
  rw [← h]
  exact QHerm.inv_anti p.good p.cfg.precision_le_one

theorem floor_le (f : p.cfg.Hom q.cfg) : p.floor ≤ q.floor.submatrix f.anc :=
  let i : p.Emb (q.ofHom f.extras.toHom) := ⟨_, p.cfg.pushHom_separated _ _⟩
  i.floor_submatrix.symm.trans_le (QHerm.submatrix_le (QHerm.inv_anti q.good f.precision_le) _)

variable {p q}

/-- Restriction along an arbitrary hom. -/
theorem OK.submatrix {Y : QHerm q.A} (h : q.OK Y) (p : PConfig)
    (f : p.cfg.Hom q.cfg) : p.OK (Y.submatrix f.anc) := by
  have h' := QHerm.PD.submatrix h f.anc.injective
  rw [QHerm.submatrix_sub] at h'
  exact h'.mono (sub_le_sub_left (p.floor_le q f) _)

namespace View
variable (v : p.View q)

theorem cov_pd : v.cov.PD := q.floor_pd.submatrix v.anc.injective

theorem floor_le_cov : p.floor ≤ v.cov := p.floor_le q v.hom

theorem ok_submatrix {Y : QHerm q.A} (h : q.OK Y) : p.OK (Y.submatrix v.anc) :=
  h.submatrix p v.hom

end View
end PConfig
end OAI.NumberTheory.BSD.C10
