module
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import OAI.NumberTheory.BSD.C10.Sec.Matrix
public import OAI.NumberTheory.BSD.C09.Quaternion.Push

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Function
open scoped Quaternion Matrix

def Config.precision (C : Cfg) : QHerm C.A :=
  1 - C.D⁻¹.cong C.R

/-- A config hom admits a column retraction respecting auxiliary queries. -/
def Config.Hom.Split {C D : Cfg} (f : C.Hom D) : Prop :=
  ∃ L : Matrix C.A D.A ℍ,
    L * qpush f.anc = 1 ∧ L * D.R = C.R * (qpush f.aux.emb)ᴴ

theorem qpush_trans {A B C : Type} [Fintype B] (f : A ↪ B) (g : B ↪ C) :
    qpush (f.trans g) = qpush g * qpush f :=
  qpush_comp g f

namespace Config.Hom
variable {C D E : Cfg}

theorem R_mul_qpush (f : C.Hom D) :
    D.R * qpush f.aux.emb = qpush f.anc * C.R := by
  rw [mul_qpush]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.submatrix_apply, id_eq]
  by_cases hi : i ∈ Set.range f.anc
  · obtain ⟨i,rfl⟩ := hi
    rw [qpush_mul_apply f.anc.injective, f.R_in]
  · rw [qpush_mul_apply_of_notMem hi, f.R_out hi]

theorem Separated.qpushH_mul_R {f : C.Hom D} (s : f.Separated) :
    (qpush f.anc)ᴴ * D.R = C.R * (qpush f.aux.emb)ᴴ := by
  rw [qpushH_mul]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.submatrix_apply, id_eq]
  by_cases hj : j ∈ Set.range f.aux.emb
  · obtain ⟨j,rfl⟩ := hj
    rw [mul_qpushH_apply f.aux.emb.injective, f.R_in]
  · rw [mul_qpushH_apply_of_notMem hj, s.R_cross _ hj]

theorem Separated.split {f : C.Hom D} (s : f.Separated) : f.Split :=
  ⟨_, qpushH_mul_qpush f.anc.injective, s.qpushH_mul_R⟩

theorem Split.id (C : Cfg) : C.id.Split := (Separated.id C).split

theorem Split.trans {f : C.Hom D} {g : D.Hom E} (sf : f.Split) (sg : g.Split) :
    (f.trans g).Split := by
  obtain ⟨L,hL,hL'⟩ := sf
  obtain ⟨M,hM,hM'⟩ := sg
  refine ⟨L * M, ?_, ?_⟩
  · rw [trans_anc, qpush_trans, Matrix.mul_assoc, ← Matrix.mul_assoc M,
      hM, Matrix.one_mul, hL]
  · rw [Matrix.mul_assoc, hM', ← Matrix.mul_assoc, hL', Matrix.mul_assoc,
      trans_pack, Pack.Hom.trans_aux, Listd.Hom.trans_emb, qpush_trans, Matrix.conjTranspose_mul]

end Config.Hom

/-- A positive configuration of permanent auxiliary columns. -/
@[ext] structure PConfig where
  cfg : Cfg
  pure : cfg.Pure
  good : cfg.precision.PD

namespace PConfig
variable (p q : PConfig)

abbrev A := p.cfg.A

/-- Minimal covariance (intrinsic). -/
def floor : QHerm p.A := p.cfg.precision⁻¹

/-- The open cone above the floor. -/
def OK (X : QHerm p.A) : Prop := (X - p.floor).PD

/-- Block extension. -/
@[ext] structure Emb where
  hom : p.cfg.Hom q.cfg
  sep : hom.Separated

/-- Extension with hidden columns. -/
@[ext] structure View where
  hom : p.cfg.Hom q.cfg
  split : hom.Split

variable {p q} {r s : PConfig}

namespace Emb

abbrev anc (f : p.Emb q) := f.hom.anc

def id (p : PConfig) : p.Emb p := ⟨p.cfg.id, .id _⟩

def trans (f : p.Emb q) (g : q.Emb r) : p.Emb r :=
  ⟨f.hom.trans g.hom, f.sep.trans g.sep⟩

@[simp] theorem id_hom (p : PConfig) : (id p).hom = p.cfg.id := rfl
@[simp] theorem id_anc (p : PConfig) : (id p).anc = Embedding.refl _ := rfl

@[simp] theorem trans_hom (f : p.Emb q) (g : q.Emb r) :
    (f.trans g).hom = f.hom.trans g.hom := rfl
@[simp] theorem trans_anc (f : p.Emb q) (g : q.Emb r) :
    (f.trans g).anc = f.anc.trans g.anc := rfl

@[simp] theorem id_trans (f : p.Emb q) : (id p).trans f = f := rfl
@[simp] theorem trans_id (f : p.Emb q) : f.trans (id q) = f := rfl

theorem trans_assoc (f : p.Emb q) (g : q.Emb r) (h : r.Emb s) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

end Emb

namespace View

abbrev anc (f : p.View q) := f.hom.anc

def id (p : PConfig) : p.View p := ⟨p.cfg.id, .id _⟩

def trans (f : p.View q) (g : q.View r) : p.View r :=
  ⟨f.hom.trans g.hom, f.split.trans g.split⟩

@[simp] theorem id_hom (p : PConfig) : (id p).hom = p.cfg.id := rfl
@[simp] theorem id_anc (p : PConfig) : (id p).anc = Embedding.refl _ := rfl

@[simp] theorem trans_hom (f : p.View q) (g : q.View r) :
    (f.trans g).hom = f.hom.trans g.hom := rfl
@[simp] theorem trans_anc (f : p.View q) (g : q.View r) :
    (f.trans g).anc = f.anc.trans g.anc := rfl

@[simp] theorem id_trans (f : p.View q) : (id p).trans f = f := rfl
@[simp] theorem trans_id (f : p.View q) : f.trans (id q) = f := rfl

theorem trans_assoc (f : p.View q) (g : q.View r) (h : r.View s) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

end View

namespace Emb

def view (i : p.Emb q) : p.View q := ⟨i.hom, i.sep.split⟩

@[simp] theorem view_hom (i : p.Emb q) : i.view.hom = i.hom := rfl
@[simp] theorem view_anc (i : p.Emb q) : i.view.anc = i.anc := rfl
@[simp] theorem id_view (p : PConfig) : (id p).view = .id _ := rfl
@[simp] theorem trans_view (i : p.Emb q) (j : q.Emb r) :
    (i.trans j).view = i.view.trans j.view := rfl

end Emb

/-- Covariance realized by the view. -/
def View.cov (v : p.View q) : QHerm p.A := q.floor.submatrix v.anc

@[simp] theorem View.id_cov (p : PConfig) : (id p).cov = p.floor := rfl

theorem View.trans_cov (v : p.View q) (w : q.View r) :
    (v.trans w).cov = w.cov.submatrix v.anc := rfl

/-- A hidden model of a specified covariance. -/
structure Model (p : PConfig) (X : QHerm p.A) where
  q : PConfig
  view : p.View q
  cov : view.cov = X

end PConfig

/-- Queries for the complementary groups of a face. -/
def Face.queries {C D : Cfg} {s : Pack palette} (f : Face C D s) :
    Matrix C.A s.Row ℍ := D.queries.submatrix f.anc f.rest.row

/-- Residual form for the complementary groups against specified covariance. -/
def Face.res {C D : Cfg} {s : Pack palette} (f : Face C D s) (X : QHerm C.A) :
    QHerm s.Row := QHerm.diagonal s.diag - X.cong f.queriesᴴ

/-- Auxiliary queries. -/
structure AuxList (A : Idx) where
  aux : Listd AuxGroup
  emb : ∀ i, (aux.g i).supp ↪ A

namespace AuxList
variable {A B : Idx} (s : AuxList A)

abbrev pack : Pack palette := .ofAux _ s.aux
abbrev cfg : Cfg := .ofAux _ A s.aux s.emb

abbrev R : Matrix A s.aux.ix ℍ := s.cfg.R
abbrev D : QHerm s.aux.ix := s.pack.D

/-- Residual form. -/
def res (X : QHerm A) : QHerm s.aux.ix := s.D - X.cong s.Rᴴ

/-- Updating covariance. -/
def up (X : QHerm A) : QHerm A := X + (s.res X)⁻¹.cong (X.m * s.R)

@[implicit_reducible] def push (B : Idx) (f : A ↪ B) : AuxList B :=
  ⟨s.aux, fun i => (s.emb i).trans f⟩

theorem push_push {C : Idx} (f : A ↪ B) (g : B ↪ C) :
    (s.push B f).push C g = s.push C (f.trans g) := rfl

theorem push_R (f : A ↪ B) :
    (s.push B f).R = qpush f * s.R := by
  have h : (show Matrix B s.aux.ix ℍ from (s.push B f).R) * qpush (id : s.aux.ix → _) = qpush f * s.R :=
    (s.cfg.pushHom B f).R_mul_qpush
  rwa [qpush_id, Matrix.mul_one] at h

theorem push_D (f : A ↪ B) :
    (s.push B f).D = s.D := rfl

theorem res_push (f : A ↪ B) (X : QHerm B) :
    (s.push B f).res X = s.res (X.submatrix f) := by
  unfold res
  rw [push_R, push_D]
  apply congrArg (s.D - ·)
  apply QHerm.ext
  simp only [QHerm.cong_m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    QHerm.submatrix_m, submatrix_eq_qpush, Matrix.mul_assoc]

theorem up_push (f : A ↪ B) (X : QHerm B) :
    ((s.push B f).up X).submatrix f = s.up (X.submatrix f) := by
  unfold up
  rw [res_push, push_R]
  apply QHerm.ext
  simp only [QHerm.submatrix_m, QHerm.add_m, QHerm.cong_m, submatrix_eq_qpush,
    Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Construct an arbitrary query matrix and positive diagonal. -/
@[implicit_reducible] def ofMatrix (A I : Idx) (R : Matrix A I ℍ)
    (d : I → ℝ) (h : ∀ i, 0 < d i) : AuxList A :=
  ⟨⟨I, fun i => ⟨_, fun k => R ((Fintype.equivFin A).symm k) i, d i, h i⟩⟩,
    fun _ => (Fintype.equivFin A).symm.toEmbedding⟩

@[simp] theorem ofMatrix_R (A I : Idx) (R : Matrix A I ℍ)
    (d : I → ℝ) (h : ∀ i, 0 < d i) :
    (ofMatrix A I R d h).R = R := by
  refine Matrix.ext fun a i => ?_
  obtain ⟨k,rfl⟩ := (Fintype.equivFin A).symm.surjective a
  exact (ofMatrix A I R d h).cfg.R_in i k

@[simp] theorem ofMatrix_D (A I : Idx) (R : Matrix A I ℍ)
    (d : I → ℝ) (h : ∀ i, 0 < d i) :
    (ofMatrix A I R d h).D = QHerm.diagonal d := rfl

end AuxList

namespace PConfig

/-- A list of columns installable on a PConfig. -/
structure Install (p : PConfig) extends AuxList p.A where
  post_good : (p.cfg.addAux aux emb).precision.PD

namespace Install
variable {p : PConfig} (i : p.Install)

/-- Result of installation. -/
@[implicit_reducible] def post : PConfig :=
  ⟨p.cfg.addAux i.aux i.emb, p.pure, i.post_good⟩

def face : Face p.cfg i.post.cfg i.pack :=
  p.cfg.addAuxFace i.aux i.emb

end Install
end PConfig

end OAI.NumberTheory.BSD.C10
