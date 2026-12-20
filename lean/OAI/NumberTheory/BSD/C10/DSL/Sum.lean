module
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

set_option autoImplicit false
open Function
open scoped Quaternion Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

theorem qpush_sumMap {A B C D : Type*} (f : A ↪ C) (g : B ↪ D) :
    qpush (f.sumMap g) = Matrix.fromBlocks (qpush f) 0 0 (qpush g) := by
  classical
  ext (i|i) (j|j) : 1 <;> simp [qpush_apply]

private theorem invBlk {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : QHerm A} {Y : QHerm B} (hx : X.PD) (hy : Y.PD) :
    (X.block 0 Y)⁻¹ = X⁻¹.block 0 Y⁻¹ := by
  apply QHerm.ext
  apply (QHerm.block_zero_pd.mpr ⟨hx, hy⟩).isUnit.mul_left_cancel
  rw [(QHerm.block_zero_pd.mpr ⟨hx, hy⟩).mul_inv]
  simp [Matrix.fromBlocks_multiply, hx.mul_inv, hy.mul_inv, Matrix.fromBlocks_one]

namespace Config

variable (C D : Cfg)

theorem D_sum : (C.sum D).D = C.D.block 0 D.D := by
  rw [Pack.D, Pack.D, Pack.D, QHerm.block_diagonal]
  congr 1
  funext j
  rcases j with j|j <;> rfl

theorem R_sum : (C.sum D).R = Matrix.fromBlocks C.R 0 0 D.R := by
  ext (i|i) (j|j) : 1
  · exact (C.inl D).R_in i j
  · exact (C.inr D).R_out (by rintro ⟨_,h⟩; exact Sum.inr_ne_inl h) j
  · exact (C.inl D).R_out (by rintro ⟨_,h⟩; exact Sum.inl_ne_inr h) j
  · exact (C.inr D).R_in i j

private theorem congBlk {A B I J : Type} [Fintype A] [Fintype B]
    (X : QHerm A) (Y : QHerm B) (U : Matrix I A ℍ) (V : Matrix J B ℍ) :
    (X.block 0 Y).cong (Matrix.fromBlocks U 0 0 V) = (X.cong U).block 0 (Y.cong V) := by
  apply QHerm.ext
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]

theorem precision_sum :
    (C.sum D).precision = C.precision.block 0 D.precision := by
  have h (E : Cfg) : E.D.PD := QHerm.pd_diagonal E.auxDiag_pos
  rw [precision, precision, precision, D_sum, R_sum, invBlk (h C) (h D), congBlk,
    ← QHerm.block_one, ← QHerm.block_sub, sub_zero]

@[simp]
theorem precision_blank (A : Idx) : (blank palette A).precision = 1 := by
  have h : (blank palette A).R = 0 := Matrix.ext fun _ j => Empty.elim j
  apply QHerm.ext
  simp [precision, h]

theorem Hom.Split.sum {C D E F : Cfg} {f : C.Hom E} {g : D.Hom F}
    (hf : f.Split) (hg : g.Split) : (f.sum g).Split := by
  obtain ⟨L,hL,hL'⟩ := hf
  obtain ⟨M,hM,hM'⟩ := hg
  refine ⟨Matrix.fromBlocks L 0 0 M, ?_, ?_⟩
  · rw [Hom.sum_anc, qpush_sumMap, Matrix.fromBlocks_multiply]
    simp [hL,hM, Matrix.fromBlocks_one]
  · have h : (f.sum g).aux.emb = f.aux.emb.sumMap g.aux.emb := rfl
    rw [R_sum, R_sum, h, qpush_sumMap, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hL', hM']

end Config

namespace PConfig

variable (p q : PConfig)

/-- Disjoint sum. -/
@[instance_reducible]
def sum : PConfig where
  cfg := p.cfg.sum q.cfg
  pure := ⟨Sum.elim p.pure.false q.pure.false⟩
  good := by
    rw [Config.precision_sum]
    exact QHerm.block_zero_pd.mpr ⟨p.good, q.good⟩

theorem sum_cfg : (p.sum q).cfg = p.cfg.sum q.cfg := rfl

theorem floor_sum : (p.sum q).floor = p.floor.block 0 q.floor := by
  change (p.cfg.sum q.cfg).precision⁻¹ = _
  rw [Config.precision_sum, invBlk p.good q.good]
  rfl

theorem ok_sum {X : QHerm p.A} {Y : QHerm q.A} :
    (p.sum q).OK (X.block 0 Y) ↔ p.OK X ∧ q.OK Y := by
  rw [OK, floor_sum, ← QHerm.block_sub, sub_zero, QHerm.block_zero_pd]
  rfl

theorem OK.sum {p q : PConfig} {X : QHerm p.A} {Y : QHerm q.A}
    (hX : p.OK X) (hY : q.OK Y) : (p.sum q).OK (X.block 0 Y) :=
  (p.ok_sum q).mpr ⟨hX,hY⟩

def inl : p.Emb (p.sum q) :=
  ⟨p.cfg.inl q.cfg, p.cfg.inl_separated q.cfg⟩

def inr : q.Emb (p.sum q) :=
  ⟨p.cfg.inr q.cfg, p.cfg.inr_separated q.cfg⟩

@[simp] theorem inl_hom : (p.inl q).hom = p.cfg.inl q.cfg := rfl
@[simp] theorem inl_anc : (p.inl q).anc = Embedding.inl := rfl
@[simp] theorem inr_hom : (p.inr q).hom = p.cfg.inr q.cfg := rfl
@[simp] theorem inr_anc : (p.inr q).anc = Embedding.inr := rfl

variable {p q} {p' q' p'' q'' : PConfig}

namespace Emb

variable (f : p.Emb p') (g : q.Emb q')

def sum : (p.sum q).Emb (p'.sum q') :=
  ⟨f.hom.sum g.hom, f.sep.sum g.sep⟩

@[simp] theorem sum_hom : (f.sum g).hom = f.hom.sum g.hom := rfl

@[simp] theorem sum_anc : (f.sum g).anc = f.anc.sumMap g.anc := rfl

@[simp] theorem inl_trans_sum : (p.inl q).trans (f.sum g) = f.trans (p'.inl q') := rfl
@[simp] theorem inr_trans_sum : (p.inr q).trans (f.sum g) = g.trans (p'.inr q') := rfl

theorem sum_trans (k : p'.Emb p'') (l : q'.Emb q'') :
    (f.sum g).trans (k.sum l) = (f.trans k).sum (g.trans l) :=
  Emb.ext (Config.Hom.sum_trans ..)

@[simp] theorem sum_id (p q : PConfig) : (id p).sum (id q) = id (p.sum q) :=
  Emb.ext (Config.Hom.sum_id ..)

end Emb

namespace View

variable (f : p.View p') (g : q.View q')

def sum : (p.sum q).View (p'.sum q') :=
  ⟨f.hom.sum g.hom, f.split.sum g.split⟩

@[simp] theorem sum_hom : (f.sum g).hom = f.hom.sum g.hom := rfl

@[simp] theorem sum_anc : (f.sum g).anc = f.anc.sumMap g.anc := rfl

@[simp] theorem inl_trans_sum : (p.inl q).view.trans (f.sum g) = f.trans (p'.inl q').view := rfl
@[simp] theorem inr_trans_sum : (p.inr q).view.trans (f.sum g) = g.trans (p'.inr q').view := rfl

theorem sum_trans (k : p'.View p'') (l : q'.View q'') :
    (f.sum g).trans (k.sum l) = (f.trans k).sum (g.trans l) :=
  View.ext (Config.Hom.sum_trans ..)

@[simp] theorem sum_id (p q : PConfig) : (id p).sum (id q) = id (p.sum q) :=
  View.ext (Config.Hom.sum_id ..)

end View


theorem View.sum_cov (f : p.View p') (g : q.View q') :
    (f.sum g).cov = f.cov.block 0 g.cov := by
  rw [cov, floor_sum, sum_anc]
  ext (i|i) (j|j) : 2 <;> rfl

@[simp] theorem Emb.sum_view (f : p.Emb p') (g : q.Emb q') :
    (f.sum g).view = f.view.sum g.view := rfl

@[implicit_reducible]
def Model.sum {X : QHerm p.A} {Y : QHerm q.A} (m : p.Model X) (n : q.Model Y) :
    (p.sum q).Model (X.block 0 Y) :=
  ⟨m.q.sum n.q, m.view.sum n.view, by rw [View.sum_cov, m.cov, n.cov]⟩

variable (p)

/-- No groups. -/
@[instance_reducible]
def blank (B : Idx) : PConfig :=
  ⟨.blank palette B, ⟨Empty.elim⟩, by rw [Config.precision_blank]; exact QHerm.pd_one⟩

theorem blank_cfg (B : Idx) : (blank B).cfg = .blank palette B := rfl

@[simp]
theorem floor_blank (B : Idx) : (blank B).floor = 1 := by
  change (Config.blank palette B).precision⁻¹ = 1
  rw [Config.precision_blank]
  apply QHerm.ext
  simp [QHerm.inv_m]

/-- Introduce bare anchors. -/
@[instance_reducible]
def grow (B : Idx) : PConfig := p.sum (blank B)

theorem floor_grow (B : Idx) : (p.grow B).floor = p.floor.block 0 1 := by
  change (p.sum (blank B)).floor = _
  rw [floor_sum, floor_blank]

def toGrow (B : Idx) : p.Emb (p.grow B) := p.inl (blank B)

@[simp]
theorem toGrow_hom (B : Idx) :
    (p.toGrow B).hom = p.cfg.inl (.blank palette B) := rfl

@[simp]
theorem toGrow_anc (B : Idx) : (p.toGrow B).anc = Embedding.inl := rfl

end PConfig
end OAI.NumberTheory.BSD.C10
