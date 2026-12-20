module
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
public import OAI.NumberTheory.BSD.C10.DSL.Decompose

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Function
open scoped Quaternion Matrix

namespace Partition

variable {ι κ δ : Type} {i : ι ↪ δ} {j : κ ↪ δ}

theorem qpush_orth [Fintype δ] (s : Partition i j) :
    (qpush i)ᴴ * qpush j = 0 :=
  qpushH_mul_qpush_of_disjoint s.disjoint

theorem qpush_complete [Fintype ι] [Fintype κ] [DecidableEq δ] (s : Partition i j) :
    qpush i * (qpush i)ᴴ + qpush j * (qpush j)ᴴ = 1 :=
  BSD.qpush_complete i.injective j.injective s.disjoint s.cover

theorem ext_mul_qpush [Fintype δ] (s : Partition i j)
    {α : Type} {X Y : Matrix α δ ℍ}
    (h : X * qpush i = Y * qpush i) (k : X * qpush j = Y * qpush j) : X = Y := by
  rw [mul_qpush, mul_qpush] at h k
  refine Matrix.ext fun a b => ?_
  rcases s.cover b with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · exact congrArg (fun M => M a b) h
  · exact congrArg (fun M => M a b) k

end Partition

variable {c d c' d' : Cfg} {p q r : Pack palette}

theorem Config.Hom.split_iff_partition (f : c.Hom d)
    {ι : Type} {i : ι ↪ d.aux.ix} (s : Partition f.aux.emb i) :
    f.Split ↔ ∃ L : Matrix c.A d.A ℍ,
      L * qpush f.anc = 1 ∧ L * (d.R * qpush i) = 0 := by
  constructor
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,?_⟩
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, s.qpush_orth, Matrix.mul_zero]
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,s.ext_mul_qpush ?_ ?_⟩
    · rw [Matrix.mul_assoc, f.R_mul_qpush, ← Matrix.mul_assoc, hL, Matrix.one_mul,
        Matrix.mul_assoc, qpushH_mul_qpush f.aux.emb.injective, Matrix.mul_one]
    · rw [Matrix.mul_assoc, h, Matrix.mul_assoc, s.qpush_orth, Matrix.mul_zero]

theorem Config.Hom.queries_mul_qpush (f : c.Hom d) :
    d.queries * qpush f.row = qpush f.anc * c.queries := by
  rw [mul_qpush]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.submatrix_apply, id_eq]
  by_cases hi : i ∈ Set.range f.anc
  · obtain ⟨i,rfl⟩ := hi
    rw [qpush_mul_apply f.anc.injective, f.queries_in]
  · rw [qpush_mul_apply_of_notMem hi, f.queries_out hi]

namespace Face

variable (f : Face c d p)

theorem qpush_isometry :
    (qpush f.anc)ᴴ * qpush f.anc = 1 :=
  qpushH_mul_qpush f.anc.injective

theorem qpush_coisometry :
    qpush f.anc * (qpush f.anc)ᴴ = 1 :=
  qpush_mul_qpushH ⟨f.anc.injective, f.surj⟩

namespace Sq

variable {f} {f' : Face c' d' p} {g : c.Hom c'} {h : d.Hom d'}

theorem qpush_anc (s : f.Sq f' g h) :
    qpush h.anc * qpush f.anc = qpush f'.anc * qpush g.anc := by
  rw [← qpush_trans, ← qpush_trans]
  exact congrArg (fun t => qpush t.anc) s.comm

theorem split_iff (s : f.Sq f' g h) : g.Split ↔ h.Split := by
  let i := g.aux.incl.emb
  have hi : Partition g.aux.emb i := g.aux.partition
  rw [g.split_iff_partition hi, h.split_iff_partition ((s.aux_partition _).mp hi),
    qpush_trans, ← Matrix.mul_assoc, f'.toHom.R_mul_qpush, Matrix.mul_assoc]
  have k : qpush h.anc = qpush f'.anc * qpush g.anc * (qpush f.anc)ᴴ := by
    rw [← s.qpush_anc, Matrix.mul_assoc, f.qpush_coisometry, Matrix.mul_one]
  constructor

  · rintro ⟨L,hL,hLp⟩
    refine ⟨qpush f.anc * L * (qpush f'.anc)ᴴ, ?_, ?_⟩
    · rw [k, ← Matrix.mul_assoc, Matrix.mul_assoc (qpush _ * L),
        ← Matrix.mul_assoc (qpush _)ᴴ, f'.qpush_isometry, Matrix.one_mul,
        Matrix.mul_assoc _ L, hL, Matrix.mul_one, f.qpush_coisometry]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qpush _)ᴴ, f'.qpush_isometry,
        Matrix.one_mul, Matrix.mul_assoc, hLp, Matrix.mul_zero]
  · rintro ⟨L,hL,hLp⟩
    refine ⟨(qpush f.anc)ᴴ * L * qpush f'.anc, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← s.qpush_anc, Matrix.mul_assoc, ← Matrix.mul_assoc L,
        hL, Matrix.one_mul, f.qpush_isometry]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hLp, Matrix.mul_zero]

theorem split (s : f.Sq f' g h) (hg : g.Split) : h.Split := s.split_iff.mp hg

end Sq

/-- Complementary groups on the left anchors. -/
@[implicit_reducible] def restCfg : Cfg := ⟨p, c.A, f.auxRest, f.ordRest⟩

def restHom : f.restCfg.Hom d :=
  ⟨f.rest, f.anc, f.auxRest_heq, f.ordRest_heq⟩

theorem queries_eq : f.queries = f.restCfg.queries :=
  Matrix.ext f.restHom.queries_in

theorem queries_mul_qpush_rest :
    d.queries * qpush f.rest.row = qpush f.anc * f.queries := by
  rw [f.queries_eq]
  exact f.restHom.queries_mul_qpush

@[instance_reducible] def auxList : AuxList c.A := ⟨p.aux, f.auxRest⟩

theorem R_mul_qpush_rest :
    d.R * qpush f.rest.aux.emb = qpush f.anc * f.auxList.R :=
  f.restHom.R_mul_qpush

theorem queries_aux :
    f.queries.submatrix id Sum.inr = f.auxList.R := by
  rw [queries_eq]
  rfl

theorem queries_aux_apply (i : c.A) (j : p.aux.ix) :
    f.queries i (.inr j) = f.auxList.R i j := by
  rw [← queries_aux]
  rfl

namespace Sq
variable {f} {f' : Face c' d' p} {g : c.Hom c'} {h : d.Hom d'}

theorem restCfg (s : f.Sq f' g h) :
    f'.restCfg = f.restCfg.push c'.A g.anc := by
  unfold Face.restCfg
  rw [funext s.auxRest, funext s.ordRest]
  rfl

theorem auxList (s : f.Sq f' g h) :
    f'.auxList = f.auxList.push c'.A g.anc := by
  unfold Face.auxList
  rw [funext s.auxRest]
  rfl

theorem queries (s : f.Sq f' g h) :
    f'.queries = qpush g.anc * f.queries := by
  have hw : qpush f'.anc * f'.queries = qpush f'.anc * (qpush g.anc * f.queries) := by
    rw [← f'.queries_mul_qpush_rest, ← s.rest, Pack.Hom.trans_row, qpush_trans,
      ← Matrix.mul_assoc, h.queries_mul_qpush, Matrix.mul_assoc, f.queries_mul_qpush_rest,
      ← Matrix.mul_assoc, s.qpush_anc, Matrix.mul_assoc]
  have hh := congrArg ((qpush f'.anc)ᴴ * ·) hw
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc (qpush _)ᴴ, f'.qpush_isometry,
    Matrix.one_mul, Matrix.one_mul] at hh

theorem res (s : f.Sq f' g h) (X : QHerm c'.A) :
    f'.res X = f.res (X.submatrix g.anc) := by
  unfold Face.res
  apply congrArg (QHerm.diagonal p.diag - ·)
  apply QHerm.ext
  simp only [s.queries, QHerm.cong_m, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, QHerm.submatrix_m,
    submatrix_eq_qpush, Matrix.mul_assoc]

end Sq

theorem res_submatrix (X : QHerm c.A) {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι ↪ p.Row) :
    (f.res X).submatrix i =
      QHerm.diagonal (p.diag ∘ i) - X.cong (f.queries.submatrix id i)ᴴ := by
  apply QHerm.ext
  simp only [res, QHerm.submatrix_m, QHerm.sub_m, Matrix.submatrix_sub,
    QHerm.cong_m, Matrix.conjTranspose_conjTranspose, Pi.sub_apply]
  apply congrArg₂ (· - ·)
  · refine Matrix.ext fun j k => ?_
    simp [Matrix.diagonal_apply]
  · rw [← mul_qpush, submatrix_eq_qpush]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem res_aux (X : QHerm c.A) :
    (f.res X).submatrix Sum.inr = f.auxList.res X := by
  rw [AuxList.res, ← f.queries_aux]
  exact f.res_submatrix X Embedding.inr

namespace Composite

variable {f} {g : Face d c' q} {h : Face c c' r} {i : p.Hom r} {j : q.Hom r}

theorem queries_left (s : f.Composite g h i j) :
    h.queries.submatrix id i.row = f.queries := by
  refine Matrix.ext fun a k => ?_
  have ha : h.anc a = g.anc (f.anc a) :=
    congrArg (fun t => t.anc a) s.comm.symm
  have hk : h.rest.row (i.row k) = g.row (f.rest.row k) := by
    have hk := congrArg (fun t => t.row k) s.left.symm
    rw [Pack.Hom.trans_row, Pack.Hom.trans_row] at hk
    exact hk
  rw [Matrix.submatrix_apply, id_eq, queries, Matrix.submatrix_apply, ha, hk, g.toHom.queries_in]
  rfl

theorem queries_right (s : f.Composite g h i j) :
    h.queries.submatrix id j.row = g.queries.submatrix f.anc id := by
  refine Matrix.ext fun a k => ?_
  have ha : h.anc a = g.anc (f.anc a) :=
    congrArg (fun t => t.anc a) s.comm.symm
  have hk : h.rest.row (j.row k) = g.rest.row k := by
    rw [s.right, Pack.Hom.trans_row]
    rfl
  rw [Matrix.submatrix_apply, id_eq, queries, Matrix.submatrix_apply, ha, hk]
  rfl

theorem res_left (s : f.Composite g h i j) (X : QHerm c.A) :
    (h.res X).submatrix i.row = f.res X := by
  rw [h.res_submatrix, s.queries_left,
    show r.diag ∘ i.row = p.diag from funext i.diag_row]
  rfl

theorem res_right (s : f.Composite g h i j) (X : QHerm c.A) :
    (h.res X).submatrix j.row = g.res (X.cong (qpush f.anc)) := by
  rw [h.res_submatrix, s.queries_right,
    show r.diag ∘ j.row = q.diag from funext j.diag_row, res, ← qpushH_mul]
  apply congrArg (QHerm.diagonal q.diag - ·)
  apply QHerm.ext
  simp only [QHerm.cong_m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end Composite
end Face

namespace Config
variable (c)

section
variable (s : Listd AuxGroup)
variable (a : ∀ i, (s.g i).supp ↪ c.A)

@[simp] theorem addAuxFace_auxRest :
    (c.addAuxFace s a).auxRest = a := by
  funext i
  have h : HEq (a i) ((c.addAuxFace s a).auxRest i) :=
    (c.addAuxFace s a).auxRest_heq i
  exact (eq_of_heq h).symm

theorem addAuxFace_auxList :
    (c.addAuxFace s a).auxList = ⟨s,a⟩ := by
  unfold Face.auxList
  rw [addAuxFace_auxRest]
  rfl

end

@[simp] theorem addOrdFace_ordRest (s : Listd OrdGroup) (o : ∀ i, (s.g i).supp ↪ c.A) :
    (c.addOrdFace s o).ordRest = o := by
  funext i
  have h : HEq (o i) ((c.addOrdFace s o).ordRest i) :=
    (c.addOrdFace s o).ordRest_heq i
  exact (eq_of_heq h).symm

section
variable (p) (a : ∀ i, (p.aux.g i).supp ↪ c.A) (o : ∀ i, (p.ord.g i).supp ↪ c.A)

@[simp] theorem addFace_auxRest :
    (c.addFace p a o).auxRest = a := by
  funext i
  have h : HEq (a i) ((c.addFace p a o).auxRest i) :=
    (c.addFace p a o).auxRest_heq i
  exact (eq_of_heq h).symm

@[simp] theorem addFace_ordRest :
    (c.addFace p a o).ordRest = o := by
  funext i
  have h : HEq (o i) ((c.addFace p a o).ordRest i) :=
    (c.addFace p a o).ordRest_heq i
  exact (eq_of_heq h).symm

theorem addFace_queries :
    (c.addFace p a o).queries = (Config.mk p c.A a o).queries := by
  rw [Face.queries_eq]
  unfold Face.restCfg
  rw [addFace_auxRest, addFace_ordRest]

end

variable (s : AuxList c.A)

theorem addAuxFace_R :
    (c.addAuxFace s.aux s.emb).auxList.R = s.R := by
  unfold Face.auxList
  rw [addAuxFace_auxRest]
  rfl

theorem addAuxFace_queries :
    (c.addAuxFace s.aux s.emb).queries.submatrix _root_.id Sum.inr = s.R :=
  (Face.queries_aux _).trans (addAuxFace_R c s)

theorem addAuxFace_res (X : QHerm c.A) :
    ((c.addAuxFace s.aux s.emb).res X).submatrix Sum.inr = s.res X := by
  rw [Face.res_aux]
  unfold Face.auxList
  rw [addAuxFace_auxRest]
  rfl

end Config

namespace PConfig.Install
variable {p : PConfig} (i : p.Install)

theorem face_auxList : i.face.auxList = i.toAuxList := p.cfg.addAuxFace_auxList ..

theorem face_queries :
    i.face.queries.submatrix id Sum.inr = i.R :=
  p.cfg.addAuxFace_queries _

theorem face_res (X : QHerm p.A) :
    (i.face.res X).submatrix Sum.inr = i.res X :=
  p.cfg.addAuxFace_res _ _

end PConfig.Install

end OAI.NumberTheory.BSD.C10
