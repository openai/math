module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Foundation

import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-! # Cross Gram and diagonal condition -/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {F G K : Pen T W.C} {u v : HMat ℕ} {s t : Finset ℕ} {P Q : QMat ℕ ℕ}
open QMat

variable (y : Desk T W)

/-- A real allowed embedding (columns orthonormal on support). -/
structure Copy (s t : Finset ℕ) (P : QMat ℕ ℕ) : Prop where
  allowed : P.Allowed
  real : P.EntriesIn qReal
  rows : P.Rows t
  cols : P.Cols s
  ortho : P.adj * P = diagId s

lemma copy_fresh (s avoid : Finset ℕ) : ∃ t P, Copy s t P ∧ Disjoint avoid t := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range avoid
  let f (i : ℕ) := i + 2 * n
  have col : ∀ i ∈ s, color (f i) = color i := by
    simp [color, f, Nat.add_mod]
  have inj : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have maps : Set.MapsTo f (s : Set ℕ) (s.image f) := fun _ h => Finset.mem_image_of_mem _ h
  refine ⟨_, _, ⟨(show (selectOn s f).Allowed from .selectOn col).adj, (selectOn_real s f).adj,
    (cols_selectOn maps).adj, (rows_selectOn s f).adj,
    by rw [adj_adj, selectOn_mul_adj inj.injOn]⟩, Finset.disjoint_left.mpr ?_⟩
  intro i hi hf
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
  have := Finset.mem_range.mp (hn hi)
  simp only [f] at this
  omega

lemma transform_copy (f : F.Based) (p : Copy F.supp s P) :
    y.Transform F (F.pull s P 0) P :=
  y.transform_pull f p.allowed p.real p.rows p.cols

lemma transform_copies (f : F.Based) (p : Copy F.supp s P) (q : Copy F.supp t Q) :
    y.Transform (F.pull s P 0) (F.pull t Q 0) (Q * P.adj) := by
  have a := q.allowed.mul p.allowed.adj
  have c := p.rows.adj.mul Q
  have h := y.transform_pull (y.transform_copy f p).right a (q.real.mul p.real.adj)
    (q.rows.mul _) c
  rwa [F.pull_pull _ (.of_cols a c) p.allowed .zero, QMat.mul_assoc, p.ortho,
    q.cols.mul_diagId, HMat.zero_pull, add_zero] at h

/-- Cross block, disjoint case. -/
def raw (F K : Pen T W.C) : QMat ℕ ℕ :=
  diagId F.supp * (y.hg (F.prod K)).mat * diagId K.supp

lemma raw_symm (f : F.Based) (k : K.Based) (d : Disjoint F.supp K.supp) :
    (y.raw F K).adj = y.raw K F := by
  simp [raw, y.hg_comm f k d, QMat.mul_assoc]

lemma Transform.raw_left {y : Desk T W} (m : y.Transform F G P)
    (k : K.Based) (fk : Disjoint F.supp K.supp) (gk : Disjoint G.supp K.supp) :
    y.raw G K = P * y.raw F K := by
  have l : diagId G.supp * (P + diagId K.supp) = P * diagId F.supp := by
    rw [QMat.mul_add, m.rows.diagId_mul, m.cols.mul_diagId,
      mul_eq_zero_of_disjoint_support (cols_diagId _) (rows_diagId _) gk, add_zero]
  have r : (P + diagId K.supp).adj * diagId K.supp = diagId K.supp := by
    rw [adj_add, adj_diagId, QMat.add_mul, (rows_diagId _).diagId_mul,
      mul_eq_zero_of_disjoint_support m.rows.adj (rows_diagId _) gk, zero_add]
  rw [raw, raw, m.spect k fk gk, HMat.mat_push]
  simp only [QMat.mul_assoc, r]
  rw [← QMat.mul_assoc, l, QMat.mul_assoc]

lemma Transform.raw_right {y : Desk T W} (m : y.Transform F G P)
    (k : K.Based) (kf : Disjoint K.supp F.supp) (kg : Disjoint K.supp G.supp) :
    y.raw K G = y.raw K F * P.adj := by
  rw [← y.raw_symm m.right k kg.symm, m.raw_left k kf.symm kg.symm, adj_mul,
    y.raw_symm m.left k kf.symm]

/-- Cross Gram for arbitrary based families. Characterized by moving the
second support out of the way (any fresh copy). -/
def M (F K : Pen T W.C) : QMat ℕ ℕ :=
  Classical.epsilon fun A =>
    ∀ s P, Copy K.supp s P → Disjoint F.supp s → A = y.raw F (K.pull s P 0) * P

lemma M_copy (f : F.Based) (k : K.Based)
    (p : Copy K.supp s P) (d : Disjoint F.supp s) :
    y.M F K = y.raw F (K.pull s P 0) * P := by
  have h : ∃ A, ∀ s P, Copy K.supp s P → Disjoint F.supp s →
      A = y.raw F (K.pull s P 0) * P := by
    refine ⟨y.raw F (K.pull s P 0) * P, ?_⟩
    intro t Q q e
    rw [(y.transform_copies k p q).raw_right f d e, adj_mul, adj_adj,
      QMat.mul_assoc, QMat.mul_assoc, q.ortho, p.cols.mul_diagId]
  exact Classical.epsilon_spec h s P p d

lemma M_raw (f : F.Based) (k : K.Based) (fk : Disjoint F.supp K.supp) :
    y.M F K = y.raw F K := by
  obtain ⟨s,P,p,d⟩ := copy_fresh K.supp F.supp
  rw [y.M_copy f k p d, (y.transform_copy k p).raw_right f fk d, QMat.mul_assoc, p.ortho]
  exact Cols.mul_diagId ((cols_diagId _).mul _)

lemma M_rows (f : F.Based) (k : K.Based) : (y.M F K).Rows F.supp := by
  obtain ⟨s,P,p,d⟩ := copy_fresh K.supp F.supp
  rw [y.M_copy f k p d]
  exact (((rows_diagId _).mul _).mul _).mul _

lemma Transform.M_left {y : Desk T W} (m : y.Transform F G P) (k : K.Based) :
    y.M G K = P * y.M F K := by
  obtain ⟨t,Q,q,d⟩ := copy_fresh K.supp (F.supp ∪ G.supp)
  obtain ⟨d,e⟩ := Finset.disjoint_union_left.mp d
  rw [y.M_copy m.right k q e, m.raw_left (y.transform_copy k q).right d e,
    QMat.mul_assoc, y.M_copy m.left k q d]

lemma M_symm (f : F.Based) (k : K.Based) : (y.M F K).adj = y.M K F := by
  obtain ⟨s,P,p,d⟩ := copy_fresh K.supp F.supp
  have m := y.transform_copy k p
  rw [y.M_copy f k p d, adj_mul, y.raw_symm f m.right d,
    ← y.M_raw m.right f d.symm, m.M_left f, ← QMat.mul_assoc,
    p.ortho, (y.M_rows k f).diagId_mul]

lemma M_cols (f : F.Based) (k : K.Based) : (y.M F K).Cols K.supp := by
  rw [← y.M_symm k f]; exact (y.M_rows k f).adj

lemma Transform.M_right {y : Desk T W} (m : y.Transform F G P) (k : K.Based) :
    y.M K G = y.M K F * P.adj := by
  rw [← y.M_symm m.right k, m.M_left k, adj_mul, y.M_symm m.left k]

lemma M_prod_left (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) (k : K.Based) :
    y.M (F.prod G) K = y.M F K + y.M G K := by
  rw [(y.transform_left f g fg).M_left k, (y.transform_right f g fg).M_left k,
    ← QMat.add_mul, ← diagId_prod fg, (y.M_rows (f.prod g fg) k).diagId_mul]

lemma M_prod_right (k : K.Based) (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    y.M K (F.prod G) = y.M K F + y.M K G := by
  rw [← y.M_symm (f.prod g fg) k, y.M_prod_left f g fg k, adj_add,
    y.M_symm f k, y.M_symm g k]

/-- Our criterion for a family to be diagonal. -/
structure Diagonal (F : Pen T W.C) : Prop extends F.Based where
  eqn : y.M F F = (y.hg F).mat

lemma diagonal_one (o : F.IsOne) : y.Diagonal F where
  toBased := .of_one o
  eqn := by
    rw [← (y.M_rows (.of_one o) (.of_one o)).diagId_mul,
      ← (y.hg_on F).rows.diagId_mul, o.supp, diagId_empty, QMat.zero_mul, QMat.zero_mul]

variable {y}

lemma Diagonal.based (f : y.Diagonal F) : F.Based := f.toBased

lemma Transform.diagonal (m : y.Transform F G P) (f : y.Diagonal F) : y.Diagonal G where
  toBased := m.right
  eqn := by rw [m.M_right m.right, m.M_left m.left, f.eqn, m.self, HMat.mat_push]

lemma Diagonal.prod (f : y.Diagonal F) (g : y.Diagonal G) (fg : Disjoint F.supp G.supp) :
    y.Diagonal (F.prod G) where
  toBased := f.based.prod g.based fg
  eqn := by
    have a := f.based
    have b := g.based
    rw [y.M_prod_left a b fg (a.prod b fg), y.M_prod_right a a b fg,
      y.M_prod_right b a b fg, f.eqn, g.eqn]
    conv_rhs => rw [← y.hg_push_self (F.prod G)]
    rw [← y.hg_left a b fg, ← y.hg_right a b fg,
      ← y.M_symm a b, y.M_raw a b fg, raw, HMat.mat_push, HMat.mat_push,
      HMat.mat_push, adj_diagId, adj_diagId, adj_diagId, diagId_prod fg]
    simp [QMat.add_mul, QMat.mul_add, QMat.mul_assoc]
    abel

variable (y) {i j : ℕ}

lemma d_pair (f : F.Based) {x : QRow ℕ} {c} (hr : x.Ray c) (re : x.EntriesIn qReal)
    (hc : x.Cols F.supp) :
    W.d (F.obj x.sq) = ((y.hg F).rowPair x x).re := by
  rw [y.d_inner f (f.mem ((HMat.Step.sq hr).width hc.sq)) re.sq,
    real_inner_comm, HMat.rowPair_self_re, ← HMat.inner_cov, cov_adj]

lemma d_axis (f : F.Based) (hi : i ∈ F.supp) :
    W.d (F.obj (.diagId {i})) = (y.hg F i i).re := by
  rw [← sq_unitRow, y.d_pair f (.unitRow _) (entriesIn_unitRow _ _) (cols_unitRow hi),
    HMat.rowPair_unitRow]

lemma d_sum (f : F.Based) (hi : i ∈ F.supp) (hj : j ∈ F.supp) (c : color i = color j) :
    W.d (F.obj (unitRow i + unitRow j).sq) =
      (y.hg F i i + y.hg F j i + (y.hg F i j + y.hg F j j)).re := by
  have r : (unitRow j).Ray (color i) := by rw [c]; exact .unitRow j
  rw [y.d_pair f (Graded.add (.unitRow _) r)
      ((entriesIn_unitRow _ _).add (entriesIn_unitRow _ _)) ((cols_unitRow hi).add (cols_unitRow hj)),
    HMat.rowPair_add_right, HMat.rowPair_add_left, HMat.rowPair_add_left]
  simp only [HMat.rowPair_unitRow]

lemma diagonal_singleton (f : F.Based) (s : F.supp = {i})
    (e : (y.M F F i i).re = (y.hg F i i).re) : y.Diagonal F := by
  refine ⟨f, QMat.ext ?_⟩
  intro a b
  by_cases ha : a ∈ F.supp
  · by_cases hb : b ∈ F.supp
    · rw [show a = i by simpa [s] using ha, show b = i by simpa [s] using hb]
      have h : star (y.M F F i i) = y.M F F i i := by rw [← adj_apply, y.M_symm f f]
      exact (Quaternion.star_eq_self.mp h).trans
        ((congrArg _ e).trans (Quaternion.star_eq_self.mp ((y.hg F).star_apply i i)).symm)
    rw [(y.M_cols f f).eq_zero hb, (y.hg_on F).cols.eq_zero hb]
  rw [(y.M_rows f f).eq_zero ha, (y.hg_on F).rows.eq_zero ha]

lemma unary (f : F.Based) (s : F.supp = {i}) (n : i ≠ j) (c : color i = color j)
    (h : W.d ((F.prod (F.ren {j} (Equiv.swap i j))).obj (unitRow i + unitRow j).sq) =
      4 * W.d (F.obj (.diagId {i}))) :
    y.Diagonal F := by
  let G := F.ren {j} (Equiv.swap i j)
  have m : y.Transform F G (selectOn {j} (Equiv.swap i j)) :=
    y.transform_ren f (by simpa) (by simp [s])
  have g := m.right
  have hi : i ∈ F.supp := by simp [s]
  have hj : j ∈ G.supp := Finset.mem_singleton_self _
  have d : Disjoint F.supp G.supp := by rw [s]; exact Finset.disjoint_singleton.mpr n
  have ii : y.hg (F.prod G) i i = y.hg F i i := by
    rw [← y.hg_left f g d]
    simp [mul_diagId_apply, diagId_mul_apply, hi]
  have jj : y.hg (F.prod G) j j = y.hg F i i := by
    calc
      _ = y.hg G j j := by
        rw [← y.hg_right f g d]
        simp [mul_diagId_apply, diagId_mul_apply, hj]
      _ = _ := by
        rw [m.self, HMat.mat_push, mul_adj_selectOn_apply _ _ _ (Finset.mem_singleton_self _), selectOn_mul_apply]
        · simp
        · exact hj
  have ij : y.hg (F.prod G) i j = y.M F F i i := by
    calc
      _ = y.M F G i j := by
        rw [y.M_raw f g d, raw]
        simp [mul_diagId_apply, diagId_mul_apply, hi, hj]
      _ = _ := by rw [m.M_right f, mul_adj_selectOn_apply _ _ _ (Finset.mem_singleton_self _), Equiv.swap_apply_right]
  rw [y.d_axis f hi, y.d_sum (f.prod g d) (Finset.mem_union_left _ hi)
      (Finset.mem_union_right _ hj) c, ii, jj, ← HMat.star_apply _ i j, ij] at h
  simp only [Quaternion.re_add, Quaternion.re_star] at h
  exact y.diagonal_singleton f s (by linarith only [h])

end OAI.NumberTheory.BSD.RADCOM.C12.Desk
