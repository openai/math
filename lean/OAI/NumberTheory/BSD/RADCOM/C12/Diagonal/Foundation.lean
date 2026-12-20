module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Diary
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Degree
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct

import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-! # Based families and Gram of products -/
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {F G K : Pen T W.C} {u v : HMat ℕ} {s t : Finset ℕ} {P Q : QMat ℕ ℕ}

namespace Pen.Based

lemma r_one (f : F.Based) (hu : u ∈ F.dom) : W.r (F.obj u) = 1 :=
  (f.family.r hu).trans f.rk

lemma d_delta (f : F.Based) (hu : u ∈ F.dom) : W.d (F.obj u) = F.delta u := by
  rw [f.family.d hu, f.neutral.eq, zero_add]

lemma of_one (o : F.IsOne) : F.Based where
  toEx := o.toEx
  toLinear := o.toLinear
  bun := by
    intro u hu; rw [o.dom] at hu; obtain rfl := Set.mem_singleton_iff.mp hu
    rw [o.obj]; exact W.bundle_one
  dom := by rw [o.dom, o.supp, Pen.all_empty]
  rk := by rw [Pen.rk, o.obj]; exact W.r_one
  neutral := o.obj ▸ W.neutral_one

lemma by_iso (f : F.Based) {a} (h : F.Iso G a) (g : G.Family) : G.Based :=
  have m : 0 ∈ F.dom ∩ G.dom := ⟨f.zero_mem, g.zero_mem⟩
  ⟨g, (W.r_iso (h.on m) (h.isIso m)).symm.trans f.rk,
    f.neutral.of_iso (h.on m) (h.isIso m)⟩

lemma prod (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) : (F.prod G).Based :=
  ⟨f.family.prod g.family fg,
   by rw [f.family.rk_prod g.family fg, f.rk, g.rk, one_mul],
   by rw [f.family.obj_prod_zero g.family fg]; exact f.neutral.mul g.neutral⟩

lemma pull (f : F.Based) (hp : P.Allowed) (hc : P.Cols F.supp) : (F.pull s P 0).Based :=
  have fits : FitsPull s F.supp P := .of_cols hp hc
  ⟨f.family.pull fits .zero, (f.family.rk_pull fits .zero).trans f.rk, by
    change W.Neutral (F.obj ((0 : HMat ℕ).pull P + 0))
    simpa using f.neutral⟩

end Pen.Based

namespace C12

lemma has_one (T : Tower) (W : Coh) [T.Laws] [W.Linear KB] :
    ∃ F : Pen T W.C, F.IsOne :=
  ⟨_, Pen.constant_isOne⟩

structure Desk (T : Tower) (W : Coh)
    [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB] where
  Y : Tests T W.N
  good : Y.Good

namespace Desk
variable (y : Desk T W)

/-- Gram (of a based family). -/
def hg (F : Pen T W.C) : HMat ℕ :=
  F.gram y.Y.c W.d 0

lemma hg_on (F : Pen T W.C) : (y.hg F).On F.supp := F.gram_on ..

lemma hg_psd (f : F.Based) : 0 ≤ y.hg F :=
  y.good.gram_d_nonneg f.sound f.zero_mem f.neutral

lemma d_inner (f : F.Based) (hu : u ∈ F.dom) (hr : u.EntriesIn qReal) :
    W.d (F.obj u) = ⟪u, y.hg F⟫ := by
  have ep : F.ep W.d = Poly.lin F.delta := by
    ext z; rw [f.family.ep_d z, f.neutral.eq, zero_add, Poly.lin_apply]
  have m := f.width hu
  rw [f.d_delta hu, hg, ← y.good.tuned_bundle.gram_deriv f.sound
    (HMat.on_zero _) m.on m.allowed.tint hr, ep, Poly.d_lin]; simp

lemma gram_joint (f : F.Sound W.Bundle) (g : G.Sound W.Bundle)
    (k : K.Sound W.Bundle) (j : K.Joint F G) :
    K.gram y.Y.c W.d u = (F.prod G).gram y.Y.c W.d u := by
  have p := f.prod_bundle g j.disjoint
  have q := (f.product_bundle g j.disjoint).toJoint
  obtain ⟨_, iso, _⟩ := j.compare q k.lex p.lex f.board g.board
  exact y.good.tuned_bundle.gram_iso k p (j.supp.trans q.supp.symm) iso _

lemma gram_comm (f : F.Sound W.Bundle) (g : G.Sound W.Bundle) (fg : Disjoint F.supp G.supp) :
    (F.prod G).gram y.Y.c W.d u = (G.prod F).gram y.Y.c W.d u := by
  have p := f.prod_bundle g fg
  have q := g.prod_bundle f fg.symm
  exact y.good.tuned_bundle.gram_iso p q (by simp [Finset.union_comm])
    ((f.product_bundle g fg).toJoint.swap (g.product_bundle f fg.symm).toJoint
      p.lex q.lex f.board g.board).1 _

lemma gram_assoc (f : F.Sound W.Bundle) (g : G.Sound W.Bundle) (k : K.Sound W.Bundle)
    (fg : Disjoint F.supp G.supp) (fk : Disjoint F.supp K.supp) (gk : Disjoint G.supp K.supp) :
    ((F.prod G).prod K).gram y.Y.c W.d u = (F.prod (G.prod K)).gram y.Y.c W.d u := by
  have l := f.prod_bundle g fg
  have r := g.prod_bundle k gk
  have dl : Disjoint (F.prod G).supp K.supp := by simp [fk, gk]
  have dr : Disjoint F.supp (G.prod K).supp := by simp [fg, fk]
  have p := l.prod_bundle k dl
  have q := f.prod_bundle r dr
  obtain ⟨_, iso, _⟩ := (l.product_bundle k dl).toJoint.assoc
    (f.product_bundle g fg).toJoint (f.product_bundle r dr).toJoint
    (g.product_bundle k gk).toJoint p.lex q.lex f.board g.board k.board
  exact y.good.tuned_bundle.gram_iso p q (by simp [Finset.union_assoc]) iso _

lemma hg_mul_one (f : F.Based) (o : G.IsOne) : y.hg (F.prod G) = y.hg F :=
  (y.gram_joint f.sound (Pen.Based.of_one o).sound f.sound (o.joint_right f.act f.linear)).symm

lemma hg_comm (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    y.hg (F.prod G) = y.hg (G.prod F) :=
  y.gram_comm f.sound g.sound fg

lemma hg_assoc (f : F.Based) (g : G.Based) (k : K.Based)
    (fg : Disjoint F.supp G.supp) (fk : Disjoint F.supp K.supp) (gk : Disjoint G.supp K.supp) :
    y.hg ((F.prod G).prod K) = y.hg (F.prod (G.prod K)) :=
  y.gram_assoc f.sound g.sound k.sound fg fk gk

lemma hg_left (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    (y.hg (F.prod G)).push (.diagId F.supp) = y.hg F := by
  rw [← HMat.pull_adj, QMat.adj_diagId, ← HMat.onSet_coe]
  simpa only [hg, g.r_one g.zero_mem, add_zero, one_smul] using
    y.good.gram_d_left (f.family.product g.family fg).toJoint f.fine g.act
      (f.prod g fg).fine (HMat.on_zero _) g.zero_mem g.neutral

lemma hg_right (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    (y.hg (F.prod G)).push (.diagId G.supp) = y.hg G := by
  rw [y.hg_comm f g fg, y.hg_left g f fg.symm]

lemma hg_push_self (F : Pen T W.C) : (y.hg F).push (.diagId F.supp) = y.hg F := by
  rw [← HMat.pull_adj, QMat.adj_diagId, (y.hg_on F).pull_diagId]

lemma hg_pull (f : F.Based) (hp : P.Allowed) (re : P.EntriesIn qReal)
    (hr : P.Rows s) (hc : P.Cols F.supp) :
    y.hg (F.pull s P 0) = (y.hg F).push P := by
  unfold hg
  rw [y.good.tuned_bundle.gram_pull f.sound hp re hr hc (f.pull hp hc).nonempty
    (HMat.on_zero _), HMat.zero_pull, add_zero]

open QMat

/-- Isometric transformation (with all spectators). -/
structure Transform (F G : Pen T W.C) (P : QMat ℕ ℕ) : Prop where
  left : F.Based
  right : G.Based
  rows : P.Rows G.supp
  cols : P.Cols F.supp
  spect {K : Pen T W.C} : K.Based →
    Disjoint F.supp K.supp → Disjoint G.supp K.supp →
    y.hg (G.prod K) = (y.hg (F.prod K)).push (P + diagId K.supp)

lemma Transform.self {y : Desk T W} (m : y.Transform F G P) :
    y.hg G = (y.hg F).push P := by
  obtain ⟨K,o⟩ := has_one T W
  rw [← y.hg_mul_one m.right o, m.spect (.of_one o) (by simp [o.supp]) (by simp [o.supp]),
    y.hg_mul_one m.left o, o.supp, diagId_empty, add_zero]

lemma Transform.iso {y : Desk T W} (m : y.Transform F G P)
    {H : Pen T W.C} {a} (hi : G.Iso H a) (h : H.Family) (e : H.supp = G.supp) :
    y.Transform F H P where
  left := m.left
  right := m.right.by_iso hi h
  rows := e ▸ m.rows
  cols := m.cols
  spect {K} k fk hk := by
    have g := m.right.family
    have gk := e ▸ hk
    rw [← m.spect k fk gk]
    exact (y.good.tuned_bundle.gram_iso
      (g.prod k.family gk).sound (h.prod k.family hk).sound
      (by simp [e])
      (hi.prodMap (.refl _) (g.ready k.family gk) (h.ready k.family hk) e.symm rfl).1 _).symm

lemma diagId_prod (fg : Disjoint F.supp G.supp) :
    diagId (F.prod G).supp = diagId F.supp + diagId G.supp :=
  congrArg HMat.mat (HMat.diagId_union fg)

lemma transform_self (f : F.Based) : y.Transform F F (diagId F.supp) :=
  ⟨f, f, rows_diagId _, cols_diagId _, by
    intro K _ fk _
    rw [← diagId_prod fk, y.hg_push_self]⟩

lemma transform_left (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    y.Transform (F.prod G) F (diagId F.supp) :=
  ⟨f.prod g fg, f, rows_diagId _, (cols_diagId _).mono Finset.subset_union_left, by
    intro K k d fk
    have gk : Disjoint G.supp K.supp := d.mono_left Finset.subset_union_right
    rw [y.hg_comm f k fk, add_comm, ← diagId_prod fk.symm,
      y.hg_comm (f.prod g fg) k d,
      ← y.hg_assoc k f g fk.symm gk.symm fg,
      y.hg_left (k.prod f fk.symm) g (by simp [gk.symm, fg])]⟩

lemma transform_right (f : F.Based) (g : G.Based) (fg : Disjoint F.supp G.supp) :
    y.Transform (F.prod G) G (diagId G.supp) :=
  ⟨f.prod g fg, g, rows_diagId _, (cols_diagId _).mono Finset.subset_union_right, by
    intro K k d gk
    have fk : Disjoint F.supp K.supp := d.mono_left Finset.subset_union_left
    rw [← diagId_prod gk, y.hg_assoc f g k fg fk gk,
      y.hg_right f (g.prod k gk) (by simp [fg, fk])]⟩

lemma transform_pull (f : F.Based) (hp : P.Allowed) (re : P.EntriesIn qReal)
    (hr : P.Rows s) (hc : P.Cols F.supp) : y.Transform F (F.pull s P 0) P :=
  ⟨f, f.pull hp hc, hr, hc, by
    intro K k fk sk
    have j := (f.family.product k.family fk).toJoint.vary_pull sk k.toWidths hp hr 0
    have r : (P + diagId K.supp).Rows (s ∪ K.supp) :=
      (hr.mono Finset.subset_union_left).add ((rows_diagId _).mono Finset.subset_union_right)
    have c : (P + diagId K.supp).Cols (F.prod K).supp :=
      (hc.mono Finset.subset_union_left).add ((cols_diagId _).mono Finset.subset_union_right)
    have h := hp.add (.diagId K.supp)
    rw [← y.hg_pull (f.prod k fk) h (re.add (entriesIn_diagId _ _)) r c]
    exact (y.gram_joint (f.pull hp hc).sound k.sound ((f.prod k fk).pull h c).sound j).symm⟩

lemma transform_slice (f : F.Based) (hs : s ⊆ F.supp) :
    y.Transform F (F.slice s 0) (diagId s) :=
  (y.transform_pull f (.diagId _) (entriesIn_diagId _ _)
    (rows_diagId _) ((cols_diagId _).mono hs)).iso
    ((F.eqOn_pull_diagId (by rfl) 0).isoOn.iso (fun _ h => h.1.1)) (f.family.slice hs .zero) rfl

lemma selectOn_real (s : Finset ℕ) (σ : ℕ → ℕ) : (selectOn s σ).EntriesIn qReal := by
  intro i j; rw [selectOn_apply]; split <;> simp

lemma transform_ren (f : F.Based) {σ : ℕ → ℕ} (hc : ∀ i ∈ s, color (σ i) = color i)
    (hm : ∀ i ∈ s, σ i ∈ F.supp) :
    y.Transform F (F.ren s σ) (selectOn s σ) := by
  rw [← Pen.renAdd_zero]
  exact (y.transform_pull f (.selectOn hc) (selectOn_real _ _)
    (rows_selectOn _ _) (cols_selectOn (hm · ·))).iso
    ((F.eqOn_renAdd_pull hc 0).isoOn.iso Set.inter_subset_left).symm
    (f.family.renAdd hc hm .zero) rfl

end Desk
end C12
end OAI.NumberTheory.BSD.RADCOM
