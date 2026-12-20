module

public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C12.Test.Read
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Vec

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP.LinkProof

open scoped Quaternion
open Finset

/-! ## Block bookkeeping -/

def divs (s : Scope) : Scope := s.filter fun i => i.div = true

variable {s l b : Scope} {i j : Axis} {t : Test} {G G' : QPair}

lemma divs_sub : divs s ⊆ s := filter_subset _ _

lemma divs_union (s : Scope) (t : Test) : divs (s ∪ t.scope) = divs s ∪ t.scope := by
  have h : divs t.scope = t.scope := filter_true_of_mem (fun _ hi => t.allDiv hi)
  unfold divs at *
  rw [filter_union, h]

lemma ext (hg : G.On (s ∪ l)) (hg' : G'.On (s ∪ l))
    (old : ∀ i ∈ s, ∀ j ∈ s, G.entry i j = G'.entry i j)
    (new : ∀ i ∈ l, ∀ j ∈ l, G.entry i j = G'.entry i j)
    (cross : ∀ i ∈ l, ∀ j ∈ s, G.entry i j = G'.entry i j) : G = G' := by
  apply hg.ext hg'
  intro i hi j hj
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact old i hi j hj
  · apply star_injective
    simpa only [QPair.entry, QPair.herm] using cross j hj i hi
  · exact cross i hi j hj
  · exact new i hi j hj

@[local simp] lemma entry_smul (c : ℝ) :
    (c • G).entry i j = c • G.entry i j := QPair.smul_apply ..

@[local simp] lemma entry_add : (G + G').entry i j = G.entry i j + G'.entry i j :=
  QPair.add_apply ..

lemma rad (h : G.On s) (hi : i ∉ s) (z : QRow) : G i.qrow z = 0 := by
  rw [← QRow.sum_support z, G.sum_right]
  apply sum_eq_zero
  intro j _
  rw [G.smul_right, ← QPair.entry, h hi j, zero_mul]

lemma polarize (h : G.On s) (dis : Disjoint s t.scope) (x : QRow)
    (hg : G'.On (s ∪ t.scope))
    (old : ∀ i ∈ s, ∀ j ∈ s, G'.entry i j = 0)
    (new : ∀ i ∈ t.scope, ∀ j ∈ t.scope, G'.entry i j = 0)
    (cross : ∀ i ∈ t.scope, ∀ j ∈ s, G'.entry i j = t.line i.qrow * G x j.qrow) :
    G.comp (t.linkMap x) = G + G.diag x • t.gram + G' := by
  have supp : (G.comp (t.linkMap x)).On (s ∪ t.scope) := by
    intro i hi j
    obtain ⟨hi, n⟩ := not_or.mp (mt mem_union.mpr hi)
    rw [QPair.entry, QPair.comp_apply, t.linkMap_of_notMem x n, rad h hi]
  have O {i} (hi : i ∈ s) := t.linkMap_of_notMem x (disjoint_left.mp dis hi)
  have N {i} (hi : i ∈ t.scope) :
      t.linkMap x i.qrow = t.line i.qrow • x := by
    rcases t.mem_scope.mp hi with rfl | rfl <;> simp
  apply ext supp (((h.mono subset_union_left).add
    ((t.gram_on.mono subset_union_right).smul _)).add hg)
  · intro i hi j hj
    rw [entry_add, entry_add, entry_smul, old i hi j hj,
      t.gram_on (disjoint_left.mp dis hi), smul_zero, add_zero, add_zero,
      QPair.entry, QPair.comp_apply, O hi, O hj]
    rfl
  · intro i hi j hj
    rw [entry_add, entry_add, entry_smul, new i hi j hj,
      h (disjoint_left.mp dis.symm hi), zero_add, add_zero,
      QPair.entry, QPair.comp_apply, N hi, N hj, G.smul_left, G.smul_right,
      G.self_eq_diag, QPair.entry, t.gram_apply]
    rw [Quaternion.coe_mul_eq_smul, mul_smul_comm]
  · intro i hi j hj
    rw [entry_add, entry_add, entry_smul, cross i hi j hj,
      h (disjoint_left.mp dis.symm hi), t.gram_on.right (disjoint_left.mp dis hj),
      smul_zero, add_zero, zero_add, QPair.entry, QPair.comp_apply, N hi, O hj, G.smul_left]

/-! ## Parity -/

structure Fresh (s : Scope) (t r : Test) : Prop where
  st : Disjoint s t.scope
  sr : Disjoint s r.scope
  tr : Disjoint t.scope r.scope

variable {r : Test} {x : MarkRow} {P : Family} {W : Width} {c d : ℝ}

namespace Fresh

variable (f : Fresh s t r)

def S (s : Scope) (t r : Test) : Op →ₐ[ℝ] Op :=
  Op.subst (t.sign (s ∪ r.scope))

lemma vec_dis (hx : Disjoint x.support s) : FMat.vecMul x (projW s) = 0 := by
  apply Finsupp.ext
  intro i
  rw [FMat.vecMul_proj_apply, Finsupp.zero_apply]
  split
  · exact Finsupp.notMem_support_iff.mp (disjoint_right.mp hx ‹_›)
  · rfl

include f

lemma dis : Disjoint (s ∪ r.scope) t.scope :=
  disjoint_union_left.mpr ⟨f.st, f.tr.symm⟩

lemma vec_old (hx : x.support ⊆ s ∪ r.scope) :
    (t.sign (s ∪ r.scope)).vecMul x = x := by
  rw [Test.sign, FMat.vecMul_sub, FMat.vecMul_proj hx, vec_dis (f.dis.mono_left hx), sub_zero]

lemma vec_new (hx : x.support ⊆ t.scope) :
    (t.sign (s ∪ r.scope)).vecMul x = -x := by
  rw [Test.sign, FMat.vecMul_sub, vec_dis (f.dis.symm.mono_left hx), FMat.vecMul_proj hx, zero_sub]

lemma eSign (x y : MarkRow) :
    S s t r (e x y) = e ((t.sign (s ∪ r.scope)).vecMul x)
      ((t.sign (s ∪ r.scope)).vecMul y) := by
  have h := Test.real_sign f.dis
  exact Op.subst_e_star h (by rwa [Test.star_sign]) x y

lemma cross_sign (hx : x.support ⊆ s) : S s t r (e x t.a.row) = -e x t.a.row := by
  rw [f.eSign, f.vec_old (hx.trans subset_union_left), f.vec_new t.good_a.2, e_neg_right]

lemma op (i j : Axis) :
    S s t r (r.op i.row j.row) = r.op ((t.sign (s ∪ r.scope)).vecMul i.row)
      ((t.sign (s ∪ r.scope)).vecMul j.row) := by
  rw [Test.op, map_mul, f.eSign, f.eSign, f.vec_old (r.good_a.2.trans subset_union_right),
    f.vec_old (r.good_b.2.trans subset_union_right)]
  rfl

lemma op_old (hi : i ∈ s) (hj : j ∈ s) : S s t r (r.op i.row j.row) = r.op i.row j.row := by
  rw [f.op, f.vec_old (Axis.support_row_subset (mem_union_left _ hi)),
    f.vec_old (Axis.support_row_subset (mem_union_left _ hj))]

lemma op_new (hi : i ∈ t.scope) (hj : j ∈ t.scope) :
    S s t r (r.op i.row j.row) = r.op i.row j.row := by
  rw [f.op, f.vec_new (Axis.support_row_subset hi), f.vec_new (Axis.support_row_subset hj),
    Test.op, e_neg_left, e_neg_right, neg_mul_neg]
  rfl

lemma op_cross (hi : i ∈ t.scope) (hj : j ∈ s) :
    S s t r (r.op i.row j.row) = -r.op i.row j.row := by
  rw [f.op, f.vec_new (Axis.support_row_subset hi),
    f.vec_old (Axis.support_row_subset (mem_union_left _ hj)), Test.op, e_neg_left, neg_mul]
  rfl

lemma parity (hw : W.In s) (Z : Op) :
    (Z • sym s t P {r}) (W + t.diag c d) =
      (1/2) * (((Z + S s t r Z) • P {t,r}) (W + t.diag c d)) := by
  rw [sym_formula (by rw [axes_singleton]; exact f.sr), axes_singleton, smul_comm,
    Poly.smul_apply, smul_add, Poly.add_apply, smul_pre (Test.real_sign f.dis),
    Test.pre_sign f.dis, pullW_add, Test.pull_sign_old f.dis (hw.mono subset_union_left),
    Test.pull_sign_new f.dis (t.diag_in ..), add_smul, Poly.add_apply]
  rfl

lemma even (hw : W.In s) {Z : Op} (h : S s t r Z = Z) :
    (Z • sym s t P {r}) (W + t.diag c d) = (Z • P {t,r}) (W + t.diag c d) := by
  rw [f.parity hw, h, add_smul, Poly.add_apply]
  ring

lemma odd (hw : W.In s) {Z : Op} (h : S s t r Z = -Z) :
    (Z • sym s t P {r}) (W + t.diag c d) = 0 := by
  rw [f.parity hw, h, add_neg_cancel, zero_smul, Poly.zero_apply, mul_zero]

end Fresh

/-! ## Detecting an entry -/

variable {τ : Family} {K : Set Color}

section

variable [TestAPI]

lemma spec (h : IsXP τ K b s P) (hw : W.In s) (ok : OK K b {r})
    (hi : i ∈ divs s) (hj : j ∈ divs s)
    (ci : r.a.color = i.color) (cj : r.b.color = j.color) :
    -2 * ((r.q : ℍ) * (H s P W).entry i j).re = (r.op i.row j.row • P {r}) W := by
  obtain ⟨hi, di⟩ := mem_filter.mp hi
  obtain ⟨hj, dj⟩ := mem_filter.mp hj
  rw [QPair.entry, ← i.toQ_row, ← j.toQ_row]
  exact h.H_spec ok (.axis hi ci.symm di) (.axis hj cj.symm dj) hw

lemma detect (h : IsXP τ K b s P) (hw : W.In s)
    (hi : i ∈ divs s) (hj : j ∈ divs s) {q : ℍ}
    (test : ∀ r : Test, OK K b {r} → r.a.color = i.color → r.b.color = j.color →
      (r.op i.row j.row • P {r}) W = -2 * ((r.q : ℍ) * q).re) :
    (H s P W).entry i j = q := by
  apply ext_test (h.colors (divs_sub hi) (mem_filter.mp hi).2)
    (h.colors (divs_sub hj) (mem_filter.mp hj).2) b
  intro r ok ci cj
  exact (spec h hw ok hi hj ci cj).trans (test r ok ci cj)

omit [TestAPI] in
lemma new_mem (hi : i ∈ t.scope) : i ∈ divs t.scope :=
  mem_filter.mpr ⟨hi, t.allDiv hi⟩

lemma single (h : QT τ) (t : Test) (c d : ℝ) :
    H t.scope (fun T => τ (insert t T)) (t.diag c d) = t.gram := by
  have k := h.xp_insert t
  have ab : (H t.scope (fun T => τ (insert t T)) (t.diag c d)).entry t.b t.a =
      t.gram.entry t.b t.a := by
    rw [Test.diag, (k.readsOn _).add_sq_entry (k.readsOn _),
      ← zero_add (c • _), (k.readsOn _).add_sq_entry_right (k.readsOn _)]
    apply detect k .zero (new_mem t.b_mem) (new_mem t.a_mem)
    intro r ok cb ca
    rw [QPair.entry, t.gram_ba]
    exact (h.cycle₂ t r ok.disj_test).tr cb.symm ca
  apply (k.H_on _).ext t.gram_on
  intro i hi j hj
  rcases t.mem_scope.mp hi with rfl | rfl <;> rcases t.mem_scope.mp hj with rfl | rfl
  · rw [QPair.entry, k.H_self_axis t.a_mem t.div_a]
    simp only [insert_empty_eq, (h.single t).u_a, Quaternion.coe_one, QPair.entry, t.gram_aa]
  · apply star_injective
    rw [QPair.entry, QPair.entry, QPair.herm, QPair.herm]
    exact ab
  · exact ab
  · rw [QPair.entry, k.H_self_axis t.b_mem t.div_b]
    simp only [insert_empty_eq, (h.single t).u_b, Quaternion.coe_one, QPair.entry, t.gram_bb]

end

/-! ## Symmetric and cross forms -/

lemma old_mem (hi : i ∈ divs s) : i ∈ divs (s ∪ t.scope) :=
  (divs_union s t).symm ▸ mem_union_left _ hi

lemma test_mem (hi : i ∈ t.scope) : i ∈ divs (s ∪ t.scope) :=
  (divs_union s t).symm ▸ mem_union_right _ hi

lemma width (hw : W.In s) (t : Test) (c d : ℝ) :
    (W + t.diag c d).In (s ∪ t.scope) :=
  (hw.mono subset_union_left).add ((t.diag_in ..).mono subset_union_right)

section

variable (h : IsXP τ K b s P) (ht : OK K b {t})
include h ht

lemma dis : Disjoint s t.scope := ht.disj_test.mono_left h.sub

lemma fresh (ok : OK K (b ∪ t.scope) {r}) : Fresh s t r where
  st := dis h ht
  sr := ok.disj_test.mono_left (h.sub.trans subset_union_left)
  tr := ok.disj_test.mono_left subset_union_right

variable [TestAPI]

lemma symmetric (hw : W.In s) (c d : ℝ) :
    H (s ∪ t.scope) (sym s t P) (W + t.diag c d) =
      (c+d) • H s P W + P ∅ W • t.gram := by
  have k := h.sym_xp ht
  have ho : (H s P W).On (divs s) := h.H_supp _
  apply ext (s := divs s) (l := t.scope)
  · rw [← divs_union]
    exact k.H_supp _
  · exact ((ho.mono subset_union_left).smul _).add
      ((t.gram_on.mono subset_union_right).smul _)
  · intro i hi j hj
    rw [entry_add, entry_smul, entry_smul,
      t.gram_on (disjoint_left.mp (dis h ht) (divs_sub hi)), smul_zero, add_zero]
    apply detect k (width hw ..) (old_mem hi) (old_mem hj)
    intro r ok ci cj
    have sp := h.sym_split ht ok
    rw [axes_singleton] at sp
    rw [(sp.op_left (r.op_on subset_union_right
      (Axis.support_row_subset (mem_union_left _ (divs_sub hi)))
      (Axis.support_row_subset (mem_union_left _ (divs_sub hj)))))
        (hw.mono subset_union_left) (t.diag_in ..),
      (h.qt.single t).diag, ← spec h hw (ok.weaken subset_union_left) hi hj ci cj,
      mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
    ring
  · intro i hi j hj
    rw [entry_add, entry_smul, entry_smul, h.H_on W (disjoint_right.mp (dis h ht) hi),
      smul_zero, zero_add]
    apply detect k (width hw ..) (test_mem hi) (test_mem hj)
    intro r ok ci cj
    have f := fresh h ht ok
    have sp := h.split_empty (ht.pair (ok.weaken subset_union_left) f.tr)
    rw [axes_insert, axes_singleton] at sp
    have ok' : OK Set.univ t.scope {r} := ok_singleton.mpr ⟨f.tr, .univ _⟩
    have e := spec (h.qt.xp_insert t) (t.diag_in c d) ok' (new_mem hi) (new_mem hj) ci cj
    rw [single h.qt] at e
    rw [f.even hw (f.op_new hi hj),
      (sp.op_right (r.op_on subset_union_right
        (Axis.support_row_subset (mem_union_left _ hi))
        (Axis.support_row_subset (mem_union_left _ hj))))
        hw ((t.diag_in ..).mono subset_union_left), ← e,
      mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
    ring
  · intro i hi j hj
    rw [entry_add, entry_smul, entry_smul, h.H_on W (disjoint_right.mp (dis h ht) hi),
      t.gram_on.right (disjoint_left.mp (dis h ht) (divs_sub hj)),
      smul_zero, smul_zero, zero_add]
    apply detect k (width hw ..) (test_mem hi) (old_mem hj)
    intro r ok _ _
    have f := fresh h ht ok
    rw [f.odd hw (f.op_cross hi (divs_sub hj)), mul_zero, Quaternion.re_zero, mul_zero]

variable (hx : RealRowIn s t.a.color x) (hw : W.In s) (c d : ℝ)
include hx hw

lemma mixed (ok : OK K (b ∪ t.scope) {r}) (hi : i ∈ t.scope)
    (ci : r.a.color = i.color) {y : MarkRow} (hy : RealRowIn s r.b.color y) :
    ((r.op i.row y * e x t.a.row) • P {t, r}) (W + t.diag c d) =
      -2 * ((r.q : ℍ) * (t.line i.qrow * H s P W x.toQ y.toQ)).re := by
  have f := fresh h ht ok
  have g := ok.weaken subset_union_left
  rcases t.mem_scope.mp hi with rfl | rfl
  · -- fork at a: peel u(a)
    have ra : RealRow t.a.color r.a.row := ci ▸ r.real_a
    have sp := h.split_insert g ht (by simpa using f.tr.symm)
    rw [axes_singleton] at sp
    have e : r.op t.a.row y * e x t.a.row = r.op x y * u t.a.row := by
      rw [mul_comm, e_comm x, Test.op, ← mul_assoc, e_fork t.real_a hx.1 ra,
        mul_assoc, mul_comm]
      rfl
    rw [e, (sp.ops (r.op_on subset_union_right (hx.2.trans subset_union_left)
        (hy.2.trans subset_union_left)) (.u t.good_a.2))
        (hw.mono subset_union_left) (t.diag_in c d),
      (h.qt.single t).u_a, mul_one, t.line_a, one_mul]
    exact (h.H_spec g (by rw [ci]; exact hx) hy hw).symm
  · -- path through t: unaffected by diagonal widths
    have ra : RealRow t.b.color r.a.row := ci ▸ r.real_a
    rw [t.line_b, ← mul_assoc, h.H_path ht g f.tr ci.symm hx hy hw,
      mul_comm _ (e x t.a.row), Test.op, ← mul_assoc, ← shift_apply', ← mul_smul,
      ← mul_assoc, mul_comm (shift _), ← Test.op, t.op_mul_shift_diag hx.1 ra]

lemma cross_formula :
    (H s P W).comp (t.linkMap x.toQ) =
      H s P W + (u x • P ∅) W • t.gram +
        H (s ∪ t.scope) (e x t.a.row • sym s t P) (W + t.diag c d) := by
  have k := (h.sym_xp ht).op
    (.e (hx.2.trans subset_union_left) (t.good_a.2.trans subset_union_right))
  rw [← h.H_diag hx]
  apply polarize (s := divs s) (h.H_supp _) ((dis h ht).mono_left divs_sub)
  · rw [← divs_union]
    exact k.H_supp _
  · intro i hi j hj
    apply detect k (width hw ..) (old_mem hi) (old_mem hj)
    intro r ok _ _
    have f := fresh h ht ok
    rw [mul_zero, Quaternion.re_zero, mul_zero, Pi.smul_apply, ← mul_smul]
    apply f.odd hw
    rw [map_mul, f.op_old (divs_sub hi) (divs_sub hj), f.cross_sign hx.2, mul_neg]
  · intro i hi j hj
    apply detect k (width hw ..) (test_mem hi) (test_mem hj)
    intro r ok _ _
    have f := fresh h ht ok
    rw [mul_zero, Quaternion.re_zero, mul_zero, Pi.smul_apply, ← mul_smul]
    apply f.odd hw
    rw [map_mul, f.op_new hi hj, f.cross_sign hx.2, mul_neg]
  · intro i hi j hj
    apply detect k (width hw ..) (test_mem hi) (old_mem hj)
    intro r ok ci cj
    have f := fresh h ht ok
    obtain ⟨hj, dj⟩ := mem_filter.mp hj
    rw [Pi.smul_apply, ← mul_smul, f.even hw, ← j.toQ_row]
    · exact mixed h ht hx hw c d ok hi ci (.axis hj cj.symm dj)
    · rw [map_mul, f.op_cross hi hj, f.cross_sign hx.2, neg_mul_neg]

lemma H_link :
    H (s ∪ t.scope) (link s t x P) (W + t.diag c d) =
      (H s P W).comp (t.linkMap x.toQ) + (c+d) • H s (u x • P) W := by
  have k := h.sym_xp ht
  have X : H (s ∪ t.scope) (u x • sym s t P) (W + t.diag c d) =
      (c+d) • H s (u x • P) W + (u x • P ∅) W • t.gram := by
    have hw' : (W + (1:ℝ) • FMat.outer x).In s := hw.add (.smul (.outer hx.2) _)
    have e := symmetric h ht hw' c d
    rw [h.H_affine hx.1.sqRow hx.2, Poly.add_smul_outer _ hx.1.sqRow,
      add_right_comm W, k.H_affine hx.1.sqRow (hx.2.trans subset_union_left),
      symmetric h ht hw, one_smul, one_smul, one_mul, smul_add, add_smul _ _ t.gram] at e
    exact add_left_cancel (e.trans (add_add_add_comm ..))
  have A : H (s ∪ t.scope) (u t.a.row • sym s t P) (W + t.diag c d) = H s P W := by
    have e := k.H_affine t.a.sqRow (t.good_a.2.trans subset_union_right)
      (W + t.diag c d) 1
    rw [one_smul, add_assoc, t.diag_add_sq_a, symmetric h ht hw,
      symmetric h ht hw, add_right_comm c, add_smul, one_smul, one_smul] at e
    exact add_left_cancel (e.symm.trans (add_right_comm ..))
  rw [cross_formula h ht hx hw c d, link, u_sub, add_smul, add_smul, H_add, H_add, X, A]
  abel

lemma link_eval :
    link s t x P ∅ (W + t.diag c d) = P ∅ W + (c+d) * (u x • P ∅) W := by
  have d' := dis h ht
  have zero := rad (h.H_on W) (disjoint_right.mp d' t.a_mem)
  have old : H s P W (x.toQ - t.a.qrow) (x.toQ - t.a.qrow) =
      ((u x • P ∅) W : ℍ) := by
    have z : H s P W x.toQ t.a.qrow = 0 := by rw [← QPair.herm, zero, star_zero]
    rw [QPair.sub_left, zero, sub_zero, QPair.sub_right, z, sub_zero, h.H_self hx W]
  have new : t.gram (x.toQ - t.a.qrow) (x.toQ - t.a.qrow) = 1 := by
    have e : t.line x.toQ = 0 :=
      t.line_eq_zero (by rw [MarkRow.toQ_support]; exact d'.mono_left hx.2)
    have e' : t.line (x.toQ - t.a.qrow) = -1 := by
      apply add_right_cancel (b := (1 : ℍ))
      rw [neg_add_cancel, ← t.line_a, ← t.line_add, sub_add_cancel, e]
    rw [t.gram_apply, e', star_neg, star_one, neg_mul_neg, one_mul]
  rw [link, Pi.smul_apply, ← (h.sym_xp ht).H_diag (Test.real_link hx), symmetric h ht hw,
    MarkRow.toQ_sub, t.a.toQ_row, QPair.diag, QPair.add_apply,
    QPair.smul_apply, QPair.smul_apply, old, new]
  simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_coe, Quaternion.re_one,
    smul_eq_mul, mul_one]
  rw [add_comm]

end

/-! ## Positivity -/

lemma unit_smul (q : ℍ) : ∃ (a : ℝ) (z : UQuat), q = a • (z : ℍ) := by
  by_cases h : q = 0
  · exact ⟨0, 1, by rw [h, zero_smul]⟩
  have h' := norm_ne_zero_iff.mpr h
  have e : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h']
  exact ⟨‖q‖, .mk _ e, (smul_inv_smul₀ h' q).symm⟩

lemma link_nonneg (h : IsXP τ K b s P) (hw : W.In s)
    (hn : ∀ ⦃T⦄, OK K b T → (P T).Nonneg W)
    (ht : OK K b {t}) (x : MarkRow) :
    ∀ ⦃T⦄, OK K (b ∪ t.scope) T → (link s t x P T).Nonneg W := by
  intro T ok
  obtain ⟨ok, dt⟩ := ok_block_union.mp ok
  have disj := disjoint_union_left.mpr ⟨dis h ht, dt.symm⟩
  rw [link, Pi.smul_apply, sym_formula (h.disj ok)]
  have a := hn (ok.insert ht dt)
  refine ((a.add (Poly.Nonneg.pre ?_ (Test.real_sign disj))).smul (by norm_num)).u _
  rw [Test.pull_sign_old disj (hw.projectWidth.mono subset_union_left)]
  exact Poly.nonneg_project.mpr a

variable [TestAPI]

/-- Successively realize quaternionic multiples as real rows of a fixed color. -/
lemma pos_aux (h : IsXP τ K b s P) (hw : W.In s)
    (hn : ∀ ⦃T⦄, OK K b T → (P T).Nonneg W)
    (hl : l ⊆ divs s) {k : Color} (hk : k ∈ K) (hx : RealRowIn s k x) (z : QRow) :
    0 ≤ (H s P W).diag (x.toQ + ∑ i ∈ l, z i • i.qrow) := by
  induction l using Finset.induction_on generalizing b s P x with
  | empty =>
    rw [sum_empty, add_zero, h.H_diag hx]
    exact ((hn .empty).u _).self
  | @insert i l hi ih =>
    obtain ⟨im, hl⟩ := insert_subset_iff.mp hl
    obtain ⟨im, di⟩ := mem_filter.mp im
    obtain ⟨a, q, e⟩ := unit_smul (z i)
    obtain ⟨t, ht⟩ := fresh_is (h.colors im di) hk b q
    have xi := RealRowIn.axis im ht.src.symm di
    have y : RealRowIn (s ∪ t.scope) k (x + a • t.b.row) :=
      (hx.mono subset_union_left).add
        ((RealRowIn.axis (mem_union_right _ t.b_mem) ht.dst t.div_b).smul a)
    have p := ih (h.link_xp ht.ok xi) (hw.mono subset_union_left) (link_nonneg h hw hn ht.ok _)
      (fun _ hj => old_mem (hl hj)) y
    have k := H_link h ht.ok xi hw 0 0
    rw [Test.diag_zero, add_zero, add_zero, zero_smul, add_zero, Axis.toQ_row] at k
    have sl : t.linkMap i.qrow (∑ j ∈ l, z j • j.qrow) = ∑ j ∈ l, z j • j.qrow := by
      -- identify with the original sum
      rw [map_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [map_smul, t.linkMap_of_notMem _
        (disjoint_left.mp (dis h ht.ok) (divs_sub (hl hj)))]
    have dx : Disjoint x.toQ.support t.scope := by
      rw [MarkRow.toQ_support]
      exact (dis h ht.ok).mono_left hx.2
    rw [k, QPair.diag, QPair.comp_apply, map_add, sl, MarkRow.toQ_add, map_add,
      t.linkMap_of_disjoint _ dx, MarkRow.toQ_smul, t.b.toQ_row,
      LinearMap.map_smul_of_tower, t.linkMap_b, ht.label] at p
    rw [sum_insert hi, e, smul_assoc, ← add_assoc]
    exact p

lemma pos (h : IsXP τ K b s P) (hw : W.In s)
    (hn : ∀ ⦃T⦄, OK K b T → (P T).Nonneg W) :
    (H s P W).Pos := by
  intro z
  have g : (H s P W).On (divs s) := h.H_supp W
  have e (i) (hi : i ∈ divs s) : z i = (∑ j ∈ divs s, z j • j.qrow) i := by
    simp [Finsupp.finsetSum_apply, Axis.qrow, Finsupp.single_apply, hi]
  rw [QPair.diag, g.congr e e]
  rcases (divs s).eq_empty_or_nonempty with he|⟨i, hi⟩
  · rw [he, sum_empty, QPair.zero_left, Quaternion.re_zero]
  · obtain ⟨im, di⟩ := mem_filter.mp hi
    simpa only [MarkRow.toQ_zero, zero_add, QPair.diag] using
      pos_aux h hw hn Subset.rfl (h.colors im di) .zero z

end OAI.NumberTheory.BSD.EP.LinkProof

namespace OAI.NumberTheory.BSD.EP

public theorem linkAPI [TestAPI] : LinkAPI where
  H_single := LinkProof.single
  H_sym {_ _ _ _ _} h {_ _} ht hw := LinkProof.symmetric h ht hw
  H_link {_ _ _ _ _} h {_ _ _} ht hx := LinkProof.H_link h ht hx
  link_eval {_ _ _ _ _} h {_ _ _} ht hx := LinkProof.link_eval h ht hx
  H_pos h := LinkProof.pos h

end OAI.NumberTheory.BSD.EP
