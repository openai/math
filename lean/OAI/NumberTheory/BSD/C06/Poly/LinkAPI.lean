module

public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.AG.Widths.Restrict

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open scoped Quaternion

/-! ## Standard Gram for one test -/

namespace Test

variable (t : Test)

/-- Row onto a single quaternionic line. -/
@[expose] def line (x : QRow) : ℍ := x t.a + x t.b * (t.q : ℍ)

lemma line_add (x y : QRow) : t.line (x+y) = t.line x + t.line y := by
  simp only [line, Finsupp.add_apply, add_mul]
  exact add_add_add_comm ..

lemma line_smul (p : ℍ) (x : QRow) : t.line (p • x) = p * t.line x := by
  simp only [line, Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_add]

@[simp] lemma line_a : t.line t.a.qrow = 1 := by
  simp [line, Axis.qrow, t.ne]

@[simp] lemma line_b : t.line t.b.qrow = (t.q : ℍ) := by
  simp [line, Axis.qrow, t.ne.symm]

lemma line_of_notMem {i : Axis} (hi : i ∉ t.scope) : t.line i.qrow = 0 := by
  rw [mem_scope, not_or] at hi
  simp [line, Axis.qrow, hi]

lemma line_eq_zero {x : QRow} (hx : Disjoint x.support t.scope) : t.line x = 0 := by
  have h (i : Axis) (hi : i ∈ t.scope) : x i = 0 :=
    Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hx hi)
  rw [line, h _ t.a_mem, h _ t.b_mem, zero_mul, zero_add]

/-- Standard Gram: diagonal entries 1, `(b,a)` entry the label. -/
def gram : QPair :=
  .mk (fun x y => t.line x * star (t.line y)) {
    herm := fun x y => by rw [star_mul, star_star]
    add_left := fun x y z => by rw [line_add, add_mul]
    smul_left := fun p x y => by rw [line_smul, mul_assoc]
  }

lemma gram_apply (x y : QRow) : t.gram x y = t.line x * star (t.line y) :=
  QPair.mk_apply ..

@[simp] lemma gram_aa : t.gram t.a.qrow t.a.qrow = 1 := by
  rw [gram_apply, line_a, star_one, mul_one]

@[simp] lemma gram_ba : t.gram t.b.qrow t.a.qrow = (t.q : ℍ) := by
  rw [gram_apply, line_b, line_a, star_one, mul_one]

@[simp] lemma gram_ab : t.gram t.a.qrow t.b.qrow = star (t.q : ℍ) := by
  rw [gram_apply, line_a, line_b, one_mul]

@[simp] lemma gram_bb : t.gram t.b.qrow t.b.qrow = 1 := by
  rw [gram_apply, line_b, ← UQuat.inv_eq_star, mul_inv_cancel₀ t.q.coe_ne_zero]

lemma gram_on : t.gram.On t.scope := by
  intro i hi j
  rw [QPair.entry, gram_apply, t.line_of_notMem hi, zero_mul]

/-- Identification of both marks (`x`, label times `x`). -/
def linkMap (x : QRow) : QRow →ₗ[ℍ] QRow :=
  Finsupp.linearCombination ℍ fun i =>
    if i = t.a then x else if i = t.b then (t.q : ℍ) • x else i.qrow

lemma linkMap_qrow (x : QRow) (i : Axis) :
    t.linkMap x i.qrow =
      if i = t.a then x else if i = t.b then (t.q : ℍ) • x else i.qrow := by
  rw [linkMap, Axis.qrow, Finsupp.linearCombination_single, one_smul]
  rfl

@[simp] lemma linkMap_a (x : QRow) : t.linkMap x t.a.qrow = x := by
  rw [linkMap_qrow, ite_eq_left rfl]

@[simp] lemma linkMap_b (x : QRow) : t.linkMap x t.b.qrow = (t.q : ℍ) • x := by
  rw [linkMap_qrow, ite_eq_right t.ne.symm, ite_eq_left rfl]

lemma linkMap_of_notMem (x : QRow) {i : Axis} (hi : i ∉ t.scope) :
    t.linkMap x i.qrow = i.qrow := by
  rw [mem_scope, not_or] at hi
  rw [linkMap_qrow, ite_eq_right hi.1, ite_eq_right hi.2]

lemma linkMap_of_disjoint (x : QRow) {y : QRow} (hy : Disjoint y.support t.scope) :
    t.linkMap x y = y := by
  rw [← QRow.sum_support y, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, t.linkMap_of_notMem _ (Finset.disjoint_left.mp hy hi)]

end Test

/-! ## Linking -/

/-- Negate test axes only. -/
@[expose] def Test.sign (t : Test) (s : Scope) : Width :=
  projW s - projW t.scope

/-- Insert test and symmetrize at its pair of axes.
Use `IsXP.sym_xp` for consistent extension. -/
@[expose] def sym (s : Scope) (t : Test) (P : Family) : Family :=
  fun T => (1/2 : ℝ) • (P (insert t T) +
    pre (t.sign s + projW (axes T)) (P (insert t T)))

/-- Insert test, symmetrize, and take a derivative. -/
@[expose] def link (s : Scope) (t : Test) (x : MarkRow) (P : Family) : Family :=
  u (x - t.a.row) • sym s t P

section

variable {s b s' : Scope} {t : Test} {x : MarkRow} {W : Width}

lemma projW_empty : projW ∅ = 0 := by
  ext i j : 1
  rw [FMat.proj_apply]
  simp

namespace Test

lemma star_sign (t : Test) (s : Scope) : star (t.sign s) = t.sign s := by
  rw [sign, star_sub, FMat.star_proj, FMat.star_proj]

lemma sign_in (t : Test) (s : Scope) : (t.sign s).In (s ∪ t.scope) :=
  .sub (.mono .proj Finset.subset_union_left) (.mono .proj Finset.subset_union_right)

lemma good_sign (d : Disjoint s t.scope) : GoodSubst (t.sign s) := by
  rw [sign, sub_eq_add_neg]
  exact .add_disjoint .proj (.neg .proj) FMat.In.proj.1 FMat.In.proj.neg.1 d

lemma real_sign (d : Disjoint s t.scope) : RealSubst (t.sign s) :=
  (good_sign d).toRealSubst

lemma sign_union (t : Test) (d : Disjoint s s') :
    t.sign (s ∪ s') = t.sign s + projW s' := by
  rw [sign, sign, projW_disj_union d, add_sub_right_comm]

lemma sign_old (d : Disjoint s t.scope) {i : Axis} (hi : i ∈ s) (j : Axis) :
    t.sign s i j = projW s i j := by
  rw [sign, FMat.sub_apply, FMat.proj_apply t.scope]
  simp [Finset.disjoint_left.mp d hi]

lemma sign_new (d : Disjoint s t.scope) {i : Axis} (hi : i ∈ t.scope) (j : Axis) :
    t.sign s i j = (-projW t.scope) i j := by
  rw [sign, FMat.sub_apply, FMat.neg_apply, FMat.proj_apply s]
  simp [Finset.disjoint_left.mp d.symm hi]

lemma pull_sign_old (d : Disjoint s t.scope) (hW : W.In s) : pullW (t.sign s) W = W :=
  (hW.pullW_congr fun _ hi => sign_old d hi).trans hW.pullW_proj

lemma pull_sign_new (d : Disjoint s t.scope) (hW : W.In t.scope) : pullW (t.sign s) W = W := by
  rw [hW.pullW_congr (fun _ hi => sign_new d hi), pullW, star_neg,
    FMat.neg_mul, FMat.neg_mul, FMat.mul_neg, neg_neg]
  exact hW.pullW_proj

lemma pre_sign (d : Disjoint s t.scope) (p : Poly) (W : Width) :
    pre (t.sign s) p W = p (pullW (t.sign s) W) :=
  pre_star (real_sign d) (by rw [star_sign]; exact real_sign d) _ _

lemma real_link (hx : RealRowIn s t.a.color x) :
    RealRowIn (s ∪ t.scope) t.a.color (x - t.a.row) :=
  (hx.mono Finset.subset_union_left).sub
    (.axis (Finset.mem_union_right _ t.a_mem) rfl t.div_a)

end Test

variable {τ P : Family} {K : Set Color}

lemma IsXP.sym_xp (h : IsXP τ K b s P) (ht : OK K b {t}) :
    IsXP τ K (b ∪ t.scope) (s ∪ t.scope) (sym s t P) := by
  have d : Disjoint s t.scope := ht.disj_test.mono_left h.sub
  have k := h.insert ht
  exact (k.add (k.pre (Test.real_sign d) (t.sign_in s) k.sub k.colors)).smul (1/2)

lemma IsXP.link_xp (h : IsXP τ K b s P) (ht : OK K b {t}) (hx : RealRowIn s t.a.color x) :
    IsXP τ K (b ∪ t.scope) (s ∪ t.scope) (link s t x P) :=
  (h.sym_xp ht).op (.u (Test.real_link hx).2)

lemma sym_formula {T : Finset Test} (d : Disjoint s (axes T)) (t : Test) (P : Family) :
    sym s t P T = (1/2 : ℝ) • (P (insert t T) +
      pre (t.sign (s ∪ axes T)) (P (insert t T))) := by rw [sym, t.sign_union d]

lemma sym_empty (s : Scope) (t : Test) (P : Family) :
    sym s t P ∅ = (1/2 : ℝ) • (P {t} + pre (t.sign s) (P {t})) := by
  simp [sym, projW_empty]

lemma IsXP.sym_split (h : IsXP τ K b s P) (ht : OK K b {t})
    {T : Finset Test} (hT : OK K (b ∪ t.scope) T) :
    Split (s ∪ axes T) t.scope (sym s t P T) (P T) (τ {t}) := by
  obtain ⟨g, d⟩ := ok_block_union.mp hT
  have d' : Disjoint (s ∪ axes T) t.scope :=
    Finset.disjoint_union_left.mpr ⟨ht.disj_test.mono_left h.sub, d.symm⟩
  intro U V hU hV
  rw [sym_formula (h.disj g), Poly.smul_apply, Poly.add_apply,
      Test.pre_sign d', pullW_add, Test.pull_sign_old d' hU, Test.pull_sign_new d' hV,
      h.split_insert g ht d.symm hU hV]
  rw [← two_mul, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]

lemma IsXP.sym_eval (h : IsXP τ K b s P) (ht : OK K b {t})
    (hW : W.In s) (r d : ℝ) :
    sym s t P ∅ (W + t.diag r d) = P ∅ W * (r + d) := by
  rw [h.sym_split ht .empty (hW.mono Finset.subset_union_left) (t.diag_in r d),
      (h.qt.single t).diag]

end

/-! ## Linking and positivity formulas -/

class LinkAPI : Prop where
  H_single {τ} (h : QT τ) (t : Test) (r d : ℝ) :
    H t.scope (fun T => τ (insert t T)) (t.diag r d) = t.gram
  H_sym {τ K b s P} (h : IsXP τ K b s P) {t : Test} {W : Width}
    (ht : OK K b {t}) (hW : W.In s) (r d : ℝ) :
    H (s ∪ t.scope) (sym s t P) (W + t.diag r d) =
      (r+d) • H s P W + P ∅ W • t.gram
  H_link {τ K b s P} (h : IsXP τ K b s P) {t : Test} {x : MarkRow} {W : Width}
    (ht : OK K b {t}) (hx : RealRowIn s t.a.color x) (hW : W.In s) (r d : ℝ) :
    H (s ∪ t.scope) (link s t x P) (W + t.diag r d) =
      (H s P W).comp (t.linkMap x.toQ) + (r+d) • H s (u x • P) W
  link_eval {τ K b s P} (h : IsXP τ K b s P) {t : Test} {x : MarkRow} {W : Width}
    (ht : OK K b {t}) (hx : RealRowIn s t.a.color x) (hW : W.In s) (r d : ℝ) :
    link s t x P ∅ (W + t.diag r d) =
      P ∅ W + (r+d) * (u x • P ∅) W
  H_pos {τ K b s P} (h : IsXP τ K b s P) {W : Width} (hW : W.In s)
    (hn : ∀ ⦃T⦄, OK K b T → (P T).Nonneg W) :
    (H s P W).Pos

namespace QT
export LinkAPI (H_single)
end QT

namespace IsXP
export LinkAPI (H_sym H_link link_eval H_pos)
end IsXP

variable [LinkAPI]
variable {s b : Scope} {K : Set Color} {τ P : Family} {t : Test} {x : MarkRow} {W : Width}

lemma IsXP.H_link_old (h : IsXP τ K b s P)
    (ht : OK K b {t}) (hx : RealRowIn s t.a.color x) (hW : W.In s) :
    H (s ∪ t.scope) (link s t x P) W = (H s P W).comp (t.linkMap x.toQ) := by
  simpa only [Test.diag_zero, add_zero, zero_smul] using h.H_link ht hx hW 0 0

lemma IsXP.link_eval_old (h : IsXP τ K b s P)
    (ht : OK K b {t}) (hx : RealRowIn s t.a.color x) (hW : W.In s) :
    link s t x P ∅ W = P ∅ W := by
  simpa only [Test.diag_zero, add_zero, zero_mul] using h.link_eval ht hx hW 0 0

end
end OAI.NumberTheory.BSD.EP
