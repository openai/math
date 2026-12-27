module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Pairs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar

/-!
# Polar pair and graded outcomes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

open Polar _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree
open scoped BigOperators

variable {S : Series σ} {t : Stats C} {d : ℕ}

lemma root_inv {f : Path d → Subobject X} (h : ∀ i, A.Inv ∅ (f i)) (x) :
    A.Inv ∅ (root f x) :=
  Tree.rel (g := f) (fun U _ => A.Inv ∅ U)
    (fun u v => u.inf v) (fun u v => u.sup v) h x

variable [Uncountable I] [S.Bond C]

lemma Exact.grade_polar (ex : S.Exact t.r A)
    {f g : Path d → Subobject X} (hf : ∀ i, A.Inv ∅ (f i)) (hg : ∀ i, A.Inv ∅ (g i))
    (e : ∀ i, f i ≤ g i) (j) :
    𝔼 i, S.f t.e (A.grade (f i) (g i)) j ≤
      𝔼 x, S.f t.e (A.grade (root f x) (root g x)) j := by
  induction d with
  | zero => rw [start, start, root_empty, root_empty]
  | succ d ih =>
    have u b : ∀ i, A.Inv ∅ ((f ∘ cons b) i) := fun i => hf _
    have v b : ∀ i, A.Inv ∅ ((g ∘ cons b) i) := fun i => hg _
    have k b : ∀ i, (f ∘ cons b) i ≤ (g ∘ cons b) i := fun i => e _
    rw [average,average, Finset.expect_add_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (add_le_add (ih (u false) (v false) (k false)) (ih (u true) (v true) (k true))).trans
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [root_cons,root_cons,root_cons,root_cons]
    exact ex.grade_pair (root_inv (u _) _) (root_inv (v _) _) (Tree.mono (k _) _)
      (root_inv (u _) _) (root_inv (v _) _) (Tree.mono (k _) _) j

namespace Batch

variable (G : S.Batch t.r A d) (i : ℤ)

/-- Results of tree and grading. -/
abbrev Outcome := Path d × Fin (G.grid i).n

/-- Random single cut produced. Use `bd` to get U, `cyc` to get V. -/
def graded (c : BZ) (x : G.Outcome i) : Subobject X :=
  ((G.grid i).rows X).part x.2 (G.result A i c x.1)

section
omit [Uncountable I] [S.Bond C]

lemma leaf_le (l) : G.leaf A i .bd l ≤ G.leaf A i .cyc l :=
  Rows.cut_mono _ (S.bd_le (G.atB l) i)

lemma leaf_inv (c l) : (A.array (G.grid i)).Inv ∅ (G.leaf A i c l) :=
  ((G.axis i l).align A ∅).cut (S.inv_probe (by simpa using G.atB l) (by simp) i c)

lemma result_le (x) : G.result A i .bd x ≤ G.result A i .cyc x :=
  Tree.mono (G.leaf_le i) x

lemma result_inv (c x) : (A.array (G.grid i)).Inv ∅ (G.result A i c x) :=
  root_inv (G.leaf_inv i c) x

lemma graded_le (x) : G.graded i .bd x ≤ G.graded i .cyc x :=
  Rows.part_mono _ _ (G.result_le i _)

lemma graded_inv (c x) : A.Inv ∅ (G.graded i c x) :=
  (A.align_array _ _).part (G.result_inv i c _) _

lemma distribute (f : G.Outcome i → ℝ) :
    (G.grid i).n * 𝔼 x, f x = 𝔼 y, ∑ k, f (y,k) := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [← Fintype.card_mul_expect, Fintype.card_fin]

end

namespace Common

variable {G i} {a : Profile} (h : G.Common i a)
include h

lemma sum_sizes (c x) :
    ∑ k, t.r.size (G.graded i c (x,k)) = z a.p x * ((G.grid i).n * t.r X) :=
  ((t.fin _).sum_size_part ((G.grid i).rows X) (G.result A i c x)).trans (h.size c x)

lemma equal_size (x) :
    t.r.size (G.graded i .bd x) = t.r.size (G.graded i .cyc x) := by
  obtain ⟨x,k⟩ := x
  refine (Finset.sum_eq_sum_iff_of_le ?_).mp ((h.sum_sizes .bd x).trans
    (h.sum_sizes .cyc x).symm) k (Finset.mem_univ _)
  exact fun _ _ => (t.fin X).size_mono (G.graded_le ..)

variable (p : 0 < (a.n : ℝ))
include p

omit [Uncountable I] [S.Bond C] in
lemma nonempty : Nonempty (G.Outcome i) := by
  have : Nonempty (Fin (G.grid i).n) := ⟨⟨0,Nat.cast_pos.mp (h.grid_pos p)⟩⟩
  unfold Outcome
  infer_instance

lemma tilt (one : t.r X = 1) (c) :
    𝔼 x, (t.r.size (G.graded i c x) * (1 - t.r.size (G.graded i c x))) ≤ (9/10)^d := by
  apply le_of_mul_le_mul_left _ (h.grid_pos p)
  rw [G.distribute]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polar h.interval d) (h.grid_pos p).le)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ => ?_
  let q := z a.p x
  have e : q ∈ Set.Icc (0:ℝ) 1 := z_mem h.interval x
  have b (y : ℝ) : y*(1-y) ≤ (1-2*q)*y + q*q := by nlinarith [sq_nonneg (y-q)]
  apply (Finset.sum_le_sum fun _ _ => b _).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.sum_sizes, one, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have k : q*(1-q) ≤ v q := by rw [← sq_v e]; nlinarith [v_le e, v_nonneg q]
  apply le_trans _ (mul_le_mul_of_nonneg_left k (h.grid_pos p).le)
  exact le_of_eq (by ring)

lemma height (one : t.r X = 1) (w : Height t X) (c) {K : ℝ}
    (bound : ∀ l, w.val (S.row (G.b l) X i) (S.probe (G.b l) A i c) ≤ a.n * K) :
    𝔼 x, w.one (G.graded i c x) ≤ K + 10 := by
  apply le_of_mul_le_mul_left _ (h.grid_pos p)
  rw [G.distribute]
  let g := G.grid i
  let H := w.val (g.rows X)
  calc
    _ ≤ 𝔼 x, H (G.result A i c x) :=
      Finset.expect_le_expect fun x _ => w.grade (g.rows X) (G.result A i c x)
    _ ≤ (𝔼 l, H (G.leaf A i c l)) + 10 * v a.p * t.r (g.obj X) := h.high w c
    _ ≤ _ := by
      rw [t.r.tray, one, mul_one, mul_add, mul_comm _ 10]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (h.grid_pos p).le)
      · refine Finset.expect_le (by simp) fun l _ => ?_
        unfold H leaf
        rw [w.replicate ((G.axis i l).grid X), ← h.card l,mul_assoc]
        exact mul_le_mul_of_nonneg_left (bound l) (by positivity)
      · linarith [v_le h.interval]

lemma gain (j) {u : ℝ} (b : ∀ l, a.n * u ≤ S.f t.e (S.co (G.b l) A i) j) :
    u ≤ 𝔼 x, S.f t.e (A.grade (G.graded i .bd x) (G.graded i .cyc x)) j := by
  let g := G.grid i
  let F U V := S.f t.e ((A.array g).grade U V) j
  apply le_of_mul_le_mul_left _ (h.grid_pos p)
  rw [G.distribute]
  calc
    _ ≤ 𝔼 l, F (G.leaf A i .bd l) (G.leaf A i .cyc l) := by
      refine Finset.le_expect (by simp) fun l _ => ?_
      unfold F leaf
      rw [← h.card l, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (b l) (by positivity)).trans_eq (S.f_grade_cut t.e
        (G.ex.step _ _).valid (G.ex.array g).valid (S.inv_bd₀ (G.atB l) i)
        (S.inv_cyc₀ (G.atB l) i) ((G.axis i l).align A _) j).symm
    _ ≤ 𝔼 x, F (G.result A i .bd x) (G.result A i .cyc x) :=
      (G.ex.array g).grade_polar (G.leaf_inv i .bd) (G.leaf_inv i .cyc) (G.leaf_le i) j
    _ ≤ _ := Finset.expect_le_expect fun x _ =>
      (G.ex.array g).grade_rows (G.result_inv i .bd x) (G.result_inv i .cyc x)
        (G.result_le i x) (A.align_array g _) j

end Common
end Batch
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
