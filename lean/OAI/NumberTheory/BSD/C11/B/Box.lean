module
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import OAI.NumberTheory.BSD.C11.B.Bounded
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius

universe u

variable {ι : Type} [Fintype ι] {L : Type u} [RankLat L]
  (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)

/-- A horizontal system realizing the pressure at probe `x`. -/
structure Horizontal (x : QCol ι) {M : Type*} [RankLat M] (i : L → M) (h : Degree M) : Prop where
  embed : ShaFiniteness.Embed 1 i
  closed : h.Closed
  agree : ∀ U, D.reg U → h.reg (i U) ∧ h.d (i U) = (D.probe x).d U
  pressure (t : ℝ) (p : Penalty L) :
    (∀ U ∈ p, D.reg U) → h.pressure t (p.push i) = W x t p

structure BoxBase : Prop where
  closed : D.Closed
  top : D.d ⊤ = 0
  horizontal (x : QCol ι) :
    ∃ (M : Type u) (_ : RankLat M) (i : L → M) (h : Degree M), Horizontal D W x i h
  continuous (p : Penalty L) : (∀ U ∈ p, D.reg U) →
    Continuous (fun v : QCol ι × ℝ => W v.1 v.2 p)
  scale (x : QCol ι) (t : ℝ) (p : Penalty L) : (∀ U ∈ p, D.reg U) →
    ∀ r : ℝ, 0 < r →
      W (r • x) (r^2 * t) (p.scale (r^2)) = r^2 * W x t p

structure BoxField (a : ℝ) (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    : Prop extends BoxBase D W where
  pos : 0 < a
  width (x : QCol ι) :
    W x (-(a * ‖x‖^2)) 0 = 0 ∧ W x (a * ‖x‖^2) 0 = a * ‖x‖^2 * total L

variable {D W} {x : QCol ι} {M : Type*} [RankLat M] {i : L → M} {h : Degree M}
  {a : ℝ}

lemma Horizontal.len_eq (k : Horizontal D W x i h) (U : L) : len (i U) = len U := by
  simpa using k.embed.len_eq U

lemma Horizontal.total_eq (k : Horizontal D W x i h) : total M = total L := by
  simpa only [k.embed.top, len_top] using k.len_eq ⊤

lemma Horizontal.d_top (k : Horizontal D W x i h) (q : BoxBase D W) : h.d ⊤ = 0 := by
  simpa [k.embed.top, q.top] using (k.agree _ D.reg_top).2

lemma Horizontal.call (k : Horizontal D W x i h) (t : ℝ) :
    h.call t = W x (-t) 0 := by
  simpa [Degree.pressure_zero] using k.pressure (-t) 0 (by simp)

lemma Horizontal.bounded_iff (k : Horizontal D W x i h) (q : BoxBase D W)
    {C : ℝ} (hC : 0 ≤ C) :
    h.Bounded C ↔ W x (-C) 0 = 0 ∧ W x C 0 = C * total L := by
  rw [Degree.bounded_iff_calls, and_iff_right hC, Degree.put_eq, k.call, k.call,
    k.d_top q, k.total_eq, neg_neg, neg_mul, sub_zero, ← sub_eq_add_neg, sub_eq_zero]
  exact and_comm

lemma BoxField.bounded (q : BoxField a D W) (k : Horizontal D W x i h) :
    h.Bounded (a * ‖x‖^2) :=
  (k.bounded_iff q.toBoxBase (mul_nonneg q.pos.le (sq_nonneg _))).mpr (q.width x)

lemma BoxField.bounded_probe (q : BoxField a D W) (x : QCol ι) :
    (D.probe x).Bounded (a * ‖x‖^2) := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  exact (q.bounded k).transfer _ k.embed.top k.len_eq k.agree

open scoped RealInnerProductSpace

lemma BoxField.bounded_scalar (q : BoxField a D W) (X : QHerm ι) (hX : 0 ≤ X) :
    (D.scalar X hX).Bounded (a * X.trace) := by
  classical
  have e : ⟪(1 : QHerm ι),X⟫ = X.trace := by simp [QHerm.inner_eq_qtr, QHerm.trace]
  have test {A : QHerm ι} {r : ℝ} (h : ∀ x, A.eval x ≤ a * ‖x‖^2 * r) :
      ⟪A,X⟫ ≤ a * X.trace * r := by
    have ht : A ≤ (a * r) • (1 : QHerm ι) := by
      intro x
      rw [QHerm.eval_smul, QHerm.eval_one]
      exact (h x).trans_eq (by ring)
    exact (QHerm.inner_le_left ht hX).trans_eq (by rw [real_inner_smul_left, e]; ring)
  constructor
  · rw [← e]
    exact mul_nonneg q.pos.le (QHerm.inner_nonneg zero_le_one hX)
  · intro U hU
    rw [QDegree.d_scalar, QDegree.d_scalar, ← inner_sub_left]
    exact test fun x => by
      rw [QHerm.eval_sub, ← QDegree.d_probe, ← QDegree.d_probe]
      exact (q.bounded_probe x).lower hU
  · intro U hU
    rw [QDegree.d_scalar]
    exact test fun x => by rw [← QDegree.d_probe]; exact (q.bounded_probe x).upper hU

end OAI.NumberTheory.BSD.C10
