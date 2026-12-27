module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Negative-log norm bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

/-- Valuation ≥ b (negative log norm, nats), including the case of norm zero. -/
def Deep {A : Type*} [Norm A] (b : ℝ) (x : A) : Prop := ‖x‖ ≤ Real.exp (-b)

namespace Deep

variable {A B : Type*} {a b : ℝ}

section
variable [Norm A] [Norm B] {x : A} {y : B}

lemma norm_le (h : Deep b x) : ‖x‖ ≤ Real.exp (-b) := h

lemma mono (h : Deep b x) (hab : a ≤ b) : Deep a x :=
  h.norm_le.trans (Real.exp_le_exp.mpr (neg_le_neg hab))

lemma of_norm_le (h : Deep b x) (hy : ‖y‖ ≤ ‖x‖) : Deep b y :=
  hy.trans h.norm_le

lemma zero_iff : Deep 0 x ↔ ‖x‖ ≤ 1 := by simp [Deep]

lemma of_log (x : A) : Deep (-Real.log ‖x‖) x := by
  rw [Deep, neg_neg]
  exact Real.le_exp_log _

lemma exists_deep (x : A) : ∃ b : ℝ, Deep b x := ⟨_, of_log x⟩

lemma norm_le_of_forall (h : ∀ b, Deep b x → Deep b y) (hn : 0 ≤ ‖x‖) : ‖y‖ ≤ ‖x‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  simpa [Deep, Real.exp_log (hn.trans_lt hc)] using h (-Real.log c)
    (by simpa [Deep, Real.exp_log (hn.trans_lt hc)] using hc.le)

lemma of_forall_lt (h : ∀ a < b, Deep a x) : Deep b x := by
  let f : ℝ → ℝ := fun b ↦ Real.exp (-b)
  have ht : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin h)

end

section
variable [SeminormedAddCommGroup A] {x y : A}

@[simp] lemma zero (b : ℝ) : Deep b (0:A) := by simp [Deep, (Real.exp_pos _).le]

@[simp] lemma neg_iff : Deep b (-x) ↔ Deep b x := by simp [Deep]
lemma neg (h : Deep b x) : Deep b (-x) := neg_iff.mpr h

lemma isClosed (b : ℝ) : IsClosed {x : A | Deep b x} :=
  isClosed_le continuous_norm continuous_const

variable [IsUltrametricDist A]

lemma add (hx : Deep b x) (hy : Deep b y) : Deep b (x+y) :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma sub (hx : Deep b x) (hy : Deep b y) : Deep b (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, Deep b (f i)) : Deep b (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Deep b) (fun _ _ ↦ add) (zero b) h

lemma of_sub (hx : Deep b (x-y)) (hy : Deep b y) : Deep b x := by simpa using hx.add hy

lemma iff_of_sub (hx : Deep b (x-y)) : Deep b x ↔ Deep b y :=
  ⟨by intro h; simpa using h.sub hx, hx.of_sub⟩

end

section
variable [NormedAddCommGroup A] {x y : A}

lemma eq_zero (h : ∀ b, Deep b x) : x = 0 := by
  have : ‖x‖ ≤ ‖(0:A)‖ := norm_le_of_forall (fun b _ ↦ h b) (norm_nonneg _)
  simpa using this

lemma eq (h : ∀ b, Deep b (x-y)) : x = y := sub_eq_zero.mp (eq_zero h)

end

section
variable [SeminormedRing A] {x y : A}

lemma mul (hx : Deep a x) (hy : Deep b y) : Deep (a+b) (x*y) :=
  (norm_mul_le x y).trans <| by
    rw [neg_add, Real.exp_add]
    exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

variable [NormOneClass A]

@[simp] lemma one_iff : Deep b (1:A) ↔ b ≤ 0 := by simp [Deep, Real.one_le_exp_iff]

lemma one : Deep 0 (1:A) := one_iff.mpr le_rfl

lemma pow (hx : Deep b x) (n : ℕ) : Deep (n*b) (x^n) := by
  rw [Deep, ← mul_neg, Real.exp_nat_mul]
  exact (norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)

omit [NormOneClass A] in
lemma of_pow {n : ℕ} (hn : n ≠ 0) (hnm : ‖x^n‖ = ‖x‖^n) (h : Deep (n*b) (x^n)) : Deep b x := by
  rw [Deep, hnm, ← mul_neg, Real.exp_nat_mul] at h
  exact le_of_pow_le_pow_left₀ hn (Real.exp_pos _).le h

end

lemma prod [SeminormedCommRing A] [NormOneClass A]
    {ι : Type*} {s : Finset ι} {f : ι → A} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deep (d i) (f i)) :
    Deep (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma smul [SeminormedRing A] [SeminormedAddCommGroup B] [Module A B] [IsBoundedSMul A B]
    {x : A} {y : B} (hx : Deep a x) (hy : Deep b y) :
    Deep (a+b) (x • y) := by
  rw [Deep, neg_add, Real.exp_add]
  exact (norm_smul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

@[simp] lemma algebraMap_iff [NormedField A] [NormedRing B]
    [NormedAlgebra A B] [NormOneClass B] {x : A} :
    Deep b (algebraMap A B x) ↔ Deep b x := by simp [Deep]

end Deep

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
