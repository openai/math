module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Divisor

/-!
# Gauss value on disks

Values here not rescaled; users can divide by the factorial scale.
See [Inversion](Inversion.lean) for the series formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
variable (P : Pencil)

/-- Root value, used only for nonzero sections. -/
def root (v : AbsPlace) (s : P.USec) : ℝ :=
  ⨅ m : s.uni.support, - Real.log (v.abs (s.uni m))

open Classical in
def cap (v : AbsPlace) (x y : P.Point) (t : ℝ) : ℝ :=
  if x = y then t else min t (P.contact v x y)

def gauss (v : AbsPlace) (s : P.USec) (x : P.Point) (t : ℝ) : ℝ :=
  P.root v s + s.zeros.sum (fun y n => n * P.cap v x y t)

@[simp] lemma cap_self (v : AbsPlace) (x : P.Point) (t : ℝ) : P.cap v x x t = t :=
  _root_.ite_eq_left rfl

lemma cap_nonneg (v : AbsPlace) (x y : P.Point) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ P.cap v x y t := by
  unfold cap
  split
  · exact ht
  · exact le_min ht (P.contact_nonneg v x y)

@[simp] lemma cap_zero (v : AbsPlace) (x y : P.Point) :
    P.cap v x y 0 = 0 := by simp [cap, P.contact_nonneg v]

@[simp] lemma gauss_zero (v : AbsPlace) (s : P.USec) (x : P.Point) :
    P.gauss v s x 0 = P.root v s := by simp [gauss]

lemma root_bound (v : AbsPlace) (s : P.USec) (m : P.Mon) :
    v.abs (s.uni m) ≤ Real.exp (-P.root v s) := by
  by_cases hm : s.uni m = 0
  · simp [hm, (Real.exp_pos _).le]
  rw [← Real.log_le_iff_le_exp (v.abs.pos hm), le_neg]
  exact ciInf_le (Set.finite_range _).bddBelow (⟨m, Finsupp.mem_support_iff.mpr hm⟩ : s.uni.support)

lemma le_root_iff (v : AbsPlace) {s : P.USec} (h : s ≠ 0) {t : ℝ} :
    t ≤ P.root v s ↔ ∀ m, v.abs (s.uni m) ≤ Real.exp (-t) := by
  refine ⟨fun h m => (P.root_bound v s m).trans (Real.exp_le_exp.mpr (neg_le_neg h)), ?_⟩
  have : Nonempty (s.uni.support : Type) := by rw [Finset.nonempty_coe_sort,Finsupp.support_nonempty_iff]; simpa using h
  intro h
  apply le_ciInf
  intro m
  rw [le_neg, Real.log_le_iff_le_exp (v.abs.pos (Finsupp.mem_support_iff.mp m.property))]
  exact h m

lemma root_nonneg_iff (v : AbsPlace) {s : P.USec} (h : s ≠ 0) :
    0 ≤ P.root v s ↔ ∀ m, v.abs (s.uni m) ≤ 1 := by
  simp [P.le_root_iff v h]

lemma root_smul (v : AbsPlace) {s : P.USec} (h : s ≠ 0) {a : Qbar} (ha : a ≠ 0) :
    P.root v (a • s) = P.root v s - Real.log (v.abs a) := by
  apply eq_of_forall_le_iff
  intro r
  rw [le_sub_iff_add_le, P.le_root_iff v h, P.le_root_iff v (smul_ne_zero ha h)]
  simp_rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
    neg_add',sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log (v.abs.pos ha),
    ← div_eq_mul_inv,le_div_iff₀' (v.abs.pos ha)]

lemma gauss_smul (v : AbsPlace) {s : P.USec} {n : ℕ} (hs : s.Pure (fun _ => n)) (h : s ≠ 0)
    {a : Qbar} (ha : a ≠ 0) (x : P.Point) (t : ℝ) :
    P.gauss v (a • s) x t = P.gauss v s x t - Real.log (v.abs a) := by
  rw [gauss,P.root_smul v h ha,hs.zeros_smul h ha,gauss]
  abel

lemma mono_cap (v : AbsPlace) (x y : P.Point) : Monotone (P.cap v x y) := by
  intro a b h
  unfold cap
  split
  · exact h
  · gcongr

lemma le_gauss (v : AbsPlace) (s : P.USec) (x y : P.Point) {t : ℝ} (ht : 0 ≤ t) :
    P.root v s + s.zeros y * P.cap v x y t ≤ P.gauss v s x t := by
  rw [gauss]
  let g (z : P.Point) (n : ℕ) := n * P.cap v x z t
  have hg : 0 ≤ g := fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (P.cap_nonneg v x _ ht)
  have h := s.zeros.single_le_sum hg y
  rw [Finsupp.sum_single_index (by simp)] at h
  exact add_le_add le_rfl h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
