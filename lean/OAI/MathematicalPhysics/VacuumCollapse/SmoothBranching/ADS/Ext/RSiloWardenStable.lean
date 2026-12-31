module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Quantitative health stability

Cheap explicit margin. Work over the ordered field, avoiding normed-space arguments
and transfer to real representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section

namespace Silo.Warden.Numeric
open ZoomCalc
open scoped Matrix

variable [Zoom]

local notation "ι" => Fin 4
local notation "Mat4" => Matrix ι ι K
local notation "ε" => (1e-100 : K)

/-- Joint majorant for scalars and their scaled difference. -/
structure Close (M x y : K) : Prop where
  left : |x| ≤ M
  right : |y| ≤ M
  delta : |y - x| ≤ M * ε

namespace Close
variable {x y z w M N : K}

lemma nonneg (h : Close M x y) : 0 ≤ M := (abs_nonneg _).trans h.left

lemma mono (h : Close M x y) (l : M ≤ N) : Close N x y :=
  ⟨h.left.trans l, h.right.trans l, h.delta.trans (by gcongr)⟩

lemma same (h : |x| ≤ M) : Close M x x :=
  ⟨h, h, by simpa using mul_nonneg ((abs_nonneg _).trans h) (show 0 ≤ ε by positivity)⟩

lemma add (h : Close M x y) (k : Close N z w) : Close (M + N) (x + z) (y + w) :=
  ⟨(abs_add_le ..).trans (add_le_add h.left k.left),
   (abs_add_le ..).trans (add_le_add h.right k.right),
   by
     rw [show y + w - (x + z) = (y - x) + (w - z) by ring, add_mul]
     exact (abs_add_le ..).trans (add_le_add h.delta k.delta)⟩

lemma mul (h : Close M x y) (k : Close N z w) : Close ((2 * M) * N) (x * z) (y * w) := by
  have a : M * N ≤ (2 * M) * N := by rw [mul_assoc]; linarith [mul_nonneg h.nonneg k.nonneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; exact (mul_le_mul h.left k.left (abs_nonneg _) h.nonneg).trans a
  · rw [abs_mul]; exact (mul_le_mul h.right k.right (abs_nonneg _) h.nonneg).trans a
  · rw [show y * w - x * z = y * (w - z) + z * (y - x) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, show 2 * M * N * ε = M * (N * ε) + N * (M * ε) by ring]
    exact add_le_add (mul_le_mul h.right k.delta (abs_nonneg _) h.nonneg)
      (mul_le_mul k.left h.delta (abs_nonneg _) k.nonneg)

lemma sum {α : Type} (s : Finset α) {f g : α → K} (h : ∀ i, Close M (f i) (g i)) :
    Close (s.card * M) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using same (x := 0) (M := 0) (by simp)
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul]
    exact (h i).add ih

lemma prod {α : Type} (s : Finset α) {f g : α → K} (h : ∀ i, Close M (f i) (g i)) :
    Close ((2 * M) ^ s.card) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using same (x := 1) (M := 1) (by simp)
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
       pow_succ']
    exact (h i).mul ih

variable {g g' : Mat4}

lemma det (h : ∀ i j, Close 1e7 (g i j) (g' i j)) : Close 1e32 g.det g'.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine (sum _ fun σ => (same (M := 1) ?_).mul (prod _ fun i => h _ _)).mono ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> simp [hσ]
  · norm_num [Fintype.card_perm, Nat.factorial]

lemma adj (h : ∀ i j, Close 1e7 (g i j) (g' i j)) (i j) :
    Close 1e32 (g.adjugate i j) (g'.adjugate i j) := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  apply det
  intro k l
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact same (by norm_num)
  · exact same (by norm_num)
  · exact h k l

lemma inv (h : Close 1e32 x y) (hx : 1e-7 ≤ |x|) (hy : 1e-7 ≤ |y|) : Close 1e46 x⁻¹ y⁻¹ := by
  have px : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  have py : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  constructor
  · rw [abs_inv, inv_le_comm₀ px (by positivity)]
    exact le_trans (by norm_num) hx
  · rw [abs_inv, inv_le_comm₀ py (by positivity)]
    exact le_trans (by norm_num) hy
  · rw [inv_sub_inv (abs_pos.mp py) (abs_pos.mp px), abs_div, abs_mul, abs_sub_comm,
      div_le_iff₀ (mul_pos py px)]
    apply h.delta.trans
    calc
      _ = 1e46 * ε * (1e-7 * 1e-7) := by norm_num
      _ ≤ _ := by gcongr

end Close

lemma quad_bound (q : ι → K) {A : Mat4} {t : K} (ht : 0 ≤ t) (h : ∀ i j, |A i j| ≤ t) :
    |q ⬝ᵥ (A *ᵥ q)| ≤ 16 * t * (q ⬝ᵥ q) := by
  have sq (i) : q i * q i ≤ q ⬝ᵥ q :=
    Finset.single_le_sum (f := fun j => q j * q j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have bound (i j) : |q i * q j| ≤ q ⬝ᵥ q := by
    rw [abs_le]
    constructor
    · linarith [sq_nonneg (q i + q j), sq i, sq j]
    · linarith [sq_nonneg (q i - q j), sq i, sq j]
  change |∑ i, q i * (∑ j, A i j * q j)| ≤ _
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, t * (q ⬝ᵥ q) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [mul_left_comm, abs_mul]
      exact mul_le_mul (h ..) (bound ..) (abs_nonneg _) ht
    _ = _ := by simp; ring

lemma via_abs {x y a b c : K} (hx : |x| ≤ a) (hy : |y - x| ≤ b) (h : a + b ≤ c) : |y| ≤ c := by
  rw [← add_sub_cancel x y]
  exact (abs_add_le ..).trans ((add_le_add hx hy).trans h)

variable {g g' : Mat4}

lemma quad_stable {c d : K} (hg : Wholesome c g) (gap : d ≤ c - 1e-8)
    (hi : ∀ i j, |g'⁻¹ i j - g⁻¹ i j| ≤ 1e-12) (p : Fin 3 → K) :
    d * (p ⬝ᵥ p) ≤ quadForm g' (Fin.cons 0 p) := by
  have h := quad_bound (Fin.cons 0 p) (A := g'⁻¹ - g⁻¹) (t := 1e-12) (by positivity) hi
  have eq : (Fin.cons 0 p : ι → K) ⬝ᵥ Fin.cons 0 p = p ⬝ᵥ p := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp [dotProduct]
  rw [eq, Matrix.sub_mulVec, dotProduct_sub, ← quadForm, ← quadForm, abs_le] at h
  have hp : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith [hg.spatial p, mul_le_mul_of_nonneg_right gap hp]

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Wholesome.neighbor {c d : K} (hg : Wholesome c g)
    (lo : 1e-6 ≤ c) (hi : c ≤ 1) (dp : 0 < d) (gap : d ≤ c - 1e-8) (hs : g'.IsSymm)
    (h : ∀ i j, |g' i j - g i j| ≤ ε) : Wholesome d g' := by
  have cp : 0 < c := by linarith
  have iu : c⁻¹ ≤ 1e6 := by
    rw [inv_le_comm₀ cp (by positivity)]
    exact le_trans (by norm_num) lo
  have ig : 1e-8 ≤ d⁻¹ - c⁻¹ := by
    rw [inv_sub_inv dp.ne' cp.ne', le_div_iff₀ (mul_pos dp cp)]
    calc
      _ ≤ 1e-8 * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) hi cp.le zero_le_one) (by positivity)
      _ ≤ _ := by linarith
  have hc (i j) : Close 1e7 (g i j) (g' i j) :=
    ⟨(hg.size i j).trans (by linarith), via_abs (hg.size i j) (h i j) (by linarith),
     (h i j).trans (by norm_num)⟩
  have hd := Close.det hc
  have neg : g'.det ≤ -1e-7 := by linarith [hg.det, (abs_le.mp hd.delta).2]
  have hd' := hd.inv (by linarith [neg_le_abs g.det, hg.det])
    (by linarith [neg_le_abs g'.det])
  have hi (i j) : |g'⁻¹ i j - g⁻¹ i j| ≤ 1e-12 := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hd'.mul (Close.adj hc i j)).delta.trans (by norm_num)
  exact
    { symm := hs
      size := fun i j => via_abs (hg.size i j) (h i j) (by linarith)
      inv_size := fun i j => via_abs (hg.inv_size i j) (hi i j) (by linarith)
      det := by linarith [hg.det, (abs_le.mp hd.delta).2]
      time := by linarith [hg.time, (abs_le.mp (hi 0 0)).2]
      spatial := quad_stable hg gap hi }

public theorem stable (hg : Wholesome 1e-6 g) (hs : g'.IsSymm)
    (h : ∀ i j, |g' i j - g i j| ≤ ε) : Wholesome 1e-7 g' :=
  hg.neighbor le_rfl (by norm_num) (by positivity) (by norm_num) hs h

end Silo.Warden.Numeric

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
