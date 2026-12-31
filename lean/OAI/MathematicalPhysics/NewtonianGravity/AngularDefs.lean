module

public import OAI.MathematicalPhysics.NewtonianGravity.Space

/-!
# Angular momentum coordinates

`wedge` is the alternating product in Cartesian coordinates, with output
coordinates enumerated by `bivPair`. Most often `d=2` (a signed scalar in a
one-dimensional space) or `d=3` (the cross product; `bivDim 3` is defeq
`3` at low transparency).

`spin` is sign-convention positive generator: positive angular momentum in
two dimensions corresponds to counterclockwise rotation.

We use linear endomorphisms with the predicate `IsRot`, so the same type
works for infinitesimal rotations and for analytic parametrization.
-/

noncomputable section
public section

namespace OAI.MathematicalPhysics.NewtonianGravity.FastHom

/-!
Cache the three instances entering types of nested CLMs. Definitionally
standard. This is used when declaring the angular CLMs themselves; users
normally won't need to open the scope.
-/

@[expose] section

variable (d m : ℕ)

scoped instance (priority := 1001) : TopologicalSpace (V d →L[ℝ] V m) := inferInstance
scoped instance (priority := 1001) : AddCommMonoid (V d →L[ℝ] V m) := inferInstance
scoped instance (priority := 1001) : Module ℝ (V d →L[ℝ] V m) := inferInstance

end
end OAI.MathematicalPhysics.NewtonianGravity.FastHom

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastHom

namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped RealInnerProductSpace

/-- Number of components of angular momentum. -/
abbrev bivDim (d : ℕ) := d * (d - 1) / 2

/-- Bivector space of angular momenta. -/
abbrev Biv (d : ℕ) := V (bivDim d)

variable {d : ℕ}

/-- Enumerate sorted pairs via the larger index. -/
def pairEnum (d : ℕ) : Fin (bivDim d) ≃ (Σ j : Fin d, Fin j.val) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range id d).trans (Finset.sum_range_id d))).symm

/-- Enumerate one orientation of each pair of axes. In 3D use
cyclic order so `wedge` is the cross product on the nose. -/
@[expose] def bivPair : Fin (bivDim d) → (Fin d × Fin d) := match d with
  | 2 => fun _ => (0, 1)
  | 3 => ![(1, 2), (2, 0), (0, 1)]
  | d => fun k =>
    let p := pairEnum d k
    (Fin.castLE p.1.isLt.le p.2, p.1)

/-- Alternating product, packaged as a continuous bilinear map. -/
def wedge : V d →L[ℝ] V d →L[ℝ] Biv d :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ (fun x y => WithLp.toLp 2 fun k =>
    x (bivPair k).1 * y (bivPair k).2 - x (bivPair k).2 * y (bivPair k).1)
    (by intros; ext; simp [add_mul, add_sub_add_comm])
    (by intros; ext; simp [mul_assoc, mul_sub])
    (by intros; ext; simp [mul_add, add_sub_add_comm])
    (by intros; ext; simp [mul_sub, mul_left_comm])

theorem wedge_apply (x y : V d) (k) : wedge x y k =
    x (bivPair k).1 * y (bivPair k).2 - x (bivPair k).2 * y (bivPair k).1 := by
  exact Eq.refl _

/-- Infinitesimal rotation associated to a bivector. -/
def spin : Biv d →L[ℝ] V d →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ (fun Ω x => WithLp.toLp 2 fun i =>
    ⟪Ω, wedge x (EuclideanSpace.single i 1)⟫)
    (by intros; ext; simp [inner_add_left])
    (by intros; ext; simp [real_inner_smul_left])
    (by intros; ext; simp [inner_add_right])
    (by intros; ext; simp [real_inner_smul_right])

theorem spin_apply (Ω : Biv d) (x : V d) (i) :
    spin Ω x i = ⟪Ω, wedge x (EuclideanSpace.single i 1)⟫ := by
  exact Eq.refl _

/-- Positive quarter turn in 2D. -/
@[expose] def perp : V 2 →L[ℝ] V 2 := spin (EuclideanSpace.single 0 1)

/-- An orientation-preserving orthogonal operator. -/
structure IsRot (R : V d →L[ℝ] V d) : Prop where
  norm_map : ∀ x, ‖R x‖ = ‖x‖
  det : R.det = 1

/-- Exterior square action. -/
@[expose] def wedgeMap (R : V d →L[ℝ] V d) : Biv d →L[ℝ] Biv d :=
  ∑ k, (EuclideanSpace.proj k).smulRight
    (wedge (R (EuclideanSpace.single (bivPair k).1 1))
           (R (EuclideanSpace.single (bivPair k).2 1)))

/-! ### Basic algebra -/


theorem bivDim_eq (d : ℕ) : bivDim d = d.choose 2 := (Nat.choose_two_right _).symm

@[simp] lemma wedge_self (x : V d) : wedge x x = 0 := by
  ext; simp [wedge_apply, mul_comm]

lemma wedge_swap (x y : V d) : wedge x y = -wedge y x := by
  ext; simp [wedge_apply, mul_comm]

private theorem pair_eq (h₂ : d ≠ 2) (h₃ : d ≠ 3) (k : Fin (bivDim d)) :
    bivPair k = (Fin.castLE (pairEnum d k).1.isLt.le (pairEnum d k).2, (pairEnum d k).1) := by
  rw [bivPair] <;> assumption

lemma bivPair_injective : Function.Injective (@bivPair d) := by
  unfold Function.Injective
  by_cases h₂ : d = 2
  · subst d; decide
  by_cases h₃ : d = 3
  · subst d; decide
  intro k l h
  rw [pair_eq h₂ h₃, pair_eq h₂ h₃] at h
  apply (pairEnum d).injective
  revert h
  obtain ⟨i, j⟩ := pairEnum d k
  obtain ⟨i', j'⟩ := pairEnum d l
  intro h
  obtain ⟨hj, hi⟩ := Prod.mk.inj h
  change i = i' at hi
  subst i'
  have : j = j' := Fin.ext (congrArg (@Fin.val d) hj)
  cases this; rfl

lemma bivPair_ne_swap : ∀ k l : Fin (bivDim d), bivPair k ≠ (bivPair l).swap := by
  by_cases h₂ : d = 2
  · subst d; decide
  by_cases h₃ : d = 3
  · subst d; decide
  have h (k : Fin (bivDim d)) : (bivPair k).1 < (bivPair k).2 := by
    rw [pair_eq h₂ h₃]; exact (pairEnum d k).2.isLt
  intro k l e
  apply (h l).not_gt
  have h' := h k
  rw [e] at h'
  exact h'

lemma bivPair_cover : ∀ i j : Fin d, i ≠ j →
    ∃ k : Fin (bivDim d), bivPair k = (i, j) ∨ bivPair k = (j, i) := by
  by_cases h₂ : d = 2
  · subst d; decide
  by_cases h₃ : d = 3
  · subst d; decide
  have h (i j : Fin d) (h : i < j) : ∃ k : Fin (bivDim d), bivPair k = (i, j) := by
    refine ⟨(pairEnum d).symm ⟨j, i.val, h⟩, ?_⟩
    rw [pair_eq h₂ h₃, Equiv.apply_symm_apply]
    rfl
  intro i j hij
  rcases hij.lt_or_gt with h' | h'
  · exact (h _ _ h').imp fun _ => Or.inl
  · exact (h _ _ h').imp fun _ => Or.inr

open EuclideanSpace

lemma wedge_single (k : Fin (bivDim d)) :
    wedge (single (bivPair k).1 1) (single (bivPair k).2 1) = single k 1 := by
  ext l
  have h₁ : ((bivPair l).1 = (bivPair k).1 ∧ (bivPair l).2 = (bivPair k).2) ↔ l = k :=
    Prod.ext_iff.symm.trans bivPair_injective.eq_iff
  have h₂ : ¬ ((bivPair l).2 = (bivPair k).1 ∧ (bivPair l).1 = (bivPair k).2) := fun h =>
    bivPair_ne_swap l k (Prod.ext h.2 h.1)
  rw [and_comm] at h₁ h₂
  simp [wedge_apply, ← ite_and, h₁, h₂]

lemma V.induction (P : V d → Prop)
    (zero : P 0) (single : ∀ i, P (single i 1))
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (t : ℝ) x, P x → P (t • x))
    (x : V d) : P x := by
  rw [← (basisFun (Fin d) ℝ).sum_repr x]
  refine Finset.sum_induction _ _ add zero fun i _ => smul _ _ ?_
  rw [basisFun_apply]
  exact single i

lemma Biv.induction (P : Biv d → Prop)
    (wedge : ∀ x y, P (wedge x y))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (t : ℝ) x, P x → P (t • x)) (w : Biv d) : P w :=
  V.induction _ (wedge_self (0 : V d) ▸ wedge 0 0)
    (fun i => wedge_single i ▸ wedge _ _) add smul w

lemma V.pairInduction (P : V d → V d → Prop)
    (diag : ∀ x, P x x)
    (swap : ∀ x y, P x y → P y x)
    (zero : ∀ y, P 0 y)
    (add : ∀ x y z, P x z → P y z → P (x + y) z)
    (smul : ∀ (t : ℝ) x y, P x y → P (t • x) y)
    (pair : ∀ k : Fin (bivDim d), P (single (bivPair k).1 1) (single (bivPair k).2 1))
    (x y : V d) : P x y := by
  have step (z : V d) (h : ∀ i, P (single i 1) z) (w : V d) : P w z :=
    V.induction (P · z) (zero _) h (fun _ _ => add _ _ _) (fun _ _ => smul _ _ _) _
  refine step _ (fun i => swap _ _ (step _ (fun j => ?_) _)) _
  by_cases h : j = i
  · rw [h]; apply diag
  obtain ⟨k, e|e⟩ := bivPair_cover _ _ h
  · simpa only [e] using pair k
  · apply swap; simpa only [e] using pair k

lemma inner_wedge_wedge (x y a b : V d) :
    ⟪wedge x y, wedge a b⟫ = ⟪x, a⟫ * ⟪y, b⟫ - ⟪x, b⟫ * ⟪y, a⟫ := by
  induction x, y using V.pairInduction with
  | diag => simp [mul_comm]
  | swap x y h =>
    rw [wedge_swap y x, inner_neg_left, h, neg_sub]
    ring
  | zero => simp
  | add x y z h g =>
    simp [inner_add_left, h, g, add_mul, add_sub_add_comm]
  | smul t x y h =>
    simp [real_inner_smul_left, h, mul_assoc, mul_sub]
  | pair k =>
    rw [wedge_single]
    simp [inner_single_left, wedge_apply]; ring

lemma inner_spin_left (Ω : Biv d) (x y : V d) : ⟪spin Ω x, y⟫ = ⟪Ω, wedge x y⟫ := by
  induction y using V.induction with
  | zero => simp
  | single i => simp [inner_single_right, spin_apply]
  | add x y h g => simp [inner_add_right, h, g]
  | smul t y h => simp [real_inner_smul_right, h]

lemma inner_spin_right (Ω : Biv d) (x y : V d) : ⟪x, spin Ω y⟫ = ⟪Ω, wedge y x⟫ := by
  rw [real_inner_comm, inner_spin_left]

@[simp] lemma inner_self_spin (Ω : Biv d) (x : V d) : ⟪x, spin Ω x⟫ = 0 := by
  rw [inner_spin_right, wedge_self, inner_zero_right]

@[simp] lemma inner_spin_self (Ω : Biv d) (x : V d) : ⟪spin Ω x, x⟫ = 0 := by
  rw [inner_spin_left, wedge_self, inner_zero_right]

lemma spin_skew (Ω : Biv d) (x y : V d) : ⟪spin Ω x, y⟫ = -⟪x, spin Ω y⟫ := by
  rw [inner_spin_left, inner_spin_right, wedge_swap x, inner_neg_right]

lemma spin_wedge (x y z : V d) :
    spin (wedge x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_spin_left, inner_wedge_wedge, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, mul_comm ⟪x, w⟫]

lemma norm_wedge_sq (x y : V d) :
    ‖wedge x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_wedge_wedge, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x y, sq ⟪x, y⟫]

lemma norm_wedge_le (x y : V d) : ‖wedge x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_wedge_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma norm_spin_le (Ω : Biv d) (x : V d) : ‖spin Ω x‖ ≤ ‖Ω‖ * ‖x‖ := by
  by_cases h : spin Ω x = 0
  · rw [h, norm_zero]; positivity
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
  rw [← real_inner_self_eq_norm_mul_norm, inner_spin_left, mul_assoc]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (norm_wedge_le ..) (norm_nonneg _))

lemma wedge_eq_zero_iff {x y : V d} (hx : x ≠ 0) :
    wedge x y = 0 ↔ ∃ t : ℝ, y = t • x := by
  constructor
  · intro h
    refine ⟨⟪x, x⟫⁻¹ * ⟪y, x⟫, ?_⟩
    rw [Eq.comm, mul_smul, inv_smul_eq_iff₀ (inner_self_ne_zero.mpr hx)]
    have g := spin_wedge x y x
    rw [h, map_zero, zero_apply] at g
    exact (sub_eq_zero.mp g.symm).symm
  · rintro ⟨_, rfl⟩; simp

lemma wedgeMap_single (R : V d →L[ℝ] V d) (k : Fin (bivDim d)) :
    wedgeMap R (single k 1) =
      wedge (R (single (bivPair k).1 1)) (R (single (bivPair k).2 1)) := by
  simp [wedgeMap]

lemma wedgeMap_wedge (R : V d →L[ℝ] V d) (x y : V d) :
    wedgeMap R (wedge x y) = wedge (R x) (R y) := by
  induction x, y using V.pairInduction with
  | diag => simp
  | swap x y h => rw [wedge_swap y x, map_neg, h, ← wedge_swap]
  | zero => simp
  | add x y z h g => simp [h, g]
  | smul t x y h => simp [h]
  | pair k => rw [wedge_single, wedgeMap_single]

@[simp] lemma wedgeMap_one : wedgeMap (1 : V d →L[ℝ] V d) = 1 := by
  ext w : 1
  induction w using Biv.induction with
  | wedge => simp [wedgeMap_wedge]
  | add x y h g => rw [map_add, map_add, h, g]
  | smul t x h => rw [map_smul, map_smul, h]

lemma wedgeMap_mul (R S : V d →L[ℝ] V d) :
    wedgeMap (R * S) = wedgeMap R * wedgeMap S := by
  ext w : 1
  induction w using Biv.induction with
  | wedge => simp [wedgeMap_wedge]
  | add x y h g => rw [map_add, map_add, h, g]
  | smul t x h => rw [map_smul, map_smul, h]

section plane

lemma wedge_two (x y : V 2) : wedge x y 0 = x 0 * y 1 - x 1 * y 0 :=
  wedge_apply _ _ _

lemma biv_two (w : Biv 2) : w = w 0 • single 0 1 := by
  ext i
  have : i = 0 := @Subsingleton.elim (Fin 1) _ i _
  subst i
  simp

lemma norm_biv_two (w : Biv 2) : ‖w‖ = |w 0| := by
  nth_rw 1 [biv_two w]; simp [norm_smul]

lemma inner_biv_two (v w : Biv 2) : ⟪v, w⟫ = v 0 * w 0 := by
  nth_rw 1 [biv_two v]
  rw [real_inner_smul_left, inner_single_left, map_one, one_mul]

lemma spin_two (w : Biv 2) : spin w = w 0 • perp := by
  nth_rw 1 [biv_two w]
  rw [map_smul, perp]

lemma inner_perp_left (x y : V 2) : ⟪perp x, y⟫ = wedge x y 0 := by
  rw [perp, inner_spin_left, inner_single_left, map_one, one_mul]

@[simp] lemma inner_perp_self (x : V 2) : ⟪perp x, x⟫ = 0 := inner_spin_self _ _

@[simp] lemma inner_self_perp (x : V 2) : ⟪x, perp x⟫ = 0 := inner_self_spin _ _

lemma perp_zero (x : V 2) : perp x 0 = -x 1 := by
  rw [perp, spin_apply, inner_single_left, wedge_two]; simp

lemma perp_one (x : V 2) : perp x 1 = x 0 := by
  rw [perp, spin_apply, inner_single_left, wedge_two]; simp

@[simp] lemma perp_perp (x : V 2) : perp (perp x) = -x := by
  ext i
  fin_cases i <;> simp [perp_zero, perp_one]

@[simp] lemma inner_perp_perp (x y : V 2) : ⟪perp x, perp y⟫ = ⟪x, y⟫ := by
  have eq : ⟪perp x, perp y⟫ = -⟪x, perp (perp y)⟫ := spin_skew _ _ _
  simp [eq]

@[simp] lemma norm_perp (x : V 2) : ‖perp x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (perp x)), ← real_inner_self_eq_norm_sq,
    inner_perp_perp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end plane

section space

lemma wedge_three_zero (x y : V 3) : wedge x y 0 = x 1 * y 2 - x 2 * y 1 :=
  wedge_apply _ _ _
lemma wedge_three_one (x y : V 3) : wedge x y 1 = x 2 * y 0 - x 0 * y 2 :=
  wedge_apply _ _ _
lemma wedge_three_two (x y : V 3) : wedge x y 2 = x 0 * y 1 - x 1 * y 0 :=
  wedge_apply _ _ _

lemma inner_wedge_cycle (x y z : V 3) : ⟪x, wedge y z⟫ = ⟪y, wedge z x⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three,
    wedge_three_zero, wedge_three_one, wedge_three_two]
  ring

lemma spin_three : @spin 3 = @wedge 3 := by
  ext x y : 2
  apply ext_inner_right ℝ
  intro z
  rw [inner_spin_left, ← inner_wedge_cycle, real_inner_comm]

@[simp] lemma inner_wedge_left (x y : V 3) : ⟪x, wedge x y⟫ = 0 := by
  rw [← inner_wedge_cycle, wedge_self, inner_zero_right]

@[simp] lemma inner_wedge_right (x y : V 3) : ⟪y, wedge x y⟫ = 0 := by
  rw [inner_wedge_cycle, wedge_self, inner_zero_right]

@[simp] lemma inner_wedge_left' (x y : V 3) : ⟪wedge x y, x⟫ = 0 := by
  rw [real_inner_comm, inner_wedge_left]

@[simp] lemma inner_wedge_right' (x y : V 3) : ⟪wedge x y, y⟫ = 0 := by
  rw [real_inner_comm, inner_wedge_right]

lemma wedge_wedge (x y z : V 3) :
    wedge (wedge x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  simpa only [spin_three] using spin_wedge x y z

lemma wedge_wedge' (x y z : V 3) :
    wedge x (wedge y z) = ⟪x, z⟫ • y - ⟪x, y⟫ • z := by
  rw [wedge_swap x, wedge_wedge, neg_sub, real_inner_comm x z, real_inner_comm x y]

end space

end OAI.MathematicalPhysics.NewtonianGravity
