module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Covariant 2-tensors in coordinates

Pairing, pullback, raising/lowering, and positive definite metrics.
No signature assumption.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Set Matrix
open scoped Topology

variable {m n : ℕ} {ι : Type*}

section Pairing

variable (g : Mat n n)

lemma bil_zero_left (v : V n) : bil g 0 v = 0 :=
  zero_dotProduct _

lemma bil_zero_right (v : V n) : bil g v 0 = 0 := by
  rw [bil, mulVec_zero, dotProduct_zero]

lemma zero_bil (v w : V n) : bil 0 v w = 0 := by
  rw [bil, zero_mulVec, dotProduct_zero]

lemma bil_neg_left (v w : V n) : bil g (-v) w = -bil g v w :=
  neg_dotProduct _ _

lemma bil_neg_right (v w : V n) : bil g v (-w) = -bil g v w := by
  rw [bil, mulVec_neg, dotProduct_neg]; rfl

lemma bil_neg_neg (v w : V n) : bil g (-v) (-w) = bil g v w := by
  rw [bil_neg_left, bil_neg_right, neg_neg]

lemma neg_bil (v w : V n) : bil (-g) v w = -bil g v w := by
  rw [bil, neg_mulVec, dotProduct_neg]; rfl

lemma bil_add_left (u v w : V n) : bil g (u + v) w = bil g u w + bil g v w :=
  add_dotProduct _ _ _

lemma bil_add_right (u v w : V n) : bil g u (v + w) = bil g u v + bil g u w := by
  rw [bil, mulVec_add, dotProduct_add]; rfl

lemma add_bil (h : Mat n n) (v w : V n) :
    bil (g + h) v w = bil g v w + bil h v w := by
  rw [bil, add_mulVec, dotProduct_add]; rfl

lemma bil_sub_left (u v w : V n) : bil g (u - v) w = bil g u w - bil g v w :=
  sub_dotProduct _ _ _

lemma bil_sub_right (u v w : V n) : bil g u (v - w) = bil g u v - bil g u w := by
  rw [bil, mulVec_sub, dotProduct_sub]; rfl

lemma sub_bil (h : Mat n n) (v w : V n) :
    bil (g - h) v w = bil g v w - bil h v w := by
  rw [bil, sub_mulVec, dotProduct_sub]; rfl

lemma bil_smul_left (r : ℝ) (v w : V n) : bil g (r • v) w = r * bil g v w :=
  smul_dotProduct r _ _

lemma bil_smul_right (v : V n) (r : ℝ) (w : V n) : bil g v (r • w) = r * bil g v w := by
  rw [bil, mulVec_smul, dotProduct_smul]; rfl

lemma bil_smul_smul (r : ℝ) (v w : V n) : bil g (r • v) (r • w) = r ^ 2 * bil g v w := by
  rw [bil_smul_left, bil_smul_right, sq, mul_assoc]

lemma smul_bil (r : ℝ) (g : Mat n n) (v w : V n) :
    bil (r • g) v w = r * bil g v w := by
  rw [bil, smul_mulVec, dotProduct_smul]; rfl

lemma bil_sum_left (s : Finset ι) (v : ι → V n) (w : V n) :
    bil g (∑ i ∈ s, v i) w = ∑ i ∈ s, bil g (v i) w :=
  sum_dotProduct _ _ _

lemma bil_sum_right (v : V n) (s : Finset ι) (w : ι → V n) :
    bil g v (∑ i ∈ s, w i) = ∑ i ∈ s, bil g v (w i) := by
  rw [bil, mulVec_sum, dotProduct_sum]; rfl

lemma sum_bil (s : Finset ι) (g : ι → Mat n n) (v w : V n) :
    bil (∑ i ∈ s, g i) v w = ∑ i ∈ s, bil (g i) v w := by
  rw [bil, sum_mulVec, dotProduct_sum]; rfl

lemma bil_single_left (i : Fin n) (v : V n) :
    bil g (Pi.single i 1) v = (g *ᵥ v) i :=
  single_one_dotProduct _ _

lemma bil_single_right (v : V n) (i : Fin n) :
    bil g v (Pi.single i 1) = (gᵀ *ᵥ v) i := by
  rw [bil, dotProduct_mulVec, dotProduct_single_one, mulVec_transpose]

lemma bil_single (i j : Fin n) :
    bil g (Pi.single i 1) (Pi.single j 1) = g i j := by
  rw [bil_single_left, mulVec_single_one]
  rfl

lemma bil_one (v w : V n) : bil 1 v w = v ⬝ᵥ w := by
  rw [bil, one_mulVec]

lemma bil_vecMulVec (a b v w : V n) :
    bil (vecMulVec a b) v w = (a ⬝ᵥ v) * (b ⬝ᵥ w) := by
  rw [bil, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm v]

lemma bil_transpose (v w : V n) : bil gᵀ v w = bil g w v :=
  dotProduct_transpose_mulVec _ _ _

lemma bil_ext {g h : Mat n n} (e : ∀ v w, bil g v w = bil h v w) : g = h := by
  ext i j
  rw [← bil_single g, e, bil_single]

variable {g}

lemma bil_comm (hg : g.IsSymm) (v w : V n) : bil g v w = bil g w v := by
  rw [← bil_transpose g w v, hg.eq]

protected lemma Extensions.Matrix.IsSymm.bil_comm (hg : g.IsSymm) (v w : V n) :
    bil g v w = bil g w v :=
  SmoothBranching.bil_comm hg v w

lemma isSymm_iff_bil : g.IsSymm ↔ ∀ v w, bil g v w = bil g w v := by
  refine ⟨bil_comm, fun h => bil_ext fun v w => ?_⟩
  rw [bil_transpose, h]

lemma bil_eq_dot (hg : g.IsSymm) (v w : V n) : bil g v w = (g *ᵥ v) ⬝ᵥ w := by
  rw [bil_comm hg, dotProduct_comm]; rfl

lemma bil_add_self (hg : g.IsSymm) (v w : V n) :
    bil g (v + w) (v + w) = bil g v v + 2 * bil g v w + bil g w w := by
  rw [bil_add_left, bil_add_right, bil_add_right, bil_comm hg w v, two_mul, add_assoc,
      ← add_assoc (bil g v w), ← add_assoc]

lemma bil_sub_self (hg : g.IsSymm) (v w : V n) :
    bil g (v - w) (v - w) = bil g v v - 2 * bil g v w + bil g w w := by
  rw [sub_eq_add_neg v, bil_add_self hg, bil_neg_neg, bil_neg_right, mul_neg, ← sub_eq_add_neg]

lemma bil_ext_self {h : Mat n n} (hg : g.IsSymm) (hh : h.IsSymm)
    (e : ∀ v, bil g v v = bil h v v) : g = h := by
  refine bil_ext fun v w => ?_
  have E := e (v + w)
  rw [bil_add_self hg, bil_add_self hh, e v, e w] at E
  exact mul_left_cancel₀ two_ne_zero (add_left_cancel (add_right_cancel E))

end Pairing

section Matrix

lemma mulVec_injective_iff_det_ne {A : Mat n n} :
    Function.Injective A.mulVec ↔ A.det ≠ 0 := by
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma mulVec_surjective_iff_det_ne {A : Mat n n} :
    Function.Surjective A.mulVec ↔ A.det ≠ 0 := by
  rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma mulVec_injective_iff {A : Mat n m} :
    Function.Injective A.mulVec ↔ ∀ v, A *ᵥ v = 0 → v = 0 := by
  constructor
  · exact fun h v hv => h (hv.trans (mulVec_zero A).symm)
  · intro h v w hvw
    exact sub_eq_zero.mp (h _ ((mulVec_sub ..).trans (sub_eq_zero.mpr hvw)))

lemma mulVec_ne_zero {A : Mat n m} (h : Function.Injective A.mulVec)
    {v : V m} (hv : v ≠ 0) : A *ᵥ v ≠ 0 :=
  mt (mulVec_injective_iff.mp h v) hv

variable {A : Mat n n}

lemma mat_mul_inv (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  A.mul_nonsing_inv h.isUnit

lemma mat_inv_mul (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  A.nonsing_inv_mul h.isUnit

lemma mat_inv_inv (h : A.det ≠ 0) : A⁻¹⁻¹ = A :=
  A.nonsing_inv_nonsing_inv h.isUnit

lemma mat_inv_det_ne (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero h

lemma mulVec_inv_mulVec₀ (h : A.det ≠ 0) (v : V n) :
    A *ᵥ A⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mat_mul_inv h, one_mulVec]

lemma inv_mulVec_mulVec₀ (h : A.det ≠ 0) (v : V n) :
    A⁻¹ *ᵥ A *ᵥ v = v := by
  rw [mulVec_mulVec, mat_inv_mul h, one_mulVec]

lemma dot_transpose_mulVec (A : Mat n m) (v : V m) (w : V n) :
    v ⬝ᵥ Aᵀ *ᵥ w = (A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_transpose_mulVec, dotProduct_comm]

lemma transpose_mulVec_dot (A : Mat n m) (v : V n) (w : V m) :
    (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ A *ᵥ w := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec]

end Matrix

section Raising

variable {g : Mat n n}

lemma bil_mulVec_left (g A : Mat n n) (v w : V n) :
    bil g (A *ᵥ v) w = bil (Aᵀ * g) v w := by
  rw [bil, bil, ← mulVec_mulVec, dot_transpose_mulVec]

lemma bil_mulVec_right (g : Mat n n) (v : V n) (A : Mat n n) (w : V n) :
    bil g v (A *ᵥ w) = bil (g * A) v w := by
  rw [bil, mulVec_mulVec]; rfl

lemma bil_raise_right (hd : g.det ≠ 0) (v q : V n) :
    bil g v (g⁻¹ *ᵥ q) = q ⬝ᵥ v := by
  rw [bil, mulVec_inv_mulVec₀ hd, dotProduct_comm]

lemma bil_raise_left (hg : g.IsSymm) (hd : g.det ≠ 0) (p w : V n) :
    bil g (g⁻¹ *ᵥ p) w = p ⬝ᵥ w :=
  (bil_comm hg ..).trans (bil_raise_right hd ..)

lemma bil_raise (hg : g.IsSymm) (hd : g.det ≠ 0) (p q : V n) :
    bil g (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ q) = bil g⁻¹ p q :=
  bil_raise_left hg hd ..

lemma bil_lower_right (hd : g.det ≠ 0) (p v : V n) :
    bil g⁻¹ p (g *ᵥ v) = p ⬝ᵥ v := by
  rw [bil, inv_mulVec_mulVec₀ hd]

lemma bil_lower_left (hg : g.IsSymm) (hd : g.det ≠ 0) (v q : V n) :
    bil g⁻¹ (g *ᵥ v) q = q ⬝ᵥ v := by
  rw [bil_comm hg.inv, bil_lower_right hd]

lemma bil_lower (hg : g.IsSymm) (hd : g.det ≠ 0) (v w : V n) :
    bil g⁻¹ (g *ᵥ v) (g *ᵥ w) = bil g v w := by
  rw [bil_lower_left hg hd, dotProduct_comm]; rfl

lemma ext_bil_right (hd : g.det ≠ 0) {v w : V n}
    (h : ∀ u, bil g u v = bil g u w) : v = w := by
  refine mulVec_injective_iff_det_ne.mpr hd (funext fun i => ?_)
  simpa only [bil_single_left] using h (Pi.single i 1)

lemma ext_bil_left (hd : g.det ≠ 0) {v w : V n}
    (h : ∀ u, bil g v u = bil g w u) : v = w := by
  refine ext_bil_right (g := gᵀ) (by rwa [det_transpose]) fun u => ?_
  rw [bil_transpose, bil_transpose, h]

end Raising

section Pull

variable (g : Mat n n) (A : Mat n m)

lemma pull_mulVec (v : V m) : pull g A *ᵥ v = Aᵀ *ᵥ g *ᵥ A *ᵥ v := by
  rw [pull, ← mulVec_mulVec, ← mulVec_mulVec]

lemma bil_pull (v w : V m) :
    bil (pull g A) v w = bil g (A *ᵥ v) (A *ᵥ w) := by
  rw [bil, pull_mulVec, dot_transpose_mulVec]; rfl

lemma pull_apply (i j : Fin m) : pull g A i j = bil g (A.col i) (A.col j) := by
  rw [← bil_single (pull g A), bil_pull, mulVec_single_one, mulVec_single_one]

lemma pull_one : pull g 1 = g := by
  rw [pull, transpose_one, Matrix.mul_one, Matrix.one_mul]

lemma pull_mul {k : ℕ} (B : Mat m k) : pull g (A * B) = pull (pull g A) B := by
  simp only [pull, transpose_mul, Matrix.mul_assoc]

lemma pull_transpose_metric : pull gᵀ A = (pull g A)ᵀ := by
  simp only [pull, transpose_mul, transpose_transpose, Matrix.mul_assoc]

protected lemma Extensions.Matrix.IsSymm.pull {g : Mat n n} (hg : g.IsSymm) (A : Mat n m) :
    (pull g A).IsSymm := by
  change (SmoothBranching.pull g A)ᵀ = _
  rw [← pull_transpose_metric, hg.eq]

lemma zero_pull : pull 0 A = 0 := by
  rw [pull, Matrix.mul_zero, Matrix.zero_mul]

lemma pull_zero : pull g (0 : Mat n m) = 0 := by
  rw [pull, Matrix.mul_zero]

lemma neg_pull : pull (-g) A = -pull g A := by
  rw [pull, Matrix.mul_neg, Matrix.neg_mul]; rfl

lemma add_pull (g h : Mat n n) (A : Mat n m) : pull (g + h) A = pull g A + pull h A := by
  rw [pull, Matrix.mul_add, Matrix.add_mul]; rfl

lemma sub_pull (g h : Mat n n) (A : Mat n m) : pull (g - h) A = pull g A - pull h A := by
  rw [pull, Matrix.mul_sub, Matrix.sub_mul]; rfl

lemma smul_pull (r : ℝ) (g : Mat n n) (A : Mat n m) :
    pull (r • g) A = r • pull g A := by
  rw [pull, Matrix.mul_smul, smul_mul]; rfl

lemma pull_smul (r : ℝ) (A : Mat n m) : pull g (r • A) = r ^ 2 • pull g A := by
  rw [pull, transpose_smul, Matrix.mul_smul, smul_mul, smul_mul, smul_smul, sq]; rfl

lemma sum_pull (s : Finset ι) (g : ι → Mat n n) (A : Mat n m) :
    pull (∑ i ∈ s, g i) A = ∑ i ∈ s, pull (g i) A := by
  rw [pull, Matrix.mul_sum, Matrix.sum_mul]; rfl

lemma pull_vecMulVec (p q : V n) (A : Mat n m) :
    pull (vecMulVec p q) A = vecMulVec (Aᵀ *ᵥ p) (Aᵀ *ᵥ q) := by
  rw [pull, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose A q]

lemma injective_of_pull_det_ne {g : Mat n n} {A : Mat n m} (h : (pull g A).det ≠ 0) :
    Function.Injective A.mulVec := by
  intro v w e
  apply mulVec_injective_iff_det_ne.mpr h
  rw [pull_mulVec, pull_mulVec, e]

variable (A : Mat n n)

lemma det_pull : (pull g A).det = A.det ^ 2 * g.det := by
  rw [pull, det_mul, det_mul, det_transpose, mul_right_comm, sq]

lemma inv_pull : (pull g A)⁻¹ = A⁻¹ * g⁻¹ * A⁻¹ᵀ := by
  rw [pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]

variable {g A}

lemma pull_det_ne_iff : (pull g A).det ≠ 0 ↔ g.det ≠ 0 ∧ A.det ≠ 0 := by
  rw [det_pull, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero, and_comm]

lemma pull_det_ne (hg : g.det ≠ 0) (hA : A.det ≠ 0) : (pull g A).det ≠ 0 :=
  pull_det_ne_iff.mpr ⟨hg, hA⟩

lemma pull_pull_inv (g : Mat n n) (h : A.det ≠ 0) : pull (pull g A) A⁻¹ = g := by
  rw [← pull_mul, mat_mul_inv h, pull_one]

lemma pull_inv_pull (g : Mat n n) (h : A.det ≠ 0) : pull (pull g A⁻¹) A = g := by
  rw [← pull_mul, mat_inv_mul h, pull_one]

lemma pull_eq_iff (h : A.det ≠ 0) {g g' : Mat n n} :
    pull g A = pull g' A ↔ g = g' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [← pull_pull_inv g h, e, pull_pull_inv _ h]

lemma push_inv_pull (g : Mat n n) (h : A.det ≠ 0) :
    A * (pull g A)⁻¹ * Aᵀ = g⁻¹ := by
  rw [inv_pull, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_assoc _ _ Aᵀ,
      ← transpose_mul, mat_mul_inv h, transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma bil_inv_pull (g : Mat n n) (h : A.det ≠ 0) (p q : V n) :
    bil (pull g A)⁻¹ (Aᵀ *ᵥ p) (Aᵀ *ᵥ q) = bil g⁻¹ p q := by
  rw [bil_mulVec_left, transpose_transpose, bil_mulVec_right, push_inv_pull g h]

lemma raise_pull (g : Mat n n) (h : A.det ≠ 0) (p : V n) :
    A *ᵥ (pull g A)⁻¹ *ᵥ Aᵀ *ᵥ p = g⁻¹ *ᵥ p := by
  rw [mulVec_mulVec, mulVec_mulVec, push_inv_pull g h]

end Pull

open Extensions

section Positive

variable {g : Mat n n}

lemma posDef_iff_bil : g.PosDef ↔ g.IsSymm ∧ ∀ ⦃v⦄, v ≠ 0 → 0 < bil g v v := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  rfl

lemma posSemidef_iff_bil : g.PosSemidef ↔ g.IsSymm ∧ ∀ v, 0 ≤ bil g v v := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  rfl

protected lemma Extensions.Matrix.PosSemidef.isSymm (h : g.PosSemidef) : g.IsSymm :=
  (posSemidef_iff_bil.mp h).1

protected lemma Extensions.Matrix.PosDef.isSymm (h : g.PosDef) : g.IsSymm :=
  (posDef_iff_bil.mp h).1

protected lemma Extensions.Matrix.PosSemidef.bil_nonneg (h : g.PosSemidef) (v : V n) : 0 ≤ bil g v v :=
  (posSemidef_iff_bil.mp h).2 v

protected lemma Extensions.Matrix.PosDef.bil_pos (h : g.PosDef) {v : V n} (hv : v ≠ 0) : 0 < bil g v v :=
  (posDef_iff_bil.mp h).2 hv

protected lemma Extensions.Matrix.PosDef.bil_nonneg (h : g.PosDef) (v : V n) : 0 ≤ bil g v v :=
  h.posSemidef.bil_nonneg v

protected lemma Extensions.Matrix.PosDef.det_ne (h : g.PosDef) : g.det ≠ 0 :=
  ((isUnit_iff_isUnit_det g).mp h.isUnit).ne_zero

protected lemma Extensions.Matrix.PosSemidef.pull (h : g.PosSemidef) (A : Mat n m) :
    (pull g A).PosSemidef :=
  h.conjTranspose_mul_mul_same A

protected lemma Extensions.Matrix.PosDef.pull (h : g.PosDef) {A : Mat n m}
    (hA : Function.Injective A.mulVec) : (pull g A).PosDef :=
  posDef_iff_bil.mpr ⟨h.isSymm.pull _, fun _ hv =>
    (bil_pull ..).symm ▸ h.bil_pos (mulVec_ne_zero hA hv)⟩

protected lemma Extensions.Matrix.PosDef.pull_of_det_ne (h : g.PosDef) {A : Mat n n} (hA : A.det ≠ 0) :
    (SmoothBranching.pull g A).PosDef :=
  h.pull (mulVec_injective_iff_det_ne.mpr hA)

lemma pull_posDef_iff {A : Mat n n} : (pull g A).PosDef ↔ g.PosDef ∧ A.det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨hg, hA⟩ => hg.pull_of_det_ne hA⟩
  have hA := (pull_det_ne_iff.mp h.det_ne).2
  exact ⟨pull_pull_inv g hA ▸ h.pull_of_det_ne (mat_inv_det_ne hA), hA⟩

end Positive

section Continuity

variable {X : Type*} {g : X → Mat n n} {v w : X → V n} {A : X → Mat n m}

protected lemma Extensions.Continuous.bil [TopologicalSpace X] (hg : Continuous g) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun x => bil (g x) (v x) (w x)) :=
  hv.dotProduct (hg.matrix_mulVec hw)

protected lemma Extensions.Continuous.pull [TopologicalSpace X] (hg : Continuous g) (hA : Continuous A) :
    Continuous (fun x => pull (g x) (A x)) :=
  (hA.matrix_transpose.matrix_mul hg).matrix_mul hA

private lemma tendsto₂ {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : A → B → C) (hf : Continuous (fun p : A × B => f p.1 p.2))
    {a : X → A} {b : X → B} {a₀ : A} {b₀ : B} {l : Filter X}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => f (a x) (b x)) l (𝓝 (f a₀ b₀)) :=
  (hf.tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)

protected lemma Extensions.Filter.Tendsto.bil {g₀ : Mat n n} {v₀ w₀ : V n} {l : Filter X}
    (hg : Tendsto g l (𝓝 g₀)) (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => bil (g x) (v x) (w x)) l (𝓝 (bil g₀ v₀ w₀)) :=
  tendsto₂ (fun g (p : V n × V n) => SmoothBranching.bil g p.1 p.2)
    (continuous_fst.bil continuous_snd.fst continuous_snd.snd) hg (hv.prodMk_nhds hw)

protected lemma Extensions.Filter.Tendsto.pull {g₀ : Mat n n} {A₀ : Mat n m} {l : Filter X}
    (hg : Tendsto g l (𝓝 g₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun x => pull (g x) (A x)) l (𝓝 (pull g₀ A₀)) :=
  tendsto₂ SmoothBranching.pull (continuous_fst.pull continuous_snd) hg hA

variable [TopologicalSpace X] {s : Set X} {x : X}

protected lemma Extensions.ContinuousAt.bil (hg : ContinuousAt g x)
    (hv : ContinuousAt v x) (hw : ContinuousAt w x) :
    ContinuousAt (fun x => bil (g x) (v x) (w x)) x :=
  Filter.Tendsto.bil hg hv hw

protected lemma Extensions.ContinuousAt.pull (hg : ContinuousAt g x) (hA : ContinuousAt A x) :
    ContinuousAt (fun x => pull (g x) (A x)) x :=
  Filter.Tendsto.pull hg hA

protected lemma Extensions.ContinuousWithinAt.bil (hg : ContinuousWithinAt g s x)
    (hv : ContinuousWithinAt v s x) (hw : ContinuousWithinAt w s x) :
    ContinuousWithinAt (fun x => bil (g x) (v x) (w x)) s x :=
  Filter.Tendsto.bil hg hv hw

protected lemma Extensions.ContinuousWithinAt.pull (hg : ContinuousWithinAt g s x)
    (hA : ContinuousWithinAt A s x) :
    ContinuousWithinAt (fun x => pull (g x) (A x)) s x :=
  Filter.Tendsto.pull hg hA

protected lemma Extensions.ContinuousOn.bil (hg : ContinuousOn g s)
    (hv : ContinuousOn v s) (hw : ContinuousOn w s) :
    ContinuousOn (fun x => bil (g x) (v x) (w x)) s :=
  fun x hx => (hg x hx).bil (hv x hx) (hw x hx)

protected lemma Extensions.ContinuousOn.pull (hg : ContinuousOn g s) (hA : ContinuousOn A s) :
    ContinuousOn (fun x => pull (g x) (A x)) s :=
  fun x hx => (hg x hx).pull (hA x hx)

end Continuity

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
