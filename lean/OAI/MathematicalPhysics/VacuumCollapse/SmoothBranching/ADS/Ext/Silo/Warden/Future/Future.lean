module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory

/-!
# Future root and coercivity

Algebra and price information for the positive-energy Hamiltonian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped Matrix
open OpticK (root)

variable [Zoom] {g : KMat 4 4} {p : KV 3}

def A (g : KMat 4 4) : K := g⁻¹ 0 0

def B (g : KMat 4 4) (p : KV 3) : K := (g⁻¹ *ᵥ ktx 0 p) 0

def C (g : KMat 4 4) (p : KV 3) : K := quadForm g (ktx 0 p)

def D (g : KMat 4 4) (p : KV 3) : K := B g p ^ 2 - A g * C g p

theorem formula (g : KMat 4 4) (p : KV 3) :
    root g p = (B g p - K.sqrt (D g p)) / A g := rfl

section
variable (g) (p) (a : K)

theorem B_smul : B g (a • p) = a * B g p := by
  have h := ktx_smul a 0 p
  rw [mul_zero] at h
  rw [B, h, Matrix.mulVec_smul]
  rfl

theorem C_smul : C g (a • p) = a ^ 2 * C g p := by
  have h := ktx_smul a 0 p
  rw [mul_zero] at h
  rw [C, h, quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← quadForm, ← C, sq, mul_assoc]

theorem D_smul : D g (a • p) = a ^ 2 * D g p := by rw [D, B_smul, C_smul, D]; ring

theorem root_smul (ha : 0 ≤ a) : root g (a • p) = a * root g p := by
  rw [formula, B_smul, D_smul, K.sqrt_mul (sq_nonneg _), K.sqrt_sq ha, formula]; ring

theorem split : ktx a p = Pi.single 0 a + ktx 0 p := by
  funext i
  cases i using Fin.cases <;> simp [ktx]

theorem tx_time : (g⁻¹ *ᵥ ktx a p) 0 = A g * a + B g p := by
  rw [split, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single]
  rfl

end

variable (h : Healthy g)

include h

theorem quad_tx (a : K) :
    quadForm g (ktx a p) = A g * a ^ 2 + 2 * B g p * a + C g p := by
  have cross : ktx 0 p ⬝ᵥ (g⁻¹ *ᵥ Pi.single 0 a) = B g p * a := by
    rw [Matrix.dotProduct_mulVec, ← h.symm.inv.eq, Matrix.vecMul_transpose, dotProduct_single]
    rfl
  rw [quadForm]
  nth_rw 1 [split]
  rw [add_dotProduct, single_dotProduct, tx_time, split p a, Matrix.mulVec_add, dotProduct_add, cross,
    ← quadForm, ← C]
  ring

theorem A_neg : A g < 0 := h.time_neg

theorem C_pos (hp : p ≠ 0) : 0 < C g p := h.spatial_pos p hp

theorem lt_D (hp : p ≠ 0) : B g p ^ 2 < D g p := by
  unfold D; linarith [mul_neg_of_neg_of_pos (A_neg h) (C_pos h hp)]

theorem D_pos (hp : p ≠ 0) : 0 < D g p := (sq_nonneg _).trans_lt (lt_D h hp)

theorem D_nonneg : 0 ≤ D g p := by
  by_cases hp : p = 0
  · have he := D_smul g p 0
    rw [hp, zero_smul, sq, zero_mul, zero_mul] at he
    rw [hp, he]
  exact (D_pos h hp).le

theorem root_A : root g p * A g = B g p - K.sqrt (D g p) :=
  (eq_div_iff (A_neg h).ne).mp (formula g p)

theorem root_quad (p : KV 3) : quadForm g (ktx (-root g p) p) = 0 := by
  rw [quad_tx h]
  have d := K.sq_sqrt (D_nonneg h (p := p))
  rw [show K.sqrt (D g p) = B g p - root g p * A g by rw [root_A h, sub_sub_cancel], D] at d
  apply (mul_eq_zero.mp (_ : A g * _ = 0)).resolve_left (A_neg h).ne
  linear_combination d

theorem lt_sqrtD (hp : p ≠ 0) : |B g p| < K.sqrt (D g p) := by
  apply lt_of_pow_lt_pow_left₀ 2 (K.sqrt_nonneg _)
  rw [sq_abs, K.sq_sqrt (D_nonneg h)]
  exact lt_D h hp

theorem root_pos (hp : p ≠ 0) : 0 < root g p := by
  rw [formula]
  exact div_pos_of_neg_of_neg (sub_neg.mpr ((le_abs_self _).trans_lt (lt_sqrtD h hp))) (A_neg h)

theorem transverse : (g⁻¹ *ᵥ ktx (-root g p) p) 0 = K.sqrt (D g p) := by
  rw [tx_time, mul_neg, mul_comm, root_A h]; ring

theorem transverse_pos (hp : p ≠ 0) : 0 < (g⁻¹ *ᵥ ktx (-root g p) p) 0 := by
  rw [transverse h]
  exact (abs_nonneg _).trans_lt (lt_sqrtD h hp)

omit h in
lemma quad_price {J : KMat 4 4} {r : ℝ} (hj : Price r J) (hp : Price 0 p) :
    Price r (ktx 0 p ⬝ᵥ (J *ᵥ ktx 0 p)) := by
  have hx := Price.zero.ktx hp
  exact Price.sum fun i _ => by
    simpa only [add_zero, zero_add] using (hx.apply i).mul ((hj.mulVec hx).apply i)

theorem A_exact : ExactPrice 0 (A g) := ⟨h.inv_price.entry .., h.time_low⟩

variable (hp : ExactPrice 0 p)

include hp

theorem B_price : Price 0 (B g p) := by
  simpa only [B, zero_add] using (h.inv_price.mulVec (Price.zero.ktx hp.price)).apply 0

theorem C_exact : ExactPrice 0 (C g p) :=
  ⟨quad_price h.inv_price hp.price, h.spatial_low p hp.low⟩

theorem D_exact : ExactPrice 0 (D g p) := by
  have e : ExactPrice 0 (A g * C g p) := by simpa only [zero_add] using (A_exact h).mul (C_exact h hp)
  constructor
  · refine Price.sub ?_ e.price
    simpa using (B_price h hp).pow 2
  · apply e.low.of_abs_le
    rw [abs_of_neg (mul_neg_of_neg_of_pos (A_neg h) (C_pos h hp.ne_zero))]
    refine le_trans ?_ (le_abs_self _)
    unfold D
    linarith [sq_nonneg (B g p)]

theorem sqrt_exact : ExactPrice 0 (K.sqrt (D g p)) := by
  simpa using (D_exact h hp).sqrt (D_nonneg h)

theorem transverse_exact : ExactPrice 0 ((g⁻¹ *ᵥ ktx (-root g p) p) 0) := by
  rw [transverse h]
  exact sqrt_exact h hp

theorem root_exact : ExactPrice 0 (root g p) := by
  have b := B_price h hp
  have d := (sqrt_exact h hp).price
  constructor
  · rw [formula]
    simpa only [sub_zero] using (b.sub d).div (A_exact h).low
  · intro hi
    have eq : C g p = root g p * (B g p + K.sqrt (D g p)) := by
      have q := root_quad h p
      rw [quad_tx h] at q
      linear_combination q - root g p * root_A h (p := p)
    apply (C_exact h hp).low
    rw [eq]
    simpa only [zero_add] using hi.mul_price (b.add d)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future
