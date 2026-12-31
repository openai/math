module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# The model principal frame
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE
open scoped Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
variable (p z : V 4)

lemma α_add (u w : V 4) : α p z (u+w) = α p z u + α p z w := by
  simp only [α, θ_add, map_add]; ring

lemma α_smul (r : ℝ) (u : V 4) : α p z (r • u) = r * α p z u := by
  simp only [α, θ_smul, map_smul, smul_eq_mul]; ring

lemma β_add (u w : V 4) : β p z (u+w) = β p z u + β p z w := by
  simp only [β, θ_add, map_add]; ring

lemma β_smul (r : ℝ) (u : V 4) : β p z (r • u) = r * β p z u := by
  simp only [β, θ_smul, map_smul, smul_eq_mul]; ring

lemma γ_add (u w : V 4) : γ p z (u+w) = γ p z u + γ p z w := by
  simp only [γ, δ_add, J, map_add, smul_add]; abel

lemma γ_smul (r : ℝ) (u : V 4) : γ p z (r • u) = r • γ p z u := by
  simp only [γ, δ_smul, J, map_smul, smul_add, smul_smul]
  rw [mul_comm]

lemma tx0_add (a b : V 3) : tx 0 (a+b) = tx 0 a + tx 0 b := by
  rw [← tx_add, add_zero]

lemma tx0_smul (r : ℝ) (a : V 3) : tx 0 (r • a) = r • tx 0 a := by
  rw [← tx_smul, mul_zero]

lemma E_add (u w : V 4) : E p z (u+w) = E p z u + E p z w := by
  simp only [E, α_add, β_add, γ_add, add_smul, tx0_add]; abel

lemma E_smul (r : ℝ) (u : V 4) : E p z (r • u) = r • E p z u := by
  simp only [E, α_smul, β_smul, γ_smul, tx0_smul, smul_add, smul_smul]

lemma cof_raw_mulVec (u : V 4) : (raw p z).cof *ᵥ u = E p z u := by
  rw [expand _ (E_add p z) (E_smul p z) u]
  ext i
  change (∑ j, E p z (Pi.single j 1) i * u j) = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

variable {p z : V 4}

lemma dot_J (z : V 4) (a b : V 3) :
    a ⬝ᵥ J z b = -(J z a ⬝ᵥ b) := by
  unfold J
  rw [triple_product_permutation, triple_product_permutation,
    ← cross_anticomm (ang z) a, dotProduct_neg, dotProduct_comm]

private lemma ortho_δ (p : V 4) (hz : x z < 2) (u : V 4) :
    ang z ⬝ᵥ δ p z u = 0 := by
  simp [δ, v, fderiv_ang hz, dotProduct_sub, dotProduct_smul, dot_cross_self, ang_dot hz]

lemma ang_dot_γ (p : V 4) (hz : x z < 2) (u : V 4) :
    ang z ⬝ᵥ γ p z u = 0 := by
  simp [γ, J, dotProduct_add, ortho_δ p hz, dotProduct_smul, dot_self_cross]

lemma γ_dot (p : V 4) (hz : x z < 2) (u w : V 4) :
    γ p z u ⬝ᵥ γ p z w = q p z * (δ p z u ⬝ᵥ δ p z w) := by
  simp only [γ, q, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dot_J]
  simp only [J, cross_dot_cross, ang_dot hz, ortho_δ p hz]
  ring

/-- Null decomposition constructor. -/
def resolve (z : V 4) (a b : ℝ) (u : V 3) : V 4 :=
  a • N z + b • L z + tx 0 u

lemma mdot_resolve (hz : x z < 2) (a b c d : ℝ) {u w : V 3}
    (hu : ang z ⬝ᵥ u = 0) (hw : ang z ⬝ᵥ w = 0) :
    mdot (resolve z a b u) (resolve z c d w) = -(a*d + b*c) + u ⬝ᵥ w := by
  simp only [mdot_eq, resolve, N, L, Pi.add_apply, Pi.smul_apply, tx_zero, sp_add, sp_smul,
    sp_tx, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct,
    dotProduct_neg, ang_dot hz, hw, dotProduct_comm u (ang z), hu, smul_eq_mul]
  ring

lemma resolve_eq_zero (hz : x z < 2) {a b : ℝ} {u : V 3}
    (hu : ang z ⬝ᵥ u = 0) (h : resolve z a b u = 0) : a = 0 ∧ b = 0 ∧ u = 0 := by
  have h' (c d : ℝ) : a*d + b*c = 0 := by
    have := mdot_resolve hz a b c d hu (dotProduct_zero _)
    apply neg_eq_zero.mp
    simpa [h, mdot_eq] using this.symm
  have ha : a = 0 := by simpa using h' 0 1
  have hb : b = 0 := by simpa using h' 1 0
  exact ⟨ha, hb, by simpa [resolve,ha,hb] using congrArg sp h⟩

lemma dot_I_self (hz : x z < 2) : (I z).dot (I z) = 0 := by
  have hn : (I z).n = resolve z 1 (-(x z ^ 2 / 2)) 0 := by simp [resolve, I_n, sub_eq_add_neg]
  rw [Tcr.dot, hn, mdot_resolve hz _ _ _ _ (dotProduct_zero _) (dotProduct_zero _), I_Ω, I_s,
    dotProduct_zero]
  ring

lemma f_mul_b {r : ℝ} (hp : ‖p‖ < 1/100) (hr : r ∈ band) :
    f p r * b p r = 1 + s p r := div_mul_cancel₀ _ (b_pos hp hr).ne'

lemma k_mul_q (p z : V 4) : k p z * q p z = (1 - s p (x z)) / 2 := by
  have h := q_pos p z
  unfold k
  field_simp

lemma f_mul_k (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    f p (x z) * k p z = P p (x z) / (2 * q p z) := by
  rw [f, k, ← mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  rw [div_eq_iff (b_pos hp hz).ne']
  linarith [profile hp (x z)]

lemma fk (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    f p (x z) * k p z = x z ^ 2 * d p z := by
  rw [f_mul_k hp hz, P, d, mul_div_assoc]

lemma dx_eq (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (u : V 4) :
    fderiv ℝ x z u = k p z * α p z u - f p (x z) * β p z u := by
  unfold α β
  linear_combination - fderiv ℝ x z u * (k_mul_q p z) - fderiv ℝ x z u / 2 * (f_mul_b hp hz)

lemma θ_eq (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (u : V 4) :
    θ p z u = b p (x z) / 2 * α p z u + q p z * β p z u := by
  unfold α β
  linear_combination - θ p z u * (k_mul_q p z) - θ p z u / 2 * (f_mul_b hp hz)

lemma mdot_E (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (u w : V 4) :
    mdot (E p z u) (E p z w) = bil (g p z) u w := by
  have hz' := band_lt hz
  change mdot (resolve z _ _ _) (resolve z _ _ _) = _
  rw [mdot_resolve hz' _ _ _ _ (ang_dot_γ p hz' _) (ang_dot_γ p hz' _),
    γ_dot p hz', bil_g, gForm, α, α, β, β]
  linear_combination
    -2 * θ p z u * θ p z w * (f_mul_k hp hz) -
    (θ p z u * fderiv ℝ x z w + θ p z w * fderiv ℝ x z u) * (k_mul_q p z) +
    (θ p z u * fderiv ℝ x z w + θ p z w * fderiv ℝ x z u) / 2 * (f_mul_b hp hz)

lemma det_raw (hp : ‖p‖ < 1/100) (hz : x z ∈ band) : (raw p z).cof.det ≠ 0 := by
  have hz' := band_lt hz
  intro h
  obtain ⟨u, hu, hE⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [cof_raw_mulVec] at hE
  obtain ⟨ha,hb,hg⟩ := resolve_eq_zero hz' (ang_dot_γ p hz' u)
    (show resolve z (α p z u) (β p z u) _ = 0 from hE)
  have ht : θ p z u = 0 := by rw [θ_eq hp hz, ha, hb]; simp
  have hx : ang z ⬝ᵥ sp u = 0 := by
    have := dx_eq hp hz u
    simpa [fderiv_x hz', ha, hb] using this
  have hd : δ p z u = 0 := by
    have := (γ_dot p hz' u u).symm
    simpa [hg, (q_pos p z).ne', dotProduct_self_eq_zero] using this
  have hn : fderiv ℝ ang z u = 0 := by simpa [δ, ht] using hd
  have hs : sp u = 0 := by
    simpa [fderiv_ang hz', hx, (sub_pos.mpr hz').ne'] using hn
  have hu0 : u 0 = 0 := by simpa [θ, hn] using ht
  apply hu
  rw [← tx_sp u, hu0, hs, tx_zero_zero]

private lemma pull_eta_apply (A : Mat 4 4) (i j : Fin 4) :
    pull (eta 4) A i j = mdot (fun k => A k i) (fun k => A k j) := by
  rw [pull, Matrix.mul_apply]
  simp [eta, Matrix.mul_diagonal, mdot_eq, dotProduct, Fin.sum_univ_succ, sp]

lemma metric_raw (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    (raw p z).metric = g p z := by
  ext i j
  rw [Raw.metric, pull_eta_apply]
  change mdot (E p z (Pi.single i 1)) (E p z (Pi.single j 1)) = _
  rw [mdot_E hp hz, bil_g]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
